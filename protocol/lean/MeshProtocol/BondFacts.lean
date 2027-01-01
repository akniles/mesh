import MeshProtocol.Dynamics

namespace Mesh.Execution
variable {Id Msg Mem : Type} {P : Protocol Id Msg Mem} {Δ : Nat} {E : Execution P Δ}

theorem Bonded.onlineLeft {T t : Nat} {u v : Id} (hb : E.Bonded T t u v) : E.online t u := by
  suffices E.online t u ∧ E.online t v from this.1
  induction hb with
  | self a => exact ⟨a,a⟩
  | contact _ a | back _ _ _ _ a =>
    have e := a _ (Nat.le_add_right _ _) (Nat.le_refl _)
    exact ⟨(E.allowed_online e).1, (E.allowed_online (E.allowed_symm e)).1⟩
  | keep _ a b _ => exact ⟨a,b⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact ⟨i.1,j.2⟩

/-- A nontrivial bond needs both endpoints online one tick earlier. -/
theorem Bonded.previous {T t : Nat} {u v : Id} (hb : E.Bonded T t u v) (pos : 0 < T) :
    u = v ∨ (E.online (t-1) u ∧ E.online (t-1) v) := by
  induction hb with
  | self _ => exact .inl rfl
  | contact _ a | back _ _ _ _ a =>
    right
    apply (fun e => And.intro (E.allowed_online e).1 (E.allowed_online (E.allowed_symm e)).1)
    exact a _ (by omega) (by omega)
  | keep h _ _ _ => exact .inr ⟨h.onlineLeft, h.symm.onlineLeft⟩
  | symm _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ i j =>
    rcases i with rfl | i
    · exact j
    rcases j with rfl | j
    · exact .inr i
    exact .inr ⟨i.1,j.2⟩

/-- The legacy per-class quota excludes ordinary nodes even on first wake. -/
theorem EnoughCapable.onWake {T a t : Nat} {v : Id} (h : E.EnoughCapable T 1 a)
    (pos : 0 < T) (off : ¬ E.online t v) (on : E.online (t+1) v) : E.capable v = true := by
  apply Classical.byContradiction
  intro no
  have zero : AtMost 0 (fun u => E.Bonded T (t+1) v u ∧ E.capable u = true) := by
    intro l _ all
    cases l with
    | nil => simp
    | cons x xs =>
      obtain ⟨hb,hx⟩ := all x (by simp)
      rcases hb.previous pos with rfl | p
      · contradiction
      · exact (off p.1).elim
  have large : ¬ ∃ n < 1, AtMost n (E.network T (t+1) v) := by
    rintro ⟨n,lt,b⟩
    have small := b [v] (by simp) (by simp [network]; exact .self on)
    simp at small
    omega
  have size := h _ _ _ large zero [v] (by simp) (by simp [network]; exact .self on)
  simp at size
/-- The current small-network rule also prevents either endpoint going offline. -/
theorem SmallNetworksGrow.next {T n₀ t : Nat} {u v : Id}
    (g : E.SmallNetworksGrow T n₀) (b : E.Bonded T t u v) (ne : u ≠ v)
    (small : ∃ n < n₀, AtMost n (E.network T t v)) :
    E.online (t+1) u ∧ E.online (t+1) v ∧ E.Bonded T (t+1) u v := by
  have h := g t u v b ne small
  have l := (E.allowed_online h).1
  have r := (E.allowed_online (E.allowed_symm h)).1
  exact ⟨l,r,b.keep l r⟩

/-- The contact deadline is met if admission lasts through setup and neither
endpoint cancels before the deadline. No assumption about an initial link. -/
theorem StableContacts.linkByDeadline {T s i : Nat} {u v : Id}
    (h : E.StableContacts T) (c : E.contact s u v) (delay : Δ ≤ T)
    (dial : (E.actions s u)[i]? = some (.link v))
    (accept : ∀ t, s ≤ t → t ≤ s + Δ → P.accepts (E.memory t v) u)
    (keep : ∀ t, s ≤ t → t < s + T →
      .unlink v ∉ E.actions t u ∧ .unlink u ∉ E.actions t v) :
    E.linked (s + T) u v := by
  have allowed := h s u v c
  obtain ⟨r,sr,rd,fin⟩ := E.asked_opens dial (fun t l b =>
    ⟨allowed t l (by omega), accept t l b⟩)
  have op := (E.opened_iff r u v).2 ⟨s,i,sr,rd,.inl ⟨dial,fin,accept r (by omega) rd⟩⟩
  suffices ∀ t, r ≤ t → t ≤ s + T → E.linked t u v from this _ (by omega) (Nat.le_refl _)
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro lo hi
    refine (E.link_next t u v).2 ⟨allowed _ (by omega) hi, ?_, keep t (by omega) (by omega)⟩
    by_cases eq : r = t+1
    · exact .inr (eq ▸ op)
    exact .inl (ih (by omega) (by omega))

end Mesh.Execution
