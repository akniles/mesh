import MeshProtocol.Indirect

namespace Mesh.Execution
variable {Id Msg Mem : Type} {P : Protocol Id Msg Mem} {Δ T s : Nat} {E : Execution P Δ}

/-- Parent: wakeLoss. A nontrivial old class cannot already contain
someone who was offline one tick before this window started. -/
theorem Bonded.window {t : Nat} {u v : Id} (h : E.Bonded T t u v) :
    u = v ∨ (E.Settled T t u ∧ E.Settled T t v) := by
  induction h with
  | self => exact .inl rfl
  | contact _ a | back _ _ _ _ a =>
    exact .inr ⟨fun i l r => (E.allowed_online (a i (by omega) l)).1,
      fun i l r => (E.allowed_online (E.allowed_symm (a i (by omega) l))).1⟩
  | @keep t x y _ a b ih =>
    rcases ih with eq | ⟨p,q⟩
    · exact .inl eq
    have carry {z} (on : E.online (t+1) z) (m : E.Settled T t z) : E.Settled T (t+1) z := by
      intro i l r
      by_cases e : i = t+1
      · exact e.symm ▸ on
      exact m i (by omega) (by omega)
    exact .inr ⟨carry a p,carry b q⟩
  | symm _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ i j =>
    rcases i with rfl | i
    · exact j
    rcases j with rfl | j
    · exact .inr i
    exact .inr ⟨i.1,j.2⟩

/-- The window ending now contains no surviving older nontrivial bond
in this class. Intermediate vertices are included in the induction. -/
theorem wakeFold {u v : Id} (b : E.Bonded T (s+1+T) u v)
    (off : ∀ z, E.Bonded T (s+1+T) u z → ¬ E.online s z)
    (C : Id → Prop)
    (contact : ∀ x y, E.Bonded T (s+1+T) u x → E.contact (s+1) x y → (C x ↔ C y))
    (back : ∀ x y r, E.Bonded T (s+1+T) u x → E.linked r x y → r < s+1 →
      (∀ i, r < i → i < s+1 → ¬ E.online i y) → ¬ E.online (r+1) y →
      (∀ i, s+1 ≤ i → i ≤ s+1+T → E.allowed i x y) → (C x ↔ C y)) : C u ↔ C v := by
  suffices ∀ t x y, E.Bonded T t x y → t = s+1+T → E.Bonded T (s+1+T) u x → (C x ↔ C y) from
    this _ _ _ b rfl (.self b.onlineLeft)
  intro t x y h
  induction h with
  | self => exact fun _ _ => Iff.rfl
  | contact c _ =>
    intro eq m
    cases Nat.add_right_cancel eq
    exact contact _ _ m c
  | back l gap sleep out av =>
    intro eq m
    cases Nat.add_right_cancel eq
    exact back _ _ _ m l gap sleep out av
  | keep old _ _ _ =>
    intro eq m
    rcases old.window with h | h
    · rw [h]
    exact (off _ m (h.1 s (by omega) (by omega))).elim
  | symm h ih =>
    rintro rfl m
    exact (ih rfl (m.trans h.symm)).symm
  | trans h _ i j =>
    rintro rfl m
    exact (i rfl m).trans (j rfl (m.trans h))
end Mesh.Execution

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)
  {k T n₀ a f pct s : Nat} {W : Nat → Nat} {b : Randomness Id} {u v : Id}

theorem wakeContact (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    {x y : Id} (m : (env.run b).Bonded T (s+1+T) u x)
    (c : (env.run b).contact (s+1) x y)
    (bit : gate q ((env.run b).bits (s+1) x) y = true) (delay : Δ ≤ T) :
    (env.run b).linked (s+1+T+1) x y := by
  let E := env.run b
  let N := E.Bonded T (s+1+T) u
  let C := fun z => N z ∧ E.FreshGroup T (s+1) x z
  have stable := (adm b).2.2.2.2.2.2.1
  have fresh {z} (h : N z) : ¬ E.Settled T (s+1) z := fun a => off z h (a s (by omega) (by omega))
  have closed : ∀ i j, E.contact (s+1) i j → (C i ↔ C j) := by
    intro i j h
    have bond := StableContacts.bond E stable h
    constructor
    · rintro ⟨ni,g⟩
      have nj := ni.trans bond
      exact ⟨nj,g.next ⟨_,le_rfl,by omega,.inl h,fresh ni,fresh nj⟩⟩
    rintro ⟨nj,g⟩
    have ni := nj.trans bond.symm
    exact ⟨ni,g.next ⟨_,le_rfl,by omega,.inr h,fresh nj,fresh ni⟩⟩
  have cx : C x := ⟨m,.here⟩
  obtain ⟨n,lt,size⟩ := (adm b).2.2.2.2.2.1 (s+1) x
  refine keepMixed env (d := s+1+T) adm C cx ((closed x y c).mp cx)
    ⟨n,lt,fun L nd h => size L nd (fun z hz => (h z hz).2)⟩
    (fun z h => off z h.1) ?_ (.inl c) bit delay _ (by omega) le_rfl
  intro i l r
  have e : i = s+1 := by omega
  subst i
  exact closed

theorem wakeLoss (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T) (delay : Δ ≤ T)
    (bond : (env.run b).Bonded T (s+1+T) u v)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ x y : Id, gate q ((env.run b).bits (s+1) x) y = true)
    (fail : ¬ Path ((env.run b).linked (s+1+T+1)) u v) :
    ∃ x y r, (env.run b).Bonded T (s+1+T) u x ∧ (env.run b).linked r x y ∧ r < s+1 ∧
      (∀ i, r < i → i < s+1 → ¬ (env.run b).online i y) ∧ ¬ (env.run b).online (r+1) y ∧
      (∀ i, s+1 ≤ i → i ≤ s+1+T → (env.run b).allowed i x y) ∧
      (env.run b).linked (s+1+T) x y ∧ ¬ (env.run b).allowed (s+1+T+1) x y ∧
      ¬ (Path ((env.run b).linked (s+1+T+1)) u x ↔ Path ((env.run b).linked (s+1+T+1)) u y) ∧
      ∀ w, (env.run w).Bonded T (s+1+T) x y →
        ¬ ∃ n < n₀, AtMost n ((env.run w).network T (s+1+T) y) := by
  let E := env.run b
  let C := Path (E.linked (s+1+T+1)) u
  have same {x y} (l : E.linked (s+1+T+1) x y) : C x ↔ C y :=
    ⟨fun p => p.next l,fun p => p.next (reverseLink E l)⟩
  by_contra no
  apply fail
  refine (wakeFold bond off C (fun x y m c => same (wakeContact env adm pos off m c (bits x y) delay)) ?_).mp (.here u)
  intro x y r m old gap sleep out av
  by_contra cross
  have mem := retainID env (stored E old).2 gap.le
  have l := enabled env mem (bits x y) (Nat.add_le_add_left delay _) av
  by_cases a' : E.allowed (s+1+T+1) x y
  · exact cross (same ((E.link_next _ _ _).mpr ⟨a',.inl l,noClose env _ _ _ _,noClose env _ _ _ _⟩))
  refine no ⟨x,y,r,m,old,gap,sleep,out,av,l,a',cross,?_⟩
  rintro w h ⟨n,lt,small⟩
  exact a' (env.protectedAcrossBits adm (E.allowed_online (av _ le_rfl (by omega))).2
    ⟨w,h,n,lt,small⟩ b)
end Mesh.Replay
