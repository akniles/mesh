import MeshProtocol.Dynamics

namespace Mesh.Execution
variable {Id Msg Mem : Type} {P : Protocol Id Msg Mem} {Δ : Nat}
variable {E : Execution P Δ} {T H : Nat} {quiet : Nat → Nat}

/-- The survivor can be any member, not necessarily an initiating endpoint. -/
theorem next_merge_bound {s n t : Nat} {u v z x y : Id}
    (hr : E.RareMerges T quiet) (first : E.MergeStart T s u v)
    (size : E.SizeAt T s n) (later : s < t)
    (old : E.Bonded T s u z ∨ E.Bonded T s v z)
    (alive : ∀ r, s ≤ r → r ≤ t → E.online r z)
    (now : E.Bonded T t z x ∨ E.Bonded T t z y)
    (second : E.MergeStart T t x y) : s + quiet n ≤ t := by
  apply Nat.le_of_not_lt
  intro early
  apply Nat.ne_of_lt later
  apply (hr s u v n t x y first size (Nat.le_of_lt later) early second ?_).1
  cases now with
  | inl h => exact Or.inl ⟨z, old, alive, h⟩
  | inr h => exact Or.inr ⟨z, old, alive, h⟩

/-- A fresh intermediary is a different case. Neither incident contact starts
an explicit settled merge, yet both outer nodes become bonded at the deadline. -/
theorem fresh_bridge {s : Nat} {u v z : Id}
    (fresh : ¬ E.Settled T s z) (a : E.contact s z u) (b : E.contact s z v)
    (ha : ∀ i, s ≤ i → i ≤ s + T → E.allowed i z u)
    (hb : ∀ i, s ≤ i → i ≤ s + T → E.allowed i z v) :
    ¬ E.MergeStart T s z u ∧ ¬ E.MergeStart T s z v ∧ E.Bonded T (s + T) u v :=
  ⟨fun h => fresh h.2.1, fun h => fresh h.2.1,
    .trans (.symm (.contact a ha)) (.contact b hb)⟩

theorem linked_reverse {t : Nat} {u v : Id} (h : E.linked t u v) : E.linked t v u := by
  induction t with
  | zero => exact (E.no_links u v h).elim
  | succ t ih =>
    obtain ⟨ha, he, hu, hv⟩ := (E.link_next t u v).mp h
    exact (E.link_next t v u).mpr ⟨E.allowed_symm ha, he.imp ih E.opened_symm, hv, hu⟩

/-- A local certificate at the deadline: both endpoints reach the two ends of
one live cross-link. The certificate need not use the original contact edge. -/
def Joint (E : Execution P Δ) (t : Nat) (u v : Id) : Prop :=
  ∃ x y, Path (E.linked t) u x ∧ E.linked t x y ∧ Path (E.linked t) v y

theorem Joint.path {t : Nat} {u v : Id} (h : E.Joint t u v) : Path (E.linked t) u v := by
  obtain ⟨x, y, hx, e, hy⟩ := h
  exact (hx.next e).trans (Path.symm linked_reverse hy)

/-- Reduce the six Bonded constructors to two deadlines and one local repair
rule. A repair can bypass a whole segment of offline intermediate nodes. -/
theorem keepsBonds_of_repair
    (join : ∀ s u v, s + T < H → E.contact s u v →
      (∀ i, s ≤ i → i ≤ s + T → E.allowed i u v) → E.Joint (s + T) u v)
    (back : ∀ r s u v, s + T < H → E.linked r u v → r < s →
      (∀ i, r < i → i < s → ¬ E.online i v) → ¬ E.online (r + 1) v →
      (∀ i, s ≤ i → i ≤ s + T → E.allowed i u v) → E.Joint (s + T) u v)
    (repair : ∀ t u v, t + 1 < H → E.Bonded T t u v → E.online (t+1) u →
      E.online (t+1) v → Path (E.linked t) u v → Path (E.linked (t+1)) u v) :
    E.KeepsBonds T H := by
  intro t u v ht h
  induction h with
  | self _ => exact .here _
  | contact hc ha => exact (join _ _ _ ht hc ha).path
  | back hl hrs ho hf ha => exact (back _ _ _ _ ht hl hrs ho hf ha).path
  | keep h hu hv ih => exact repair _ _ _ ht h hu hv (ih (by omega))
  | symm _ ih => exact Path.symm linked_reverse (ih ht)
  | trans _ _ ih ij => exact (ih ht).trans (ij ht)

/-- Once two different origins have been found, they cover every contributor. -/
theorem two_origin_cover {s t n : Nat} {v x y : Id}
    (h : E.TwoOrigins T quiet) (le : s ≤ t) (lt : t < s + quiet n)
    (size : E.SizeAt T t n) (hx : E.Contributor T s t v x)
    (hy : E.Contributor T s t v y) (different : ¬ E.Bonded T s x y) :
    ∀ z, E.Contributor T s t v z → E.Bonded T s x z ∨ E.Bonded T s y z := by
  intro z hz
  exact (h s t n v le lt size x y z hx hy hz).resolve_left different

end Mesh.Execution
