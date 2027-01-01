import MeshProtocol.S2Band

namespace Mesh.S2.Band

/-- Ranks only encode order. Locally count distinct internal neighbours
strictly between self and target, not all intervening live nodes. -/
def pick (G : Graph) (r u v : Nat) : Prop :=
  G (min u v) (max u v) ∧ u ≠ v ∧
  ∀ xs : List Nat, xs.Nodup →
    (∀ z ∈ xs, min u v < z ∧ z < max u v ∧ G (min u z) (max u z)) → xs.length < r

variable {E F : Graph} {n m l k r : Nat}

theorem picked {u v : Nat} (edge : E (min u v) (max u v)) (ne : u ≠ v)
    (short : max u v ≤ min u v + r) : pick E r u v := by
  refine ⟨edge, ne, ?_⟩
  intro xs nd between
  have sub : xs ⊆ List.range' (min u v + 1) (max u v - min u v - 1) := by
    intro z hz
    obtain ⟨lo, hi, _⟩ := between z hz
    exact List.mem_range'.mpr ⟨z - (min u v + 1), by omega, by simp; omega⟩
  have := nd.length_le_of_subset sub
  rw [List.length_range'] at this
  omega

/-- Both recipients and the sender exist at delivery. No test of sender
survival at call completion. Additional calls may include shortcuts. -/
def calls (w : Wave E n m k) (extra : Graph) (r x y : Nat) :=
  extra x y ∨ (x ≠ y ∧ ∃ v, v < m ∧ pick E r (w.f v) (w.f x) ∧ pick E r (w.f v) (w.f y))

def closeOld (F C : Graph) (r x y : Nat) :=
  F (min x y) (max x y) ∧ ¬ pick F r x y ∧ ¬ C x y

/-- Post-start, accept all. Evaluate only on pairs of surviving ranks. -/
def localStep (w : Wave E n m k) (q : Wave F m l k) (extra : Graph) (r : Nat) : Graph :=
  fun a b =>
    let x := q.f a
    let y := q.f b
    let C := calls w extra r
    ¬ closeOld F C r x y ∧ ¬ closeOld F C r y x ∧
      (F (min x y) (max x y) ∨ C x y ∨ C y x)

theorem localPreserve (w : Wave E n m k) (q : Wave F m l k) (extra : Graph)
    (wide : 3*k+1 ≤ r) (old : covers E n r) (now : covers F m r) :
    covers (localStep w q extra r) l r := by
  intro a b ab hb near
  have xy := q.mono a b ab hb
  have hy := q.bound b hb
  dsimp only [localStep]
  rcases preserve w q wide old now a b ab hb near with ⟨short, edge⟩ | h
  · have p : pick F r (q.f a) (q.f b) := picked (by rwa [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]) (by omega) (by omega)
    have s : pick F r (q.f b) (q.f a) := picked (by rwa [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]) (by omega) (by omega)
    exact ⟨fun h => h.2.1 p, fun h => h.2.1 s, Or.inl p.1⟩
  · obtain ⟨v, xv, vy, left, right, e, f⟩ := h
    have X := w.mono _ _ xv (by omega)
    have Y := w.mono _ _ vy hy
    have p : pick E r (w.f v) (w.f (q.f a)) := picked (by rwa [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]) (by omega) (by omega)
    have s : pick E r (w.f v) (w.f (q.f b)) := picked (by rwa [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]) (by omega) (by omega)
    have c : calls w extra r (q.f a) (q.f b) := Or.inr ⟨by omega, v, by omega, p, s⟩
    have d : calls w extra r (q.f b) (q.f a) := Or.inr ⟨by omega, v, by omega, s, p⟩
    exact ⟨fun h => h.2.2 c, fun h => h.2.2 d, Or.inr (Or.inl c)⟩

end Mesh.S2.Band
