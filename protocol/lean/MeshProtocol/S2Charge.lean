import MeshProtocol.S2
import MeshProtocol.S2Band

namespace Mesh.S2.Band

/-- Ranks are analysis coordinates on one side. Only edges used by the
argument need be represented; the budget still sees the entire graph. -/
def fromBudget {Id : Type} {w : World Id} {edges : Nat → Id → Id → Prop}
    {W k t n m : Nat} {E : Graph} (pos : 0 < W) (budget : w.Budget edges W k)
    (name : Nat → Id) (distinct : ∀ i j, i < n → j < n → name i = name j → i = j)
    (live : ∀ i, i < n → w.live t (name i))
    (installed : ∀ i j, i < n → j < n → E (min i j) (max i j) → edges t (name i) (name j))
    (f : Nat → Nat) (bound : ∀ a, a < m → f a < n)
    (mono : ∀ a b, a < b → b < m → f a < f b)
    (complete : ∀ i, i < n → w.live (t+1) (name i) → ∃ j, j < m ∧ f j = i) :
    Wave E n m k where
  f := f
  bound := bound
  mono := mono
  charge := by
    intro a b d v ab hb gap hv adj
    obtain ⟨lost, size, pay⟩ := budget (name v) t
    let block := List.range' (f a+1) d
    let inside := (List.range' (a+1) (b-a-1)).map (fun j => name (f j))
    let self := if f a < v ∧ v ≤ f a+d then [name v] else []
    have endB := bound b hb
    have interval : ∀ i ∈ block, f a < i ∧ i ≤ f a+d := by
      intro i hi
      obtain ⟨j, hj, eq⟩ := List.mem_range'.mp hi
      simp only [Nat.one_mul] at eq
      omega
    have nodup : (block.map name).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.nodup_range' (s := f a+1) (n := d))
      intro i j hi hj ne eq
      have := interval i hi
      have := interval j hj
      exact ne (distinct i j (by omega) (by omega) eq)
    have sub : block.map name ⊆ inside ++ lost ++ self := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨lo, up⟩ := interval i hi
      have hin : i < n := by omega
      rw [List.mem_append, List.mem_append]
      by_cases same : i = v
      · subst i
        exact Or.inr (by simp [self, lo, up])
      left
      by_cases stays : w.live (t+1) (name i)
      · obtain ⟨j, hj, eq⟩ := complete i hin stays
        have aj : a < j := by
          by_cases h : j < a
          · have := mono j a h (by omega); omega
          by_cases e : j = a
          · subst j; omega
          omega
        have jb : j < b := by
          by_cases h : b < j
          · have := mono b j h hj; omega
          by_cases e : j = b
          · subst j; omega
          omega
        exact Or.inl (List.mem_map.mpr ⟨j, List.mem_range'.mpr
          ⟨j-a-1, by omega, by simp only [Nat.one_mul]; omega⟩, congrArg name eq⟩)
      exact Or.inr (pay t (by omega) (by omega) _ (live v hv)
        (installed v i hv hin (adj i lo up same)) (live i hin) stays)
    have count := nodup.length_le_of_subset sub
    simp only [List.length_append, List.length_map, List.length_range', block, inside, self] at count
    by_cases h : f a < v ∧ v ≤ f a+d <;> simp [h] at count ⊢ <;> omega

end Mesh.S2.Band
