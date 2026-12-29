/-!
# Counting without finite sets

The network may be of any size, so we never count all nodes. We only say that
at most `k` things have some property.
-/

namespace Mesh

/-- At most `k` different things have the property `P`. -/
def AtMost (k : Nat) (P : α → Prop) : Prop :=
  ∀ l : List α, l.Nodup → (∀ x ∈ l, P x) → l.length ≤ k

theorem filter_split (p : α → Bool) (l : List α) :
    l.length = (l.filter p).length + (l.filter (!p ·)).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h, ih] <;> omega

namespace AtMost

theorem mono {P Q : α → Prop} (h : AtMost k Q) (sub : ∀ x, P x → Q x) : AtMost k P :=
  fun l distinct all => h l distinct fun x hx => sub x (all x hx)

theorem weaken {P : α → Prop} (h : AtMost j P) (le : j ≤ k) : AtMost k P :=
  fun l distinct all => Nat.le_trans (h l distinct all) le

/-- What fits into a list is at most as many things as the list is long. -/
theorem of_list (l : List α) : AtMost l.length (· ∈ l) :=
  fun _ distinct all => distinct.length_le_of_subset all

/-- Different things with `P` become different things with `Q`. -/
theorem of_injective {P : α → Prop} {Q : β → Prop} (h : AtMost k Q) (f : α → β)
    (injective : ∀ x y, f x = f y → x = y) (maps : ∀ x, P x → Q (f x)) : AtMost k P := by
  intro l distinct all
  have := h (l.map f)
    (List.Pairwise.map f (fun x y ne eq => ne (injective x y eq)) distinct)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact maps x (all x hx))
  simpa using this

/-- Among more than `i + j` things there is one with neither `P` nor `Q`. -/
theorem exists_neither {P Q : α → Prop} (hP : AtMost i P) (hQ : AtMost j Q)
    {l : List α} (distinct : l.Nodup) (long : i + j < l.length) : ∃ x ∈ l, ¬ P x ∧ ¬ Q x := by
  classical
  apply Classical.byContradiction
  intro none
  have covered : ∀ x ∈ l, ¬ P x → Q x := fun x hx hnP =>
    Classical.byContradiction fun hnQ => none ⟨x, hx, hnP, hnQ⟩
  have first := hP (l.filter (fun x => decide (P x))) (distinct.sublist List.filter_sublist)
    (fun x hx => by simpa using (List.mem_filter.mp hx).2)
  have second := hQ (l.filter (fun x => !decide (P x))) (distinct.sublist List.filter_sublist)
    (fun x hx => covered x (List.mem_filter.mp hx).1 (by simpa using (List.mem_filter.mp hx).2))
  have total := filter_split (fun x => decide (P x)) l
  omega

/-- Among more than `k` things there is one without `P`. -/
theorem exists_not {P : α → Prop} (h : AtMost k P) {l : List α} (distinct : l.Nodup)
    (long : k < l.length) : ∃ x ∈ l, ¬ P x :=
  Classical.byContradiction fun none => absurd
    (h l distinct fun x hx => Classical.byContradiction fun hP => none ⟨x, hx, hP⟩) (by omega)

end AtMost
end Mesh
