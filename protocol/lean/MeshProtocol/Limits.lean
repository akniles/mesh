import MeshProtocol.Graph

/-!
# What every robust graph must have

Statements 1 and 2 of the README: at least `k + 1` links at every node, and at
least `2k + 1` nodes.
-/

namespace Mesh

/-- Statement 1. If there is anybody else in the network, a node needs more than `k` links. -/
theorem Graph.Robust.more_than_k_links {G : Graph Node} (robust : G.Robust k) (hk : 1 ≤ k)
    {a b : Node} (ne : a ≠ b) : ¬ AtMost k (G.Linked a) := by
  intro few
  -- The environment breaks all links of `a`.
  let loss : Loss G := {
    Offline := fun _ => False
    Broken := fun x y => G.Linked x y ∧ (x = a ∨ y = a)
    symm := fun h => ⟨G.symm h.1, h.2.symm⟩
    isLink := fun h => h.1 }
  have permitted : loss.Permitted k := by
    intro v
    by_cases hv : v = a
    · subst hv
      intro l distinct all
      have right : ∀ x ∈ l, ∃ u, x = Sum.inr u ∧ G.Linked v u := by
        intro x hx
        match x, all x hx with
        | .inr u, h => exact ⟨u, rfl, h.1⟩
      have := few (l.filterMap Sum.getRight?) ?_ ?_
      · have same : (l.filterMap Sum.getRight?).length = l.length := by
          clear distinct all this
          induction l with
          | nil => rfl
          | cons x l ih =>
            obtain ⟨u, rfl, _⟩ := right x (by simp)
            simpa using ih fun y hy => right y (by simp [hy])
        omega
      · refine List.Pairwise.filterMap _ ?_ distinct
        intro x y ne u hu w hw eq
        cases x <;> cases y <;> simp_all
      · intro u hu
        obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp hu
        obtain ⟨w, rfl, linked⟩ := right x hx
        simp at h
        exact h ▸ linked
    · refine ((AtMost.of_list [Sum.inr a]).mono ?_).weaken hk
      intro x hx
      match x, hx with
      | .inr u, h => exact List.mem_singleton.mpr (congrArg _ (h.2.resolve_left hv))
  have stays := (robust loss permitted a b id id).keeps (P := (· = a))
    (fun step eq => absurd ⟨step.1, Or.inl eq⟩ step.2.1) rfl
  exact ne stays.symm

/-- Statement 2. `all` lists the nodes of the network, each once. -/
theorem Graph.Robust.enough_nodes {G : Graph Node} (robust : G.Robust k) (all : List Node)
    (distinct : all.Nodup) (complete : ∀ v, v ∈ all) (two : 2 ≤ all.length) :
    2 * k + 1 ≤ all.length := by
  apply Classical.byContradiction
  intro few
  -- The environment cuts the network into two halves.
  let half := all.length / 2
  let First := fun v => v ∈ all.take half
  have second : ∀ v, ¬ First v → v ∈ all.drop half := fun v h => by
    have : v ∈ all.take half ++ all.drop half := by simpa using complete v
    exact (List.mem_append.mp this).resolve_left h
  let loss : Loss G := {
    Offline := fun _ => False
    Broken := fun x y => G.Linked x y ∧ ¬ (First x ↔ First y)
    symm := fun h => ⟨G.symm h.1, fun e => h.2 e.symm⟩
    isLink := fun h => h.1 }
  have permitted : loss.Permitted k := by
    intro v
    by_cases hv : First v
    · refine ((AtMost.of_list ((all.drop half).map Sum.inr)).mono ?_).weaken ?_
      · intro x hx
        match x, hx with
        | .inr u, h => exact List.mem_map_of_mem (second u fun hu => h.2 (iff_of_true hv hu))
      · simp only [List.length_map, List.length_drop]; omega
    · refine ((AtMost.of_list ((all.take half).map Sum.inr)).mono ?_).weaken ?_
      · intro x hx
        match x, hx with
        | .inr u, h =>
          refine List.mem_map_of_mem (Classical.byContradiction fun hu => h.2 (iff_of_false hv hu))
      · simp only [List.length_map, List.length_take]; omega
  have hhalf : 0 < half ∧ half < all.length := by omega
  let a := all[0]'(by omega)
  let b := all[half]'hhalf.2
  have ha : First a := List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩
  have hb : ¬ First b := by
    intro h
    obtain ⟨i, hi, eq⟩ := List.mem_take_iff_getElem.mp h
    have := (distinct.getElem_inj).mp eq
    omega
  exact hb <| (robust loss permitted a b id id).keeps (P := First)
    (fun step h => Classical.byContradiction fun h' => step.2.1 ⟨step.1, fun e => h' (e.mp h)⟩) ha

end Mesh
