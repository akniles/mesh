import MeshProtocol.Graph

/-!
# Robust graphs exist

Statement 3 of the README. Divide the nodes into groups. Every group has a core of
at least `2k + 1` nodes. Link every node with the core of its group, and the core
with the cores of the neighbouring groups. Such a graph is robust. If everybody
is in the core and the groups form a tree, the number of links of one node
depends only on `k`.
-/

namespace Mesh

/-- Every node is linked with the core of its group, and the cores of neighbouring
groups are linked with each other. -/
def groupGraph (group : Node → Group) (Core : Node → Prop) (Near : Group → Group → Prop)
    (symm : ∀ {i j}, Near i j → Near j i) : Graph Node where
  Linked a b := a ≠ b ∧ ((group a = group b ∧ (Core a ∨ Core b)) ∨
    (Near (group a) (group b) ∧ Core a ∧ Core b))
  symm h := ⟨h.1.symm, h.2.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨symm h.1, h.2.symm⟩⟩
  irrefl _ h := h.1 rfl

/-- The nodes that `a` can no longer reach by one step: at most `k` of them. -/
theorem Loss.Permitted.few_unreachable {G : Graph Node} {loss : Loss G} (h : loss.Permitted k)
    (a : Node) :
    AtMost k (fun x => (x = a ∨ G.Linked a x) ∧ (loss.Offline x ∨ loss.Broken a x)) := by
  classical
  refine (h a).of_injective (fun x => if loss.Offline x then .inl x else .inr x) ?_ ?_
  · intro x y eq
    by_cases hx : loss.Offline x <;> by_cases hy : loss.Offline y <;> simp_all
  · intro x ⟨near, lost⟩
    by_cases hx : loss.Offline x
    · simpa [hx] using (show loss.Near a (.inl x) from ⟨hx, near⟩)
    · simpa [hx] using (show loss.Near a (.inr x) from lost.resolve_left hx)

/-- A node outside the core has links only with the core of its group. -/
theorem groupGraph_outside {group : Node → Group} {Core : Node → Prop}
    {Near : Group → Group → Prop} {symm : ∀ {i j}, Near i j → Near j i} (ha : ¬ Core a)
    (linked : (groupGraph group Core Near symm).Linked a b) : group a = group b ∧ Core b :=
  linked.2.elim (fun h => ⟨h.1, h.2.resolve_left ha⟩) fun h => absurd h.2.1 ha

/-- If every core has `2k + 1` nodes and the groups are connected, the graph is robust. -/
theorem groupGraph_robust (group : Node → Group) (Core : Node → Prop) (Near : Group → Group → Prop)
    (symm : ∀ {i j}, Near i j → Near j i) (connected : ∀ i j, Path Near i j)
    (members : ∀ i, ∃ l : List Node, l.Nodup ∧ (∀ x ∈ l, group x = i ∧ Core x) ∧
      2 * k + 1 ≤ l.length) :
    (groupGraph group Core Near symm).Robust k := by
  intro loss permitted a b ha hb
  -- Two nodes of one group still have a link or a common neighbour.
  have same : ∀ a b, ¬ loss.Offline a → ¬ loss.Offline b → group a = group b →
      Path loss.Left a b := by
    intro a b ha hb eq
    by_cases ab : a = b
    · exact ab ▸ .here a
    obtain ⟨l, distinct, inside, long⟩ := members (group a)
    obtain ⟨x, hx, okA, okB⟩ := (permitted.few_unreachable a).exists_neither
      (permitted.few_unreachable b) distinct (by omega)
    have xa : group a = group x := (inside x hx).1.symm
    have core := (inside x hx).2
    have nearA : x = a ∨ (groupGraph group Core Near symm).Linked a x :=
      (Classical.em (x = a)).imp id fun ne => ⟨fun e => ne e.symm, .inl ⟨xa, .inr core⟩⟩
    have nearB : x = b ∨ (groupGraph group Core Near symm).Linked b x :=
      (Classical.em (x = b)).imp id fun ne => ⟨fun e => ne e.symm, .inl ⟨eq ▸ xa, .inr core⟩⟩
    have okA := not_or.mp fun h => okA ⟨nearA, h⟩
    have okB := not_or.mp fun h => okB ⟨nearB, h⟩
    have fromA : Path loss.Left a x := nearA.elim (fun e => by rw [e]; exact .here a)
      fun linked => .single ⟨linked, okA.2, ha, okA.1⟩
    have toB : Path loss.Left x b := nearB.elim (fun e => by rw [e]; exact .here b)
      fun linked => .single ⟨Graph.symm _ linked, fun h => okB.2 (loss.symm h), okA.1, hb⟩
    exact fromA.trans toB
  -- So it is enough to reach some core node of the group of `b`, one group after another.
  have reach : ∀ j, Path Near (group a) j →
      ∃ x, group x = j ∧ Core x ∧ ¬ loss.Offline x ∧ Path loss.Left a x := by
    intro j path
    induction path with
    | here =>
      obtain ⟨l, distinct, inside, long⟩ := members (group a)
      obtain ⟨x, hx, ok⟩ := (permitted.few_unreachable a).exists_not distinct (by omega)
      have eq := (inside x hx).1
      have online : ¬ loss.Offline x := fun off => ok
        ⟨(Classical.em (x = a)).imp id fun ne =>
          ⟨fun e => ne e.symm, .inl ⟨eq.symm, .inr (inside x hx).2⟩⟩, .inl off⟩
      exact ⟨x, eq, (inside x hx).2, online, same a x ha online eq.symm⟩
    | @next i j _ near ih =>
      obtain ⟨y, rfl, core, hy, path⟩ := ih
      obtain ⟨l, distinct, inside, long⟩ := members j
      obtain ⟨x, hx, ok⟩ := (permitted.few_unreachable y).exists_not distinct (by omega)
      by_cases xy : x = y
      · exact ⟨x, (inside x hx).1, (inside x hx).2, xy ▸ hy, xy ▸ path⟩
      have linked : (groupGraph group Core Near symm).Linked y x :=
        ⟨fun e => xy e.symm, .inr ⟨by rw [(inside x hx).1]; exact near, core, (inside x hx).2⟩⟩
      have ok := not_or.mp fun h => ok ⟨.inr linked, h⟩
      exact ⟨x, (inside x hx).1, (inside x hx).2, ok.1, path.next ⟨linked, ok.2, hy, ok.1⟩⟩
  obtain ⟨x, eq, _, hx, path⟩ := reach (group b) (connected _ _)
  exact path.trans (same x b hx hb eq)

/-! ## A tree of groups for any number of nodes -/

/-- In a binary tree with the numbers 0, 1, 2, … one of the two is the parent of the other. -/
def TreeNear (i j : Nat) : Prop :=
  (0 < j ∧ i = (j - 1) / 2) ∨ (0 < i ∧ j = (i - 1) / 2)

/-- Statement 3. With at least `2k + 1` nodes there is a robust graph in which
no node has more than `16k + 4` links. -/
theorem robust_graph_exists (k n : Nat) (enough : 2 * k + 1 ≤ n) :
    ∃ G : Graph (Fin n), G.Robust k ∧ ∀ v, AtMost (16 * k + 4) (G.Linked v) := by
  -- `count` groups of `size` nodes, and the last one also takes the rest.
  let size := 2 * k + 1
  let count := n / size
  have hcount : 0 < count := Nat.div_pos enough (by omega)
  have fits : count * size ≤ n := Nat.div_mul_le_self n size
  have rest : n < count * size + size := by
    have := Nat.lt_div_mul_add (a := n) (b := size) (by omega)
    exact this
  let group : Fin n → Fin count := fun v => ⟨min (v / size) (count - 1), by omega⟩
  let Near : Fin count → Fin count → Prop := fun i j => TreeNear i j
  have symm : ∀ {i j}, Near i j → Near j i := fun h => Or.symm h
  -- The nodes of a group have numbers from a short range.
  have range : ∀ v : Fin n, (group v).val * size ≤ v ∧ v < (group v).val * size + (2 * size - 1) := by
    intro v
    have low := Nat.div_mul_le_self v.val size
    have high := Nat.lt_div_mul_add (a := v.val) (b := size) (by omega)
    show min (v.val / size) (count - 1) * size ≤ v ∧ v < min (v.val / size) (count - 1) * size + _
    rcases Nat.le_total (v.val / size) (count - 1) with h | h
    · rw [Nat.min_eq_left h]; omega
    · rw [Nat.min_eq_right h]
      have := Nat.mul_le_mul_right size h
      have split : count * size = (count - 1) * size + size := by
        rw [← Nat.succ_mul]; congr 1; omega
      have := v.isLt
      omega
  refine ⟨groupGraph group (fun _ => True) Near symm, groupGraph_robust group _ Near symm ?_ ?_, ?_⟩
  · -- Every group is connected with the root.
    have root : ∀ i (h : i < count), Path Near ⟨0, hcount⟩ ⟨i, h⟩ := by
      intro i
      induction i using Nat.strongRecOn with
      | _ i ih =>
        intro h
        by_cases zero : i = 0
        · subst zero; exact .here _
        · exact (ih ((i - 1) / 2) (by omega) (by omega)).next (Or.inl ⟨by simp; omega, rfl⟩)
    exact fun i j => ((root i i.isLt).symm symm).trans (root j j.isLt)
  · -- Group `i` has the nodes `i * size`, …, `i * size + size - 1`.
    intro i
    have bound : i.val * size + size ≤ n := by
      have := Nat.mul_le_mul_right size (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at this
      omega
    let member : Fin size → Fin n := fun r => ⟨i * size + r, by omega⟩
    refine ⟨(List.finRange size).map member, ?_, ?_, by simp [size]⟩
    · refine List.Pairwise.map member ?_ (List.nodup_finRange size)
      intro x y ne eq
      have := congrArg Fin.val eq
      simp only [member] at this
      exact ne (Fin.ext (by omega))
    · intro x hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      refine ⟨Fin.ext ?_, trivial⟩
      show min ((i.val * size + r.val) / size) (count - 1) = i.val
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt]
      omega
  · -- A node sees its own group, the parent and two children.
    intro v
    let part := fun i : Nat => List.range' (i * size) (2 * size - 1)
    let g := (group v).val
    let seen := part g ++ part ((g - 1) / 2) ++ part (2 * g + 1) ++ part (2 * g + 2)
    refine ((AtMost.of_list seen).of_injective Fin.val (fun _ _ => Fin.ext) ?_).weaken ?_
    · intro x ⟨_, h⟩
      have hx : ∀ i, (group x).val = i → x.val ∈ part i := by
        intro i eq
        have := range x
        rw [eq] at this
        exact List.mem_range'_1.mpr this
      have cases : (group x).val = g ∨ (group x).val = (g - 1) / 2 ∨ (group x).val = 2 * g + 1 ∨
          (group x).val = 2 * g + 2 := by
        rcases h with ⟨eq, _⟩ | ⟨⟨pos, eq⟩ | ⟨pos, eq⟩, _⟩
        · exact .inl (congrArg Fin.val eq).symm
        · have : g = ((group x).val - 1) / 2 := eq
          omega
        · exact .inr (.inl eq)
      simp only [seen, List.mem_append]
      rcases cases with h | h | h | h
      · exact .inl (.inl (.inl (hx _ h)))
      · exact .inl (.inl (.inr (hx _ h)))
      · exact .inl (.inr (hx _ h))
      · exact .inr (hx _ h)
    · simp only [seen, part, List.length_append, List.length_range', size]
      omega

end Mesh
