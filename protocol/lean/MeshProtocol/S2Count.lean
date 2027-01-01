import MeshProtocol.S2Calls

namespace Mesh.S2.Count

/-- Positions occur in descending order. A decoder may leave positions blank. -/
def words (n : Nat) (d : Nat → Option Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | i+1 => ((d i).elim (List.range n) (fun a => [a])).flatMap fun a =>
      (words n d i).map (List.cons a)

def blanks (d : Nat → Option Nat) : Nat → Nat
  | 0 => 0
  | i+1 => blanks d i + (d i).elim 1 (fun _ => 0)

private theorem block (l : List Nat) (s : List (List Nat)) (hl : l.Nodup) (hs : s.Nodup) :
    let p := l.flatMap fun a => s.map (List.cons a)
    p.Nodup ∧ p.length = l.length * s.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hl
    obtain ⟨nd, len⟩ := ih hd
    simp only [List.flatMap_cons, List.nodup_append, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul, len]
    refine ⟨⟨List.Pairwise.map _ (fun a b ne eq => ne (List.cons.inj eq).2) hs, nd, ?_⟩,
      Nat.add_comm ..⟩
    intro a ha b hb eq
    subst b
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨z, hz, he⟩ := List.mem_flatMap.mp hb
    obtain ⟨w, _, e⟩ := List.mem_map.mp he
    cases e
    exact hx hz

theorem volume (n : Nat) (d : Nat → Option Nat) (i : Nat) :
    (words n d i).Nodup ∧ (words n d i).length = n ^ blanks d i := by
  induction i with
  | zero => simp [words, blanks]
  | succ i ih =>
    have h := block ((d i).elim (List.range n) (fun a => [a])) (words n d i)
      (by cases d i <;> simp [Option.elim, List.nodup_range]) ih.1
    refine ⟨h.1, ?_⟩
    rw [words, h.2, ih.2, blanks, Nat.pow_add, Nat.mul_comm]
    cases d i <;> simp [Option.elim]

/-- A common codebook for local views, even with a different owner selected on
    each input. Only the number of blank positions is bounded, not their location. -/
theorem stateBound {Code : Type} (n r : Nat) (hn : 0 < n) (codes : List Code)
    (decode : Code → Nat → Option Nat)
    (cover : ∀ w ∈ words n (fun _ => none) n, ∃ c ∈ codes,
      blanks (decode c) n + r ≤ n ∧ w ∈ words n (decode c) n) :
    n ^ r ≤ codes.length := by
  let row := fun c => if blanks (decode c) n + r ≤ n then words n (decode c) n else []
  have cap (l : List Code) : (l.flatMap row).length * n ^ r ≤ l.length * n ^ n := by
    induction l with
    | nil => simp
    | cons c l ih =>
      have one : (row c).length * n ^ r ≤ n ^ n := by
        unfold row
        split
        · rw [(volume ..).2, ← Nat.pow_add]
          exact Nat.pow_le_pow_right hn (by assumption)
        · simp
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.succ_mul]
      omega
  have sub : words n (fun _ => none) n ⊆ codes.flatMap row := by
    intro w hw
    obtain ⟨c, hc, hr, hm⟩ := cover w hw
    exact List.mem_flatMap.mpr ⟨c, hc, by simpa [row, hr] using hm⟩
  have allBlank (i : Nat) : blanks (fun _ => none) i = i := by
    induction i <;> simp_all only [blanks, Option.elim_none]
  obtain ⟨nd, len⟩ := volume n (fun _ => none) n
  have h := nd.length_le_of_subset sub
  rw [len, allBlank] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hn : 0 < n ^ n)
  rw [Nat.mul_comm (n ^ r)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (cap codes)

private theorem filled (d : Nat → Option Nat) (n : Nat) :
    ((List.range n).filter fun i => (d i).isSome).length + blanks d n = n := by
  induction n with
  | zero => simp [blanks]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, blanks]
    cases h : d n <;> simp [h, Option.elim] <;> omega

/-- Count the diagonal only once: each owner reveals its own position. -/
theorem longRow {m n : Nat} (s : List Nat) (nd : s.Nodup) (size : s.length = 2*m)
    (pos : 0 < m) (valid : ∀ x ∈ s, x < n) (d : Nat → Nat → Option Nat)
    (own : ∀ x ∈ s, (d x x).isSome = true)
    (pairs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      (d x y).isSome = true ∨ (d y x).isSome = true) :
    ∃ x ∈ s, blanks (d x) n + (m+1) ≤ n := by
  apply Classical.byContradiction
  intro bad
  let row := fun x => (List.range n).filter fun i => (d x i).isSome
  let entries := fun x => (row x).map (Prod.mk x) ++
    ((row x).erase x).map fun y => (y,x)
  have hit : ∀ x, ∀ y ∈ s, (d x y).isSome = true → y ∈ row x := by
    intro x y hy h
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (valid y hy), h⟩
  have cap := Calls.Waves.flatBound s entries (2*m-1) (by
    intro x hx
    have no : ¬ blanks (d x) n + (m+1) ≤ n := fun h => bad ⟨x,hx,h⟩
    have len : (row x).length + blanks (d x) n = n := filled _ _
    simp only [entries, List.length_append, List.length_map,
      List.length_erase_of_mem (hit x x hx (own x hx))]
    omega)
  obtain ⟨unique, len⟩ := Calls.Waves.square s s nd nd
  have count := unique.length_le_of_subset (l₂ := s.flatMap entries) (by
    intro p hp
    obtain ⟨x, hx, e⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp e
    apply List.mem_flatMap.mpr
    by_cases ne : x = y
    · subst y
      exact ⟨x,hx, by simp [entries, hit x x hx (own x hx)]⟩
    rcases pairs x hx y hy ne with a | a
    · exact ⟨x,hx, by simp [entries, hit x y hy a]⟩
    · have mem := (List.mem_erase_of_ne ne).mpr (hit y x hx a)
      exact ⟨y,hy, by simp [entries, mem]⟩)
  rw [len] at count
  have := Nat.le_of_mul_le_mul_left (Nat.le_trans count cap) (by omega)
  omega

end Mesh.S2.Count
