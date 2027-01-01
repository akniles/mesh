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

private theorem assignment {n i : Nat} {w : List Nat}
    (hw : w ∈ words n (fun _ => none) i) :
    ∃ f : Nat → Nat, (∀ j < i, f j < n) ∧ ∀ d : Nat → Option Nat,
      (∀ j < i, ∀ a, d j = some a → a = f j) → w ∈ words n d i := by
  induction i generalizing w with
  | zero => exact ⟨fun _ => 0, by simp, fun _ _ => hw⟩
  | succ i ih =>
    rw [words] at hw
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨f, bound, fit⟩ := ih hv
    have lt : a < n := List.mem_range.mp ha
    refine ⟨fun j => if j = i then a else f j, ?_, ?_⟩
    · intro j hj
      dsimp only
      split
      · exact lt
      · exact bound j (by omega)
    intro d ok
    rw [words]
    refine List.mem_flatMap.mpr ⟨a, ?_, List.mem_map.mpr ⟨v, fit d ?_, rfl⟩⟩
    · cases e : d i with
      | none => exact ha
      | some b => simpa [Option.elim] using (ok i (by omega) b e).symm
    · intro j hj b e
      simpa [Nat.ne_of_lt hj] using ok j (by omega) b e

/-- `readID c i a` reveals the ID (i,a). No decoder or common choice of
    a long row is required from the protocol. -/
theorem viewBound {Code : Type} {m n : Nat} (hn : 0 < n) (codes : List Code)
    (s : List Nat) (nd : s.Nodup) (size : s.length = 2*m) (pos : 0 < m)
    (valid : ∀ x ∈ s, x < n) (readID : Code → Nat → Nat → Prop)
    (views : ∀ f : Nat → Nat, (∀ i < n, f i < n) → ∃ c : Nat → Code,
      (∀ x ∈ s, c x ∈ codes) ∧
      (∀ x ∈ s, ∀ i < n, ∀ a, readID (c x) i a → a = f i) ∧
      (∀ x ∈ s, readID (c x) x (f x)) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → readID (c x) y (f y) ∨ readID (c y) x (f x))) :
    n ^ (m+1) ≤ codes.length := by
  classical
  let decode := fun c i => if h : ∃ a, readID c i a then some h.choose else none
  have hit (c i a) (h : readID c i a) : (decode c i).isSome = true := by
    simp [decode, show ∃ b, readID c i b from ⟨a,h⟩]
  apply stateBound n (m+1) hn codes decode
  intro w hw
  obtain ⟨f, bound, fit⟩ := assignment hw
  obtain ⟨c, mem, sound, own, pairs⟩ := views f bound
  obtain ⟨x, hx, len⟩ := longRow s nd size pos valid (fun x => decode (c x))
    (fun x hx => hit _ _ _ (own x hx)) (fun x hx y hy ne =>
      (pairs x hx y hy ne).imp (hit _ _ _) (hit _ _ _))
  refine ⟨c x, mem x hx, len, fit _ ?_⟩
  intro j hj a e
  unfold decode at e
  split at e
  · rename_i h
    exact (Option.some.inj e).symm.trans (sound x hx j hj _ h.choose_spec)
  · contradiction

end Mesh.S2.Count
