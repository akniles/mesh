namespace Mesh.S2.Admission

def inbox (A : Nat → List Nat) (live : List Nat) (v : Nat) :=
  live.filter fun u => v ∈ A u

def admit (box : List Nat) (h u : Nat) : Prop :=
  u ∈ box ∧ (box.filter fun z => u < z).length < h

/-- For distinct live IDs the count is exactly the number of intervening ranks. -/
theorem band (A : Nat → List Nat) (live : List Nat)
    (archive : ∀ u ∈ live, ∀ v ∈ live, v ∈ A u ↔ u < v)
    (h u v : Nat) (hv : v ∈ live) :
    admit (inbox A live v) h u ↔
      u ∈ live ∧ u < v ∧ (live.filter fun z => z < v && u < z).length < h := by
  have box : inbox A live v = live.filter (fun z => z < v) := by
    apply List.filter_congr
    intro z hz
    simp [archive z hz v hv]
  rw [admit, box, List.mem_filter, List.filter_filter]
  simp [and_assoc, Bool.and_comm]

end Mesh.S2.Admission
