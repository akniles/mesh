import MeshProtocol.S2Calls

namespace Mesh.S2.Calls.Waves

/-- Same departures, different admissibility after Flood adds links. -/
theorem replay {W : Nat} (pos : 0 < W) :
    let r := plan 7 W (fun z => z < 2)
    r.ArchivedBudget (line 7) W 1 ∧
    ∃ p, (line 7).Ready p ∧
      ¬ r.Budget (fun i => (r.run ((line 7).start p) i).edge) W 1 := by
  let r := plan 7 W (fun z => z < 2)
  obtain ⟨p,h⟩ := (line 7).prepared
  have ready := h p (Nat.le_refl _)
  refine ⟨budget 7 W 1 (by decide) _, p, ready, ?_⟩
  intro ok
  obtain ⟨l,cap,mem⟩ := ok 0 W
  have alive : r.live W 0 := by simp [r, plan]
  have both : ∀ z : Nat, z = 4 ∨ z = 5 → z ∈ l := by
    intro z hz
    have az : r.live W z := by rcases hz with rfl | rfl <;> simp [r, plan]
    have gone : ¬ r.live (W+1) z := by rcases hz with rfl | rfl <;> simp [r, plan]
    apply mem W (by omega) (by omega) z alive _ az gone
    cases W with
    | zero => omega
    | succ t =>
      exact (World.sideStart ready).direct (by decide : 0 ∈ (line 7).nodes)
        (by rcases hz with rfl | rfl <;> decide) alive az (by omega)
  have a := both 4 (.inl rfl)
  have b := both 5 (.inr rfl)
  match l with
  | [] => simp at a
  | x :: xs =>
    have nil : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at cap; omega)
    simp [nil] at a b
    omega

end Mesh.S2.Calls.Waves
