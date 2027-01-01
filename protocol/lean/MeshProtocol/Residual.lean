import MeshProtocol.SingleRepair

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)
  {k T n₀ a f pct s : Nat} {W : Nat → Nat} {b : Randomness Id} {u v : Id}

/-- Parent: persistence after simultaneous reset. A failure between survivors
requires a departure or a training link absent from singleton replay. -/
theorem residualLoss (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (time : 2*n₀*Δ ≤ T) (pctOk : pct ≤ 100) (threshold : 200*k < pct*n₀)
    (bond : (env.run b).Bonded T (s+1+T) u v)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (fail : ¬ Path ((env.run b).linked (s+1+T+1)) u v) :
    ∃ x y r, (env.run b).Bonded T (s+1+T) u x ∧ (env.run b).linked r x y ∧ r < s+1 ∧
      (env.run b).Bonded T (s+1+T) x y ∧ ¬ (env.run b).allowed (s+1+T+1) x y ∧
      (¬ (env.run b).online (s+1+T+1) x ∨ ¬ (env.run b).online (s+1+T+1) y ∨
        (¬ (env.run (select fun i j => i = x ∧ j = y)).linked r x y) ∧
        ¬ ∃ p, (env.run b).contact p x y ∧ p+Δ ≤ r ∧
          ∀ t, p ≤ t → t ≤ r → (env.run b).allowed t x y) := by
  obtain ⟨x,y,r,m,l,gap,sleep,out,av,_,lost,sep,large⟩ := wakeLoss env adm pos delay bond off bits fail
  have xy : (env.run b).Bonded T (s+1+T) x y := .back l gap sleep out av
  refine ⟨x,y,r,m,l,gap,xy,lost,?_⟩
  by_cases ox : (env.run b).online (s+1+T+1) x
  · right
    by_cases oy : (env.run b).online (s+1+T+1) y
    · right
      let R := fun i j => i = x ∧ j = y
      have no : ¬ (env.run (select R)).linked r x y := by
        intro old
        have replay : (env.run (select R)).Bonded T (s+1+T) x y := .back old gap
          (fun t a h on => sleep t a h ((env.online_is_fixed _ b _ _).mp on))
          (fun on => out ((env.online_is_fixed _ b _ _).mp on))
          (fun t a h => (env.allowed_is_fixed b _ _ _ _).mp (av t a h))
        apply sep
        exact singleReturnRepair env adm pos delay time pctOk threshold (fun z hz => off z (m.trans hz))
          xy ⟨.inr (.inr ⟨r,gap,l⟩),av⟩ ox oy bits last replay (large _ replay)
          (Path ((env.run b).linked (s+1+T+1)) u)
          (fun _ _ e => ⟨fun p => p.next e,fun p => p.next (reverseLink (env.run b) e)⟩)
      refine ⟨no,?_⟩
      rintro ⟨p,c,h,a⟩
      exact no (trained env R ⟨rfl,rfl⟩ c h a)
    exact .inl oy
  exact .inl ox
end Mesh.Replay
