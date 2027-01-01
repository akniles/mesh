import MeshProtocol.S2

namespace Mesh.S2.Calls

variable {Id State : Type}

/-- Local state includes the incident graph, clock and fixed choice tape.
`alone` processes a round in which no interaction with another survivor occurs. -/
structure Rule (Id State : Type) where
  dial : State → Id → Prop
  alone : State → State

structure Trace (Id State : Type) where
  view : Nat → Id → State
  edge : Nat → Id → Id → Prop

def touched (p : Rule Id State) (r : Trace Id State) (t : Nat) (u v : Id) :=
  r.edge t u v ∨ p.dial (r.view t u) v ∨ p.dial (r.view t v) u

/-- Necessary transition properties for the run retaining just u and v from d.
Before d other nodes may interact arbitrarily. -/
structure PairRun (p : Rule Id State) (r : Trace Id State) (u v : Id) (d : Nat) : Prop where
  initial : ¬r.edge 0 u v
  necessary : ∀ t, r.edge (t+1) u v → touched p r t u v
  quiet : ∀ t, d ≤ t+1 → ¬touched p r t u v →
    r.view (t+1) u = p.alone (r.view t u) ∧ r.view (t+1) v = p.alone (r.view t v)
  ends : ∀ t, d ≤ t → ∀ z, r.edge t u z → z = v

/-- Each row comes from a different run, retaining only its row owner from d. -/
structure Solo (p : Rule Id State) (r : Trace Id State) (s : Nat → Id → State)
    (u : Id) (d : Nat) : Prop where
  common : ∀ t, t < d → r.view t u = s t u
  step : ∀ t, d ≤ t+1 → s (t+1) u = p.alone (s t u)

variable {p : Rule Id State} {r : Trace Id State} {s : Nat → Id → State}
  {u v : Id} {d R : Nat}

def recorded (p : Rule Id State) (s : Nat → Id → State) (endTick : Nat) (u v : Id) :=
  ∃ t, t < endTick ∧ p.dial (s t u) v

theorem cover (hd : 0 < d) (hne : u ≠ v) (pair : PairRun p r u v d)
    (a : Solo p r s u d) (b : Solo p r s v d)
    (window : ∃ i, d ≤ i ∧ i ≤ d+R ∧ Path (r.edge i) u v) :
    recorded p s (d+R) u v ∨ recorded p s (d+R) v u := by
  apply Classical.byContradiction
  intro miss
  have inv (i : Nat) (hi : i ≤ d+R) : ¬r.edge i u v ∧
      r.view i u = s i u ∧ r.view i v = s i v := by
    induction i with
    | zero => exact ⟨pair.initial, a.common 0 hd, b.common 0 hd⟩
    | succ t ih =>
      obtain ⟨off, hu, hv⟩ := ih (by omega)
      have silent : ¬touched p r t u v := by
        unfold touched
        rw [hu, hv]
        rintro (e | x | y)
        · exact off e
        · exact miss (.inl ⟨t, hi, x⟩)
        · exact miss (.inr ⟨t, hi, y⟩)
      refine ⟨fun e => silent (pair.necessary t e), ?_⟩
      by_cases h : d ≤ t+1
      · obtain ⟨x, y⟩ := pair.quiet t h silent
        rw [x, y, hu, hv, a.step t h, b.step t h]
        exact ⟨rfl, rfl⟩
      · exact ⟨a.common _ (by omega), b.common _ (by omega)⟩
  obtain ⟨i, lo, hi, path⟩ := window
  have stuck (z : Id) (walk : Path (r.edge i) u z) : u = z := by
    induction walk with
    | here => rfl
    | step _ e ih =>
      rw [← ih] at e
      have eq := pair.ends i lo _ e
      rw [eq] at e
      exact False.elim ((inv i hi).1 e)
  exact hne (stuck v path)

end Mesh.S2.Calls
