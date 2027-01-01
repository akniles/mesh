import MeshProtocol.Labels

namespace Mesh.Band.Spread

/-- One singleton repeatedly advertises itself across every crossing.
The other side is a fixed band numbered from its minimum ID. Each relay
forwards to its packet and itself, optionally taking only the first p
local ranks. Count decoded, deduplicated calls, not accepted links.
One epoch consists of send, forward and dial. -/
def calls (n r : Nat) (cap : Option Nat) (linked : Nat → Prop) (x : Nat) :=
  x < n ∧ ∃ b, linked b ∧ b < n ∧ b ≤ x+r ∧ x ≤ b+r ∧
    ∀ p, cap = some p → x < (b-r)+p

/-- Even one initial crossing suffices. The propagation premise only
requires installation for a fresh call and retention for a repeated one;
additional crossings cannot reduce the lower bound. -/
theorem full {n r : Nat} {linked : Nat → Nat → Prop} (seed : linked 0 0)
    (install : ∀ t x, calls n r none (linked t) x → linked (t+1) x)
    (t x : Nat) (inside : x < n) (reach : x ≤ t*r) : linked t x := by
  induction t generalizing x with
  | zero =>
    simp at reach
    exact reach ▸ seed
  | succ t ih =>
    rw [Nat.succ_mul] at reach
    exact install t x ⟨inside,x-r,ih _ (by omega) (by omega),by omega,by omega,
      by omega,by simp⟩

/-- All n callers hit the same recipient in one batch, even if it then
rejects every request. -/
theorem peak {n r : Nat} {linked : Nat → Nat → Prop} (seed : linked 0 0)
    (install : ∀ t x, calls n r none (linked t) x → linked (t+1) x)
    (t : Nat) (wide : n ≤ t*r+1) (x : Nat) (inside : x < n) :
    calls n r none (linked t) x :=
  ⟨inside,x,full seed install t x inside (by omega),inside,by omega,by omega,by simp⟩

/-- Taking the nearest p entries locally stops the spread on this static
input. No other source of crossings is allowed in this upper bound. -/
theorem capped {n r p : Nat} {linked : Nat → Nat → Prop} (width : p ≤ r+1)
    (seed : ∀ x, linked 0 x → x < p)
    (step : ∀ t x, linked (t+1) x → linked t x ∨ calls n r (some p) (linked t) x)
    (t x : Nat) (h : linked t x) : x < p := by
  induction t generalizing x with
  | zero => exact seed x h
  | succ t ih =>
    rcases step t x h with old | ⟨_,b,hb,_,_,_,limit⟩
    · exact ih x old
    have := ih b hb
    have := limit p rfl
    omega

end Mesh.Band.Spread
