import MeshProtocol.Algorithm

namespace Mesh.Algorithm
variable {Id : Type} [DecidableEq Id]

/-- The rest of the tick emits exactly the actions it would have emitted without
these introductions. Every introduction is dialed, even by a settled node. -/
theorem doubleContact (p : Params) (m : Mem Id p) (b c : Id) (bits : Nat → Bool) :
    let r := step p m [.woke] bits
    step p m [.woke, .contact b, .contact c] bits = (r.1, .link b :: .link c :: r.2) := by
  rfl

theorem contactPrefix (p : Params) (m : Mem Id p) (u : Id)
    (es : List (Event Id (Msg Id p))) (bits : Nat → Bool) :
    let r := step p m es bits
    step p m (.contact u :: es) bits = (r.1, .link u :: r.2) := by
  rfl

/-- No event order or subsequent random phase can suppress an introduction. -/
theorem dialEveryContact (p : Params) (m : Mem Id p) (u : Id)
    (es : List (Event Id (Msg Id p))) (bits : Nat → Bool) (hc : .contact u ∈ es) :
    .link u ∈ (step p m es bits).2 := by
  have dial : .link u ∈ (runAll (fun e m => onEvent m e) es m).2 := by
    induction es generalizing m with
    | nil => simp at hc
    | cons e rest ih =>
      rw [runAll]
      apply List.mem_append.mpr
      rcases List.mem_cons.mp hc with h | h
      · subst e; exact .inl (by simp [onEvent, onContact])
      · exact .inr (ih _ h)
  simp only [step, Out.then, List.mem_append]
  exact .inl (.inl (.inl (.inl dial)))

end Mesh.Algorithm
