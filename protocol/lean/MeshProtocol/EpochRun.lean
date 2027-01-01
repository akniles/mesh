import MeshProtocol.Splice

namespace MeshProtocol.Splice.CycleRows

variable {α : Type}

/-- An accepted incoming call can create an edge absent from the recipient's
plan. Keep transport separate even on traces exceeding the loss limit. -/
structure Boundary (α : Type) where
  links : α → α → Prop
  front : α → List α
  back : α → List α

namespace Boundary

variable (w : Mesh.World α) (H : Nat) (slots : Nat → Option (α × α))

private def hold (s : Boundary α) (t : Nat) : Nat → α → α → Prop
  | 0 => s.links
  | i+1 => fun x y => hold s t i x y ∧ w.live (t+i+1) x ∧ w.live (t+i+1) y

variable [DecidableEq α]

noncomputable def step (t : Nat) (E : Nat → α → α → Prop) (s : Boundary α) : Boundary α :=
  let targets := fun back row x =>
    let old := plan w E t H row x
    match slots (t/5) with
    | none => old
    | some (z,r) => readMail H back x old (notices w E t H s.front s.back z r x)
  let f := targets false s.front
  let b := targets true s.back
  let next := cutover w E t f b
  ⟨fun x y => next x y = true, fun x => (f x).filter (next x), fun x => (b x).filter (next x)⟩

variable (init : Boundary α)

/-- Only the first four transitions are needed to compute the fifth. -/
noncomputable def run : Nat → Boundary α
  | 0 => init
  | n+1 =>
    let s := run n
    step w H slots (5*n) (fun j => hold w s (5*n) (j-5*n)) s

noncomputable def trace (j : Nat) := hold w (run w H slots init (j/5)) (5*(j/5)) (j%5)

theorem within (n i : Nat) (hi : i < 5) :
    trace w H slots init (5*n+i) = hold w (run w H slots init n) (5*n) i := by
  unfold trace
  rw [show (5*n+i)/5 = n by omega, show (5*n+i)%5 = i by omega]

theorem quiet (n : Nat) : Quiet w (trace w H slots init) (5*n) := by
  intro i hi x y
  rw [Nat.add_assoc, within w H slots init n (i+1) (by omega), within w H slots init n i (by omega)]
  rfl

private theorem localStep (t : Nat) (E F : Nat → α → α → Prop) (s : Boundary α)
    (first : E t = F t) (last : E (t+4) = F (t+4)) :
    step w H slots t E s = step w H slots t F s := by
  have p : plan w E t H = plan w F t H := by
    funext row x
    exact congrArg (fun G => plan w (fun _ => G) t H row x) first
  have c : cutover w E t = cutover w F t := by
    exact congrArg (fun G => cutover w (fun _ => G) t) last
  simp only [step, notices, p, c]

/-- A single graph trace realizes every switch and both filtered lists.
No bound on departures is required to construct this trace. -/
theorem realizes (n : Nat) :
    run w H slots init (n+1) = step w H slots (5*n) (trace w H slots init) (run w H slots init n) := by
  rw [run]
  apply localStep
  · simpa using (within w H slots init n 0 (by decide)).symm
  · simpa using (within w H slots init n 4 (by decide)).symm

theorem boundary (n : Nat) : trace w H slots init (5*n) = (run w H slots init n).links := by
  exact within w H slots init n 0 (by decide)

end Boundary
end MeshProtocol.Splice.CycleRows
