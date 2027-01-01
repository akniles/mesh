import Std

namespace Mesh.DeltaMail

/- One direction of an ordinary link. A batch is an opaque value.
   No frame and an explicit repeat frame have different meanings. -/
variable {α : Type} [DecidableEq α]

def encode (saved : Option α) : Option α → Option (Option α)
  | none => none
  | some a => some (if saved = some a then none else some a)

def decode (saved : Option α) : Option (Option α) → Option α
  | none => none
  | some none => saved
  | some (some a) => some a

def pass {β : Type} (ok : Bool) (x : Option β) := if ok then x else none

/-- Even a link closed at the end can carry a final batch. A departing
    sender cannot. Discard both copies unless the old link continues. -/
theorem step (tx rx batch : Option α) (alive keep : Bool)
    (sync : tx = rx) (retained : keep = true → alive = true) :
    let received := decode rx (pass alive (encode tx batch))
    received = pass alive batch ∧ pass keep batch = pass keep received := by
  subst rx
  cases alive <;> cases keep <;> cases batch <;> simp_all [pass, encode, decode]
  all_goals split <;> simp_all

/-- For arbitrary sequences, including empty rounds and reopened links,
    track the sender and receiver independently from cold caches. -/
def caches (batch : Nat → Option α) (alive keep : Nat → Bool) :
    Nat → Option α × Option α
  | 0 => (none, none)
  | t+1 =>
    let (tx, rx) := caches batch alive keep t
    (pass (keep t) (batch t),
     pass (keep t) (decode rx (pass (alive t) (encode tx (batch t)))))

theorem exactMail (batch : Nat → Option α) (alive keep : Nat → Bool)
    (retained : ∀ t, keep t = true → alive t = true) (t : Nat) :
    let c := caches batch alive keep t
    decode c.2 (pass (alive t) (encode c.1 (batch t))) = pass (alive t) (batch t) := by
  have sync : ∀ s, (caches batch alive keep s).1 = (caches batch alive keep s).2 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => exact (step _ _ (batch s) _ _ ih (retained s)).2
  exact (step _ _ (batch t) _ _ (sync t) (retained t)).1

end Mesh.DeltaMail
