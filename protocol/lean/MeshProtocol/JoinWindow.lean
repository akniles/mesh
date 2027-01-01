import MeshProtocol.Dynamics
namespace Mesh.Execution
variable {Id Msg Mem : Type} {P : Protocol Id Msg Mem} {Δ : Nat} (E : Execution P Δ)

def Intro (s : Nat) (x y : Id) := E.contact s x y ∨ E.contact s y x

def ReturnStart (T s : Nat) (u v : Id) : Prop :=
  (∃ r, E.linked r u v ∧ r < s ∧ ¬ E.online (r+1) v ∧
    ∀ t, r < t → t < s → ¬ E.online t v) ∧
  ∀ t, s ≤ t → t ≤ s+T → E.allowed t u v

def JoinStart (T s : Nat) (x y : Id) :=
  E.Intro s x y ∨ E.ReturnStart T s x y ∨ E.ReturnStart T s y x

def MixedEdge (T t : Nat) (x y : Id) := ∃ s, s ≤ t ∧ t < s+T ∧
  E.JoinStart T s x y ∧ ¬ E.Settled T s x ∧ ¬ E.Settled T s y

def JoinWindow (T n₀ : Nat) : Prop :=
  (∀ t x, ∃ n < n₀, AtMost n (Path (E.MixedEdge T t) x)) ∧
  ∀ s x y, E.Intro s x y → ¬ E.Settled T s x →
    ∀ t z, s ≤ t → t < s+T → E.Intro t x z → z = y

theorem noThird {T n₀ s t : Nat} {x y z : Id} (h : E.JoinWindow T n₀)
    (first : E.contact s x y) (fresh : ¬ E.Settled T s x)
    (a : s ≤ t) (b : t < s+T) (other : z ≠ y) : ¬ E.contact t z x :=
  fun c => other (h.2 s x y (.inl first) fresh t z a b (.inr c))

end Mesh.Execution
