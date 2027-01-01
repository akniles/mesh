import MeshProtocol.ChannelRun
namespace Mesh.Channel.Run
variable {Id Addr M : Type} {P : Machine Id Addr M} {Δ T : Nat} (E : Run P Δ T)
inductive Change (Id : Type)
  | off (u : Id)
  | on (u : Id)
  | broken (u : Id)
  | contact (u : Id)

def Intro (s : Nat) (x y : Id) := E.intro s x y ∨ E.intro s y x

def Near (t : Nat) (v : Id) : Change Id → Prop
  | .off u => E.online t u ∧ ¬ E.online (t+1) u ∧ (u = v ∨ E.linked t v u)
  | .on u => ¬ E.online t u ∧ E.online (t+1) u ∧
      (u = v ∨ ∃ r ≤ t, E.linked r v u ∧ ∀ s, r < s → s ≤ t → ¬ E.online s u)
  | .broken u => E.linked t v u ∧ E.online (t+1) v ∧ E.online (t+1) u ∧ E.broken (t+1) v u
  | .contact u => E.Intro t v u

def FewChanges (k : Nat) := ∀ t v,
  AtMost k (fun c : Nat × Change Id => t ≤ c.1 ∧ c.1 < t+T ∧ E.Near c.1 v c.2)

def CapablePeer (t : Nat) (v u : Id) := u ≠ v ∧ E.online t u ∧ E.capable u = true

def CapablePairsAllowed (f : Nat) := ∀ t v, E.online t v → ∀ m,
  AtMost m (E.CapablePeer t v) →
    AtMost (f*m/100) (fun u => E.CapablePeer t v u ∧ ¬ E.dial t v u)

def EnoughCapable (n₀ a : Nat) := ∀ t v m,
  (¬ ∃ n < n₀, AtMost n (E.bond t v)) →
  AtMost m (fun u => E.bond t v u ∧ E.capable u = true) → AtMost (a*m) (E.bond t v)

def Settled (t : Nat) (u : Id) := ∀ s, s ≤ t → t ≤ s+T → E.online s u

def MergeStart (s : Nat) (u v : Id) :=
  E.intro s u v ∧ E.Settled s u ∧ E.Settled s v ∧ ¬ E.bond s u v

def InMerge (s : Nat) (u v : Id) (t : Nat) (x : Id) :=
  ∃ z, (E.bond s u z ∨ E.bond s v z) ∧
    (∀ r, s ≤ r → r ≤ t → E.online r z) ∧ E.bond t z x

def SizeAt (s n : Nat) := E.toTrace.Size n s ∧ ∀ m, E.toTrace.Size m s → n ≤ m

def RareMerges (quiet : Nat → Nat) :=
  ∀ s u v n t x y, E.MergeStart s u v → E.SizeAt s n →
    s ≤ t → t < s + quiet n → E.MergeStart t x y →
    (E.InMerge s u v t x ∨ E.InMerge s u v t y) →
    s = t ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))

def Contributor (s t : Nat) (v x : Id) :=
  E.Settled s x ∧ (∀ r, s ≤ r → r ≤ t → E.online r x) ∧ E.bond t v x

def TwoOrigins (W : Nat → Nat) :=
  ∀ s t n v, s ≤ t → t < s + W n → E.SizeAt t n → ∀ x y z,
    E.Contributor s t v x → E.Contributor s t v y → E.Contributor s t v z →
    E.bond s x y ∨ E.bond s x z ∨ E.bond s y z

def Fresh (t : Nat) (x y : Id) := ∃ s, s ≤ t ∧ t < s+T ∧
  E.Intro s x y ∧ ¬ E.Settled s x ∧ ¬ E.Settled s y

def Mixed (t : Nat) (x y : Id) := ∃ s, s ≤ t ∧ t < s+T ∧
  (E.Intro s x y ∨ E.toTrace.Back T s x y ∨ E.toTrace.Back T s y x) ∧
  ¬ E.Settled s x ∧ ¬ E.Settled s y

def JoinWindow (n₀ : Nat) :=
  (∀ t x, ∃ n < n₀, AtMost n (Path (E.Mixed t) x)) ∧
  ∀ s x y, E.Intro s x y → ¬ E.Settled s x →
    ∀ t z, s ≤ t → t < s+T → E.Intro t x z → z = y

def Admissible (k n₀ a f pct : Nat) (quiet : Nat → Nat) :=
  E.FewChanges k ∧ E.CapablePairsAllowed f ∧ E.EnoughCapable n₀ a ∧
  E.toTrace.DenseCuts T pct ∧ E.toTrace.SmallSurvive n₀ ∧
  (∀ t x, ∃ n < n₀, AtMost n (Path (E.Fresh t) x)) ∧
  E.RareMerges quiet ∧ E.TwoOrigins quiet ∧ E.JoinWindow n₀
end Mesh.Channel.Run
