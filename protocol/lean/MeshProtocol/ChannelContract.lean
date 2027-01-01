import MeshProtocol.Dynamics

/-! Observable contract; the execution layer must derive bond and descriptor provenance. -/
namespace Mesh.Channel
variable {Id Addr : Type}
structure Trace (Id Addr : Type) where
  online : Nat → Id → Prop
  addr : Nat → Id → Addr
  intro : Nat → Id → Id → Prop
  dial : Nat → Id → Id → Prop
  linked : Nat → Id → Id → Prop
  bond : Nat → Id → Id → Prop

namespace Trace
variable (E : Trace Id Addr)

def ChannelAt (T t : Nat) (u v : Id) := ∃ s, s ≤ t ∧ t ≤ s+T ∧ (E.intro s u v ∨ E.intro s v u)

def Transport (T : Nat) : Prop :=
  (∀ t u, E.online t u → E.online (t+1) u → E.addr t u = E.addr (t+1) u) ∧
  (∀ t u v, E.dial t u v → u ≠ v ∧ E.online t u ∧ E.online t v) ∧
  (∀ t u v, E.linked t u v → u ≠ v ∧ E.online t u ∧ E.online t v ∧ E.linked t v u) ∧
  (∀ t u v, E.ChannelAt T t u v → u ≠ v ∧ E.online t u ∧ E.online t v) ∧
  (∀ s u v, E.intro s u v → E.bond (s+T) u v)

def Direction (s d : Nat) (u v : Id) := ∀ t, s ≤ t → t ≤ d → E.dial t u v

def Handshake (s d : Nat) (u v : Id) (a : Addr) :=
  s < d ∧ E.addr s v = a ∧ E.Direction s d u v

theorem stale {s d : Nat} {u v : Id} {a : Addr} (h : E.addr s v ≠ a) :
    ¬ E.Handshake s d u v a := fun x => h x.2.1

def DenseCuts (T pct : Nat) := ∀ t v (A B : List Id),
  A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) →
  (∀ x, E.bond t v x ↔ x ∈ A ∨ x ∈ B) →
  AtMost ((100-pct)*(A.length*B.length)/100) (fun p : Id × Id =>
    p.1 ∈ A ∧ p.2 ∈ B ∧ ¬ (E.Direction (t-T) t p.1 p.2 ∨ E.Direction (t-T) t p.2 p.1))

def SmallSurvive (n₀ : Nat) := ∀ t u v, E.bond t u v → u ≠ v →
  (∃ n < n₀, AtMost n (E.bond t v)) → E.online (t+1) u ∧ E.online (t+1) v

def Size (n t : Nat) := ∀ s ≤ t, ∀ u, AtMost n (E.bond s u)
def Continuous (s d : Nat) (u v : Id) := ∀ t, s ≤ t → t ≤ d → E.bond t u v

def Recovery (R H : Nat) :=
  (∀ t u v, t < H → E.bond t u v → (t = 0 ∨ ¬ E.bond (t-1) u v) → Path (E.linked t) u v) ∧
  (∀ t u v, t+R < H → E.Continuous t (t+R) u v →
    ∃ r, t ≤ r ∧ r ≤ t+R ∧ Path (E.linked r) u v)

def ShortWindows (R H : Nat) (S L : Nat → Nat) := ∀ n t u v, t+S n+R < H →
  E.Size n (t+S n+R) → E.Continuous t (t+S n+R) u v →
  ∃ r, t+S n ≤ r ∧ r ≤ t+S n+R ∧ Execution.Within (E.linked r) (L n) u v

def Success (R H : Nat) (S L : Nat → Nat) := E.Recovery R H ∧ E.ShortWindows R H S L

theorem shortZero {H : Nat} {S L : Nat → Nat} : E.ShortWindows 0 H S L ↔
    ∀ n t u v, t+S n < H → E.Size n (t+S n) → E.Continuous t (t+S n) u v →
      Execution.Within (E.linked (t+S n)) (L n) u v := by
  constructor
  · intro h n t u v a b c
    obtain ⟨r, lo, hi, p⟩ := h n t u v a b c
    have : r = t+S n := by omega
    exact this ▸ p
  · intro h n t u v a b c
    exact ⟨_, Nat.le_refl _, Nat.le_refl _, h n t u v a b c⟩
end Trace
end Mesh.Channel
