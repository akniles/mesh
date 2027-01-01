import Mathlib.Order.Defs.LinearOrder
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli
import MeshProtocol.Dynamics

namespace Mesh
variable {Id Msg Mem : Type}

/-- The width of a word in bits: wide enough for an identifier and for a counter of ticks up
to `H`. Memory and packets are counted in words, so the price does not depend on how many
bits an identifier has. -/
def wordBits (Id : Type) [Fintype Id] (H : Nat) : Nat :=
  Nat.clog 2 (Fintype.card Id) + Nat.log2 H + 1

/-- The price: what the algorithm chooses, as functions of the size `n`. It is chosen
**before** the set of identifiers, so it cannot depend on it. -/
structure Price where
  /-- A node holds at most `view * (1 + log₂ n)` identifiers. -/
  view : Nat
  /-- Cooldown after a merge start, measured in ticks. -/
  quiet : Nat → Nat
  settle : Nat → Nat
  distance : Nat → Nat
  /-- Words of the whole memory of a node. A word is wide enough for an identifier and for a
  counter of ticks (see `wordBits`). -/
  memory : Nat → Nat
  /-- Words of one packet. -/
  packet : Nat
  /-- Packets of a node in one tick. -/
  peak : Nat → Nat
  /-- Packets of a node in any `T` ticks. -/
  window : Nat → Nat

namespace Execution
variable {P : Protocol Id Msg Mem} {Δ : Nat} (E : Execution P Δ)

/-- Limits of every node at every tick, with `n` the largest network so far. They do
not depend on the tick. A counter of ticks below `H` takes `log₂ H` bits, a constant. A node may link only with the identifiers that it holds. -/
def WithinLimits (W T H : Nat) (price : Price) : Prop := ∀ n t v, t < H → E.AtMostNodes T n t →
  (P.held (E.memory t v)).length ≤ price.view * (1 + Nat.log2 n) ∧
  (∀ u, E.linked t v u → u ∈ P.held (E.memory t v) ∨ .linked u ∈ E.events t v) ∧
  (P.memBits (E.memory t v)).length ≤ W * price.memory n ∧
  P.packetBits ≤ W * price.packet ∧
  E.packets t v ≤ price.peak n ∧
  (T ≤ t + 1 → E.packetsInWindow T t v ≤ price.window n)

end Execution

/-! ## Chance -/

/-- All the random bits of a run: the bit number `i` of node `v` at tick `t`. -/
abbrev Randomness (Id : Type) := Nat × Id × Nat → Bool

/-- Every bit is 0 or 1 with chance one half, and all bits are independent. -/
noncomputable def randomBits (Id : Type) : MeasureTheory.Measure (Randomness Id) :=
  MeasureTheory.Measure.infinitePi fun _ => ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- An oblivious environment. What it chooses (who is online, who gets a contact, which
pairs are allowed, how long a link takes to open and a packet to travel) is fixed before
the run and does not depend on the random bits at all. It may know the algorithm and be as
bad as it likes, but it cannot see the random choices of the nodes. Devices do not switch
off because of the random choices of our protocol; an environment that watches them and
reacts is an attacker, and attackers belong to a later stage. -/
structure Environment (P : Protocol Id Msg Mem) (Δ : Nat) where
  run : Randomness Id → Execution P Δ
  bits_are_used : ∀ ω t v i, (run ω).bits t v i = ω (t, v, i)
  allowed_is_fixed : ∀ ω ω₁ t u v, (run ω).allowed t u v ↔ (run ω₁).allowed t u v
  online_is_fixed : ∀ ω ω₁ t v, (run ω).online t v ↔ (run ω₁).online t v
  contact_is_fixed : ∀ ω ω₁ t v u, (run ω).contact t v u ↔ (run ω₁).contact t v u
  /-- How many ticks the action number `i` of node `u` at tick `s` takes to open a link. -/
  link_delay : Id → Nat → Nat → Nat
  /-- How many ticks a packet sent by action number `i` of node `u` at tick `s` travels. -/
  packet_delay : Id → Nat → Nat → Nat
  link_delay_is_fixed : ∀ ω u s i t, (run ω).finish u s i = some t → t = s + link_delay u s i
  packet_delay_is_fixed : ∀ ω u s i t j,
    (run ω).arrival u s i = some (t, j) → t = s + packet_delay u s i

namespace Environment
variable {P : Protocol Id Msg Mem} {Δ : Nat}

/-- Every assumption holds for every outcome of the random bits. -/
def Admissible (env : Environment P Δ) (k T n₀ a f pct : Nat) (quiet : Nat → Nat) : Prop :=
  ∀ ω, (env.run ω).Admissible k T n₀ a f pct quiet

/-- The chance that connectivity fails. -/
noncomputable def failure (env : Environment P Δ) (T H : Nat) (price : Price) : ENNReal :=
  randomBits Id {ω | ¬ ((env.run ω).KeepsBonds T H ∧ (env.run ω).ShortPaths T H price.settle price.distance)}

end Environment

/-- The goal. Whatever the environment does within the assumptions:
- the limits of a node hold always, and no identifier is guessed;
- connectivity fails with chance at most `ε`. -/
def Protocol.KeepsNetworks [Fintype Id] (P : Protocol Id Msg Mem) (k Δ T n₀ a f pct H : Nat)
    (ε : ENNReal) (price : Price) : Prop :=
  2 * k + 1 ≤ n₀ ∧ Polylog price.settle ∧ Polylog price.distance ∧ Polylog price.memory ∧
  Polylog price.peak ∧ Polylog price.window ∧ Polylog price.quiet ∧
  ∀ env : Environment P Δ, env.Admissible k T n₀ a f pct price.quiet →
    (∀ ω, (env.run ω).NoGuessing ∧ (env.run ω).WithinLimits (wordBits Id H) T H price) ∧
    env.failure T H price ≤ ε

/-- **The theorem of this stage.** For each local budget k, capability parameters a and f and positive cut density, there are a speed of repair (m delays) and a
size of the start (n₀) such that, for every delay Δ and every end of time H, there is a
price, and for every finite set of identifiers there is an algorithm that keeps the networks
together within the limits of this price, with a chance of failure of at most ε.

The speed, the start and **the price do not depend on the delay, on the size of the network,
or on the set of identifiers**. The last is essential. If the price could depend on the set
of identifiers, the algorithm "every node keeps every identifier it hears of" would satisfy
the limits (a view of at most the number of identifiers is a constant) and the theorem would
be about nothing. Here the view must be at most c · (1 + log₂ n) for the largest network n
of the run, for a c that is the same for every set of identifiers.

The set of identifiers is finite (for example all bit strings of 256 bits). Memory and
packets are counted in words of `wordBits` bits, so an identifier costs one word. -/
def Solvable : Prop :=
  ∀ k a f pct : Nat, f < 100 → 0 < pct → pct ≤ 100 → ∀ ε : ENNReal, 0 < ε → ∃ m n₀ : Nat, ∀ Δ H : Nat,
    ∃ price : Price, ∀ (Id : Type) [LinearOrder Id] [Fintype Id],
      ∃ (Msg Mem : Type) (P : Protocol Id Msg Mem),
        P.KeepsNetworks k Δ (m * Δ) n₀ a f pct H ε price

end Mesh
