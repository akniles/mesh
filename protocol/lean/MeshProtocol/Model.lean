import MeshProtocol.Graph
import Mathlib.Data.Set.Card

/-!
# The network in time

The README in Lean: the network, who can do what, the assumptions A1–A3, and the
requirements R1–R3 and R8. Delivery (R4–R7) is not here yet.
**These are the definitions to read. Nothing is proved in this file.**

A4 needs no definition: every node runs the same function `step`.
-/

namespace Mesh

variable {Id Msg Mem : Type}

/-! ## A protocol -/

/-- What a node is told. It is never told that a neighbour or a link is lost. -/
inductive Event (Id Msg : Type)
  | woke                         -- the node itself has just come online
  | contact (u : Id)             -- it was given the identifier of `u`
  | linked (u : Id)              -- a link with `u` has opened
  | received (u : Id) (m : Msg)  -- the neighbour `u` sent `m`

/-- What a node can do, besides changing its memory. -/
inductive Action (Id Msg : Type)
  | link (u : Id)
  | unlink (u : Id)
  | send (u : Id) (m : Msg)

/-- One function for all nodes. Memory and messages have a size in bits, so there
is a way to write them as bits from which they can be read back. -/
structure Protocol (Id Msg Mem : Type) where
  start : Id → Mem
  step : Mem → List (Event Id Msg) → Mem × List (Action Id Msg)
  /-- Whether a node with this memory agrees when `u` opens a link. -/
  accepts : Mem → Id → Prop
  /-- The identifiers written in a message. -/
  mentions : Msg → List Id
  memBits : Mem → List Bool
  msgBits : Msg → List Bool
  mem_readable : Function.Injective memBits
  msg_readable : Function.Injective msgBits

/-! ## An execution -/

/-- One possible history of the network. The environment chooses who is online,
which pairs are allowed, the contacts and the delays. The rest follows. -/
structure Execution (P : Protocol Id Msg Mem) (Δ : Nat) where
  online : Nat → Id → Prop
  allowed : Nat → Id → Id → Prop
  /-- `contact t v u`: at tick `t` node `v` is given the identifier of `u`. -/
  contact : Nat → Id → Id → Prop
  linked : Nat → Id → Id → Prop
  /-- `opened t u v`: a link between `u` and `v` opens after tick `t`. -/
  opened : Nat → Id → Id → Prop
  memory : Nat → Id → Mem
  events : Nat → Id → List (Event Id Msg)
  actions : Nat → Id → List (Action Id Msg)

  -- Pairs have no direction, and both nodes of an allowed pair are online.
  allowed_symm : ∀ {t u v}, allowed t u v → allowed t v u
  allowed_online : ∀ {t u v}, allowed t u v → online t u ∧ u ≠ v
  opened_symm : ∀ {t u v}, opened t u v → opened t v u

  -- At the beginning nobody is online.
  nobody : ∀ v, ¬ online 0 v
  no_links : ∀ u v, ¬ linked 0 u v
  start : ∀ v, memory 0 v = P.start v

  -- An online node follows the protocol. An offline node only keeps its memory.
  runs : ∀ {t v}, online t v →
    (memory (t + 1) v, actions t v) = P.step (memory t v) (events t v)
  sleeps : ∀ {t v}, ¬ online t v → memory (t + 1) v = memory t v ∧ actions t v = []

  -- A link lives while the pair is allowed and neither side closes it.
  link_next : ∀ t u v, linked (t + 1) u v ↔
    allowed (t + 1) u v ∧ (linked t u v ∨ opened t u v) ∧
    .unlink v ∉ actions t u ∧ .unlink u ∉ actions t v

  -- A link opens only if one side asked for it at most `Δ` ticks ago and the other
  -- agrees. If the pair stays allowed and the other keeps agreeing, it does open.
  opened_asked : ∀ {t u v}, opened t u v → ∃ s, s < t ∧ t ≤ s + Δ ∧
    ((.link v ∈ actions s u ∧ P.accepts (memory t v) u) ∨
     (.link u ∈ actions s v ∧ P.accepts (memory t u) v))
  asked_opens : ∀ {s u v}, .link v ∈ actions s u →
    (∀ t, s ≤ t → t ≤ s + Δ → allowed t u v ∧ P.accepts (memory t v) u) →
    ∃ t, s < t ∧ t ≤ s + Δ ∧ opened t u v

  -- A message arrives only if it was sent at most `Δ` ticks ago over a link.
  -- If the link stays, it does arrive.
  received_sent : ∀ {t u v m}, .received u m ∈ events t v →
    ∃ s, s < t ∧ t ≤ s + Δ ∧ linked s u v ∧ .send v m ∈ actions s u
  sent_received : ∀ {s u v m}, .send v m ∈ actions s u →
    (∀ t, s ≤ t → t ≤ s + Δ → linked t u v) →
    ∃ t, s < t ∧ t ≤ s + Δ ∧ .received u m ∈ events t v

  -- Other events tell the truth.
  told_woke : ∀ t v, .woke ∈ events (t + 1) v ↔ online (t + 1) v ∧ ¬ online t v
  told_contact : ∀ t v u, .contact u ∈ events t v ↔ online t v ∧ contact t v u
  told_linked : ∀ t v u, .linked u ∈ events (t + 1) v ↔
    linked (t + 1) u v ∧ opened t u v

namespace Execution

variable {P : Protocol Id Msg Mem} {Δ : Nat} (E : Execution P Δ)

/-- Which identifiers a node can know: its own, from contacts, of nodes that linked
with it, and from messages. -/
inductive Knows : Nat → Id → Id → Prop
  | self (t v) : Knows t v v
  | contact : .contact u ∈ E.events t v → Knows t v u
  | linked : .linked u ∈ E.events t v → Knows t v u
  | message : .received w m ∈ E.events t v → u ∈ P.mentions m → Knows t v u
  | remembers : Knows t v u → Knows (t + 1) v u

/-- The protocol does not guess identifiers. -/
def NoGuessing : Prop := ∀ t v,
  (∀ u, .link u ∈ E.actions t v → E.Knows t v u) ∧
  (∀ u m, .send u m ∈ E.actions t v → ∀ w ∈ P.mentions m, E.Knows t v w)

/-! ## Bonds -/

/-- Nodes that the protocol must keep together. A bond appears when a contact, or
a link with a node that came back, had `T` ticks of peace. Bonds pass from node to
node. A bond of two nodes ends only when one of them goes offline. -/
inductive Bonded (T : Nat) : Nat → Id → Id → Prop
  | self : E.online t v → Bonded T t v v
  | contact : E.contact s u v →
      (∀ t, s ≤ t → t ≤ s + T → E.allowed t u v) → Bonded T (s + T) u v
  | back : E.linked r u v → r < s → (∀ t, r < t → t < s → ¬ E.online t v) →
      ¬ E.online (r + 1) v →
      (∀ t, s ≤ t → t ≤ s + T → E.allowed t u v) → Bonded T (s + T) u v
  | keep : Bonded T t u v → E.online (t + 1) u → E.online (t + 1) v → Bonded T (t + 1) u v
  | symm : Bonded T t u v → Bonded T t v u
  | trans : Bonded T t u v → Bonded T t v w → Bonded T t u w

/-- All nodes bonded with `v`. Below we call them the network of `v`. -/
def network (T t : Nat) (v : Id) : Set Id := {u | E.Bonded T t v u}

/-- No network has ever had more than `n` nodes. -/
def AtMostNodes (T n t : Nat) : Prop := ∀ s ≤ t, ∀ v, (E.network T s v).encard ≤ n

/-! ## Assumptions -/

/-- Changes near one node: `u` goes offline, comes online, loses the link with this
node, or makes a contact with it. -/
inductive Change (Id : Type)
  | off (u : Id)
  | on (u : Id)
  | broken (u : Id)
  | contact (u : Id)

/-- The change happens near `v` between the ticks `t` and `t + 1`. -/
def Near (t : Nat) (v : Id) : Change Id → Prop
  | .off u => E.online t u ∧ ¬ E.online (t + 1) u ∧ (u = v ∨ E.linked t v u)
  | .on u => ¬ E.online t u ∧ E.online (t + 1) u ∧
      (u = v ∨ ∃ r ≤ t, E.linked r v u ∧ ∀ s, r < s → s ≤ t → ¬ E.online s u)
  | .broken u => E.linked t v u ∧ E.online (t + 1) v ∧ E.online (t + 1) u ∧
      ¬ E.allowed (t + 1) v u
  | .contact u => E.contact t v u ∨ E.contact t u v

/-- A1. In any `T` ticks there are at most `k` changes near any one node. -/
def FewChanges (k T : Nat) : Prop := ∀ t v,
  {c : Nat × Change Id | t ≤ c.1 ∧ c.1 < t + T ∧ E.Near c.1 v c.2}.encard ≤ k

/-- A2. A node is not allowed to link with at most `k` nodes of its component. -/
def MostPairsAllowed (k : Nat) : Prop := ∀ t v,
  {u | u ≠ v ∧ Path (E.linked t) v u ∧ ¬ E.allowed t v u}.encard ≤ k

/-- A3. Nothing is taken from a network of 2 to `n₀ - 1` nodes. -/
def SmallNetworksGrow (T n₀ : Nat) : Prop := ∀ t u v,
  E.Bonded T t u v → u ≠ v → (E.network T t v).encard < n₀ → E.allowed (t + 1) u v

/-! ## Requirements -/

/-- R1 and R2. Bonded nodes are always in one component. -/
def KeepsBonds (T : Nat) : Prop := ∀ t u v, E.Bonded T t u v → Path (E.linked t) u v

/-- One can come from `a` to `b` by at most `l` steps. -/
inductive Within (Step : α → α → Prop) : Nat → α → α → Prop
  | here (l a) : Within Step l a a
  | next : Within Step l a b → Step b c → Within Step (l + 1) a c

/-- R3. Nodes that were bonded for `S n` ticks have a path of at most `L n` links. -/
def ShortPaths (T : Nat) (S L : Nat → Nat) : Prop := ∀ n t u v,
  E.AtMostNodes T n (t + S n) →
  (∀ s, t ≤ s → s ≤ t + S n → E.Bonded T s u v) →
  Within (E.linked (t + S n)) (L n) u v

/-- Bits that the node sends and receives at one tick. -/
def traffic (t : Nat) (v : Id) : Nat :=
  ((E.actions t v).map fun
    | .send _ m => (P.msgBits m).length
    | _ => 0).sum +
  ((E.events t v).map fun
    | .received _ m => (P.msgBits m).length
    | _ => 0).sum

/-- R8, without computation: a function in Lean has no running time. -/
def KeepsLimits (T : Nat) (links memory traffic : Nat → Nat) : Prop := ∀ n t v,
  E.AtMostNodes T n (t + T) →
  {u | E.linked t v u}.encard ≤ links n ∧
  (P.memBits (E.memory t v)).length ≤ memory n ∧
  ((List.range T).map fun i => E.traffic (t + i) v).sum ≤ traffic n

end Execution

/-- What the protocol costs, as functions of the number of nodes. -/
structure Price where
  settling : Nat → Nat  -- S
  distance : Nat → Nat  -- L
  links : Nat → Nat     -- d
  memory : Nat → Nat    -- M
  traffic : Nat → Nat   -- B

/-- The goal of M2: whatever the environment does within the assumptions, the
protocol meets R1–R3 and R8. How the price must grow is said in the README. -/
def Protocol.KeepsNetworks (P : Protocol Id Msg Mem) (k Δ T n₀ : Nat) (price : Price) : Prop :=
  ∀ E : Execution P Δ,
    E.FewChanges k T → E.MostPairsAllowed k → E.SmallNetworksGrow T n₀ →
    E.NoGuessing ∧ E.KeepsBonds T ∧ E.ShortPaths T price.settling price.distance ∧
    E.KeepsLimits T price.links price.memory price.traffic

end Mesh
