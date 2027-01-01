import MeshProtocol.Graph

/-!
# The network in time

The README in Lean: the network, who can do what, the assumptions, and the
requirements. **These are the definitions to read. Nothing is proved in this file.**

The honesty of nodes needs no definition: every node runs the same function `step`.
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
  /-- The memory at the beginning. A node knows its identifier and whether it is capable. -/
  start : Id → Bool → Mem
  /-- The memory, what has arrived, and a stream of random bits that the node uses this tick. -/
  step : Mem → List (Event Id Msg) → (Nat → Bool) → Mem × List (Action Id Msg)
  /-- Whether a node with this memory agrees when `u` opens a link. -/
  accepts : Mem → Id → Prop
  /-- The identifiers written in a message. -/
  mentions : Msg → List Id
  /-- The identifiers of other nodes that the memory holds. -/
  held : Mem → List Id
  memBits : Mem → List Bool
  msgBits : Msg → List Bool
  mem_readable : ∀ {a b}, memBits a = memBits b → a = b
  msg_readable : ∀ {a b}, msgBits a = msgBits b → a = b
  /-- A packet is small, whatever it says. -/
  packetBits : Nat
  packet_small : ∀ m, (msgBits m).length ≤ packetBits

/-! ## An execution -/

/-- One possible history of the network. The environment chooses who is online,
which pairs are allowed, the contacts and the delays. The rest follows. -/
structure Execution (P : Protocol Id Msg Mem) (Δ : Nat) where
  /-- `bits t v i`: the random bit number `i` that node `v` uses at tick `t`. -/
  bits : Nat → Id → Nat → Bool
  /-- Capable nodes are fixed from the start and never change. -/
  capable : Id → Bool
  online : Nat → Id → Prop
  allowed : Nat → Id → Id → Prop
  /-- `contact t v u`: at tick `t` node `v` is given the identifier of `u`. -/
  contact : Nat → Id → Id → Prop
  linked : Nat → Id → Id → Prop
  /-- `opened t u v`: a link between `u` and `v` opens at the start of tick `t`. -/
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
  start : ∀ v, memory 0 v = P.start v (capable v)

  -- An online node follows the protocol. An offline node only keeps its memory.
  runs : ∀ {t v}, online t v →
    (memory (t + 1) v, actions t v) = P.step (memory t v) (events t v) (bits t v)
  sleeps : ∀ {t v}, ¬ online t v → memory (t + 1) v = memory t v ∧ actions t v = []

  -- A link lives while the pair is allowed and neither side closes it.
  link_next : ∀ t u v, linked (t + 1) u v ↔
    allowed (t + 1) u v ∧ (linked t u v ∨ opened (t + 1) u v) ∧
    .unlink v ∉ actions t u ∧ .unlink u ∉ actions t v

  -- A completion belongs to a specific action (source, tick, list index).
  -- Two simultaneous opens still produce only one transition to linked.
  finish : Id → Nat → Nat → Option Nat
  opened_iff : ∀ t u v, opened t u v ↔
    ∃ s i, s < t ∧ t ≤ s + Δ ∧
      (((actions s u)[i]? = some (.link v) ∧ finish u s i = some t ∧ P.accepts (memory t v) u) ∨
       ((actions s v)[i]? = some (.link u) ∧ finish v s i = some t ∧ P.accepts (memory t u) v))
  asked_opens : ∀ {s i u v}, (actions s u)[i]? = some (.link v) →
    (∀ t, s ≤ t → t ≤ s + Δ → allowed t u v ∧ P.accepts (memory t v) u) →
    ∃ t, s < t ∧ t ≤ s + Δ ∧ finish u s i = some t

  -- Match occurrences, not values: identical control frames are distinct.
  arrival : Id → Nat → Nat → Option (Nat × Nat)
  unique_source : ∀ {u s i r h v m t j},
    (actions s u)[i]? = some (.send v m) → (actions r u)[h]? = some (.send v m) →
    arrival u s i = some (t, j) → arrival u r h = some (t, j) → s = r ∧ i = h
  received_sent : ∀ t j u v m, (events t v)[j]? = some (.received u m) ↔
    ∃ s i, s < t ∧ t ≤ s + Δ ∧ linked s u v ∧ online t v ∧
      (actions s u)[i]? = some (.send v m) ∧ arrival u s i = some (t, j)
  sent_received : ∀ {s i u v m}, (actions s u)[i]? = some (.send v m) →
    (∀ t, s ≤ t → t ≤ s + Δ → linked t u v) →
    ∃ t j, s < t ∧ t ≤ s + Δ ∧ arrival u s i = some (t, j)

  initial_events : ∀ v, events 0 v = []
  once : ∀ t v (i j : Nat) (e : Event Id Msg), (events t v)[i]? = some e → (events t v)[j]? = some e →
    (∀ u m, e ≠ .received u m) → i = j
  -- Other events tell the truth.
  told_woke : ∀ t v, .woke ∈ events (t + 1) v ↔ online (t + 1) v ∧ ¬ online t v
  told_contact : ∀ t v u, .contact u ∈ events t v ↔ online t v ∧ contact t v u
  told_linked : ∀ t v u, .linked u ∈ events (t + 1) v ↔
    linked (t + 1) u v ∧ ¬ linked t u v

namespace Execution

variable {P : Protocol Id Msg Mem} {Δ : Nat} (E : Execution P Δ)

/-- Which identifiers a node can use: its own, from contacts, of nodes that linked
with it, of the sender of a message, and from messages, and then only as long as its memory holds them. -/
inductive Knows : Nat → Id → Id → Prop
  | self (t v) : Knows t v v
  | contact : .contact u ∈ E.events t v → Knows t v u
  | linked : .linked u ∈ E.events t v → Knows t v u
  | sender : .received u m ∈ E.events t v → Knows t v u
  | message : .received w m ∈ E.events t v → u ∈ P.mentions m → Knows t v u
  | remembers : Knows t v u → u ∈ P.held (E.memory (t + 1) v) → Knows (t + 1) v u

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
def network (T t : Nat) (v : Id) : Id → Prop := E.Bonded T t v

/-- No network has ever had more than `n` nodes. -/
def AtMostNodes (T n t : Nat) : Prop := ∀ s ≤ t, ∀ v, AtMost n (E.network T s v)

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

/-- In any `T` ticks there are at most `k` changes near any one node. -/
def FewChanges (k T : Nat) : Prop := ∀ t v,
  AtMost k (fun c : Nat × Change Id => t ≤ c.1 ∧ c.1 < t + T ∧ E.Near c.1 v c.2)

/-- Online capable peers of `v` at tick `t`. -/
def CapablePeer (t : Nat) (v u : Id) : Prop := u ≠ v ∧ E.online t u ∧ E.capable u = true

/-- Most pairs with capable nodes are allowed: every online node is forbidden to link
with at most `f` percent of the online capable nodes. Pairs of two ordinary nodes are not
limited. If there are at most `m` such peers, at most `f * m / 100` are forbidden. -/
def CapablePairsAllowed (f : Nat) : Prop := ∀ t v, E.online t v → ∀ m,
  AtMost m (E.CapablePeer t v) →
    AtMost (f * m / 100) (fun u => E.CapablePeer t v u ∧ ¬ E.allowed t v u)

/-- The same with a fixed number `q` of forbidden peers instead of a percent. It is not
used in `Admissible`; see the README for why it matters. -/
def FewCapablePairsForbidden (q : Nat) : Prop := ∀ t v, E.online t v →
  AtMost q (fun u => E.CapablePeer t v u ∧ ¬ E.allowed t v u)

/-- At least one in `a` is capable once this class reaches `n₀` (inclusive). -/
def EnoughCapable (T n₀ a : Nat) : Prop := ∀ t v m,
  (¬ ∃ n < n₀, AtMost n (E.network T t v)) →
  AtMost m (fun u => E.Bonded T t v u ∧ E.capable u = true) → AtMost (a * m) (E.network T t v)

/-- Each cut of a whole bond class has at least `pct` percent allowed pairs.
Count missing pairs once, oriented from A to B. The target uses finite Id. -/
def CutsOver (T pct lookback : Nat) : Prop := ∀ t v (A B : List Id),
  A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) →
  (∀ x, E.network T t v x ↔ x ∈ A ∨ x ∈ B) →
  AtMost ((100 - pct) * (A.length * B.length) / 100)
    (fun p : Id × Id => p.1 ∈ A ∧ p.2 ∈ B ∧ ¬ (∀ r, t - lookback ≤ r → r ≤ t → E.allowed r p.1 p.2))

/-- Use today's entire bond class, including the two sides of a just-completed
merge. Only pairs continuously allowed throughout [t-T,t] count. -/
def DenseCuts (T pct : Nat) : Prop := E.CutsOver T pct T

/-- Nothing is taken from a network of 2 to `n₀ - 1` nodes. -/
def SmallNetworksGrow (T n₀ : Nat) : Prop := ∀ t u v,
  E.Bonded T t u v → u ≠ v → (∃ n < n₀, AtMost n (E.network T t v)) → E.allowed (t + 1) u v

/-! ## Requirements -/

/-- Until the tick `H` (the end of time, a constant of the world), bonded nodes are
always in one component. -/
def KeepsBonds (T H : Nat) : Prop := ∀ t u v, t < H → E.Bonded T t u v → Path (E.linked t) u v

/-- One can come from `a` to `b` by at most `l` steps. -/
inductive Within (Step : α → α → Prop) : Nat → α → α → Prop
  | here (l a) : Within Step l a a
  | next : Within Step l a b → Step b c → Within Step (l + 1) a c

/-- Nodes that were bonded for `S n` ticks have a path of at most `L n` links. -/
def ShortPaths (T H : Nat) (S L : Nat → Nat) : Prop := ∀ n t u v, t + S n < H →
  E.AtMostNodes T n (t + S n) →
  (∀ s, t ≤ s → s ≤ t + S n → E.Bonded T s u v) →
  Within (E.linked (t + S n)) (L n) u v

/-- `u` was online without a break during the last `A` ticks before `t`. -/
def Settled (A t : Nat) (u : Id) : Prop := ∀ s, s ≤ t → t ≤ s + A → E.online s u

/-- Two nodes that were given each other's identifier during the last `A` ticks, and that
were both not settled at that moment. -/
def FreshContact (A t : Nat) (v w : Id) : Prop := ∃ s, s ≤ t ∧ t < s + A ∧
  (E.contact s v w ∨ E.contact s w v) ∧ ¬ E.Settled A s v ∧ ¬ E.Settled A s w

/-- `w` is reached from `v` by fresh contacts only. -/
inductive FreshGroup (A t : Nat) (v : Id) : Id → Prop
  | here : FreshGroup A t v v
  | next : FreshGroup A t v u → E.FreshContact A t u w → FreshGroup A t v w

/-- A group of nodes joined only by fresh contacts has fewer than `n₀` nodes. A newcomer is
then at most `n₀` hops from a settled node. Without this, a chain of new nodes makes
connectivity impossible. It holds from the first tick, so the world starts small. -/
def FreshGroupsSmall (A n₀ : Nat) : Prop := ∀ t v,
  ∃ n < n₀, AtMost n (E.FreshGroup A t v)

/-- A directed contact between settled nodes of different bond classes. -/
def MergeStart (T s : Nat) (u v : Id) : Prop :=
  E.contact s u v ∧ E.Settled T s u ∧ E.Settled T s v ∧ ¬ E.Bonded T s u v

/-- The two original classes, extended at t via any continuously surviving member.
This covers both sides even before the new bond matures. -/
def InMerge (T s : Nat) (u v : Id) (t : Nat) (x : Id) : Prop :=
  ∃ z, (E.Bonded T s u z ∨ E.Bonded T s v z) ∧
    (∀ r, s ≤ r → r ≤ t → E.online r z) ∧ E.Bonded T t z x

/-- Least historical upper bound, not an arbitrary overestimate of n. -/
def SizeAt (T s n : Nat) : Prop :=
  E.AtMostNodes T n s ∧ ∀ m, E.AtMostNodes T m s → n ≤ m

/-- Half-open cooldown from the contact. Simultaneous distinct starts count;
reciprocal reports of the same pair at one tick count only once. -/
def RareMerges (T : Nat) (quiet : Nat → Nat) : Prop :=
  ∀ s u v n t x y, E.MergeStart T s u v → E.SizeAt T s n →
    s ≤ t → t < s + quiet n → E.MergeStart T t x y →
    (E.InMerge T s u v t x ∨ E.InMerge T s u v t y) →
    s = t ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))

/-- An old class contributes if a settled member
survives the window and belongs to the final class. No test on contact type. -/
def Contributor (E : Execution P Δ) (T s t : Nat) (v x : Id) : Prop :=
  E.Settled T s x ∧ (∀ r, s ≤ r → r ≤ t → E.online r x) ∧ E.Bonded T t v x

/-- In a short window no final class has three distinct old contributors.
This counts origins rather than direct contacts. -/
def TwoOrigins (E : Execution P Δ) (T : Nat) (W : Nat → Nat) : Prop :=
  ∀ s t n v, s ≤ t → t < s + W n → E.SizeAt T t n → ∀ x y z,
    E.Contributor T s t v x → E.Contributor T s t v y → E.Contributor T s t v z →
    E.Bonded T s x y ∨ E.Bonded T s x z ∨ E.Bonded T s y z

/-- An external introduction guarantees availability through the join deadline,
even if the protocol never attempts a link. -/
def StableContacts (T : Nat) : Prop := ∀ s u v, E.contact s u v →
  ∀ t, s ≤ t → t ≤ s + T → E.allowed t u v

theorem StableContacts.bond {T s : Nat} {u v : Id} (h : E.StableContacts T)
    (c : E.contact s u v) : E.Bonded T (s + T) u v :=
  .contact c (h s u v c)

/-- Everything that we assume about the environment. -/
def Admissible (k T n₀ a f pct : Nat) (quiet : Nat → Nat) : Prop :=
  E.FewChanges k T ∧ E.CapablePairsAllowed f ∧ E.EnoughCapable T n₀ a ∧
    E.DenseCuts T pct ∧ E.SmallNetworksGrow T n₀ ∧
    E.FreshGroupsSmall T n₀ ∧ E.StableContacts T ∧ E.TwoOrigins T quiet

/-- Packets that a node sends and receives at one tick. -/
def packets (t : Nat) (v : Id) : Nat :=
  (E.actions t v).countP (fun | .send _ _ => true | _ => false) +
  (E.events t v).countP (fun | .received _ _ => true | _ => false)

/-- The number of packets in the `T` ticks that end at `t`. -/
def packetsInWindow (T t : Nat) (v : Id) : Nat :=
  ((List.range T).map fun i => E.packets (t + 1 - T + i) v).sum

end Execution

def Polylog (f : Nat → Nat) : Prop :=
  ∃ a p : Nat, ∀ n : Nat, f n ≤ a * (1 + Nat.log2 n) ^ p

end Mesh
