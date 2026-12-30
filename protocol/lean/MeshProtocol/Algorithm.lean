import MeshProtocol.Model
import Mathlib

/-!
# The algorithm, version 1

A `Protocol` of `Model.lean`: the definitions of the first version of the connectivity
algorithm. **Nothing about its behaviour is proved here.** Only what the structure
`Protocol` demands (the memory and the messages can be read back from their bits, a packet is
small) and two simple facts: the memory holds few identifiers, and `step` never uses an
identifier that the node does not know.

The algorithm, in one paragraph. A node has `ℓ` slots, each holds one neighbour. A slot that
is empty launches a *walker*: a message `walk x s` that carries the identifier `x` of the
node and the number `s` of steps left. At each step the holder keeps the walker with chance
1/2 or sends it to a random neighbour. After `R` steps the holder links to `x`, and `x` puts
the holder into the slot. Every slot is dropped at random with chance `1 / 2 ^ τexp` per tick,
so the graph is refreshed. Neighbours ping each other, and a neighbour that is silent for
`timeout` ticks is dropped. A new node asks its contact for a list of neighbours.

The sections: parameters, the random bits, fixed-width codes, the types, tables, the
handlers of the events, `step`, the protocol, the proofs.
-/

namespace Mesh
namespace Algorithm

set_option linter.unusedSectionVars false

/-! ## Parameters -/

/-- All numbers of the algorithm. Nothing else is written as a number in the definitions. -/
structure Params where
  /-- Slots per node. -/
  ℓ : Nat
  /-- Steps of a walker. -/
  R : Nat
  /-- A slot is dropped at a tick with chance `1 / 2 ^ τexp`. -/
  τexp : Nat
  /-- The most walkers that a node moves on at one tick. The others are dropped. -/
  cap : Nat
  /-- The most links that a node holds for others (and for the ends of its walkers). -/
  linkCap : Nat
  /-- Quiet ticks between two pings. -/
  pingEvery : Nat
  /-- Ticks without a message after which a neighbour, a walker or a contact is forgotten. -/
  timeout : Nat
  /-- How many times a random choice of a neighbour is tried (see `pick`). -/
  tries : Nat

namespace Params

/-- Bits of the number of a neighbour. A node has at most `ℓ + linkCap` neighbours. -/
def indexBits (p : Params) : Nat := Nat.clog 2 (p.ℓ + p.linkCap)

/-- Bits that one choice of a neighbour may use. -/
def pickBits (p : Params) : Nat := p.tries * p.indexBits

/-- Bits that one walker may use: `R` of them for the coins and then a choice. -/
def walkBits (p : Params) : Nat := p.R + p.pickBits

/-! ### The random bits of a tick

The bits `0, 1, 2, …` of a tick are used in three regions, one after the other:
- bits `[0, launchBase)`: the refresh. Slot `i` uses `τexp` bits from `i * τexp`.
- bits `[launchBase, forwardBase)`: the launch. Slot `i` uses `pickBits` bits from
  `launchBase + i * pickBits`.
- bits `[forwardBase, bitsPerTick)`: the walkers. The walker number `j` uses `walkBits` bits
  from `forwardBase + j * walkBits`.
An event of probability `1 / 2 ^ b` takes `b` bits. -/

def launchBase (p : Params) : Nat := p.ℓ * p.τexp
def forwardBase (p : Params) : Nat := p.launchBase + p.ℓ * p.pickBits
/-- The number of bits that a node uses at one tick. -/
def bitsPerTick (p : Params) : Nat := p.forwardBase + p.cap * p.walkBits

end Params

/-! ## Reading the random bits -/

/-- The same stream, from the bit number `k`. -/
def shift (bits : Nat → Bool) (k : Nat) : Nat → Bool := fun i => bits (k + i)

/-- The number written by the first `w` bits, the lowest bit first. -/
def readNat (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | w + 1 => (if bits 0 then 1 else 0) + 2 * readNat (shift bits 1) w

/-- All of the first `n` bits are `true`: chance `1 / 2 ^ n`. -/
def allTrue (bits : Nat → Bool) (n : Nat) : Bool := (List.range n).all bits

/-- How many of the first `s` bits in a row are `true`. These are the steps in which a walker
is kept. -/
def keptSteps (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | s + 1 => if bits 0 then keptSteps (shift bits 1) s + 1 else 0

variable {Id : Type} [DecidableEq Id]

/-- A uniformly random element of `ns`, by rejection: read `⌈log₂ |ns|⌉` bits as a number, and
take the element with this number, if there is one. Otherwise try again with the next `width`
bits, at most `tries` times. The answer is `none` only if all tries fail, which has chance
below `2 ^ (-tries)`. -/
def pick (ns : List Id) (width : Nat) : Nat → (Nat → Bool) → Option Id
  | 0, _ => none
  | t + 1, bits =>
    match ns[readNat bits (Nat.clog 2 ns.length)]? with
    | some u => some u
    | none => pick ns width t (shift bits width)

/-! ## Codes of a fixed width

A code writes every value of a type with exactly `width` bits, so that two values can be
written one after the other and still be read back. -/

structure FixedCode (α : Type) where
  width : Nat
  enc : α → List Bool
  length_enc : ∀ a, (enc a).length = width
  injective : ∀ {a b}, enc a = enc b → a = b

/-- The number `n` in `w` bits, the lowest bit first. -/
def natBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, n => decide (n % 2 = 1) :: natBits w (n / 2)

theorem length_natBits : ∀ w n, (natBits w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [natBits, length_natBits w]

theorem natBits_injective : ∀ w a b, a < 2 ^ w → b < 2 ^ w → natBits w a = natBits w b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | w + 1, a, b, ha, hb, h => by
    simp only [natBits, List.cons.injEq, decide_eq_decide] at h
    rw [pow_succ] at ha hb
    have := natBits_injective w (a / 2) (b / 2) (by omega) (by omega) h.2
    omega

namespace FixedCode

variable {α β : Type}

/-- Write `a` as `f a`. -/
def comap (c : FixedCode β) (f : α → β) (hf : Function.Injective f) : FixedCode α where
  width := c.width
  enc a := c.enc (f a)
  length_enc _ := c.length_enc _
  injective h := hf (c.injective h)

/-- A number below `n`. -/
def fin (n : Nat) : FixedCode (Fin n) where
  width := Nat.clog 2 n
  enc a := natBits (Nat.clog 2 n) a
  length_enc _ := length_natBits _ _
  injective h := Fin.ext (natBits_injective _ _ _
    (lt_of_lt_of_le (Fin.is_lt _) (Nat.le_pow_clog (by decide) n))
    (lt_of_lt_of_le (Fin.is_lt _) (Nat.le_pow_clog (by decide) n)) h)

def bool : FixedCode Bool where
  width := 1
  enc b := [b]
  length_enc _ := rfl
  injective h := by simpa using h

/-- A first bit says whether there is a value. The rest is zeros if there is none. -/
def optionEnc (c : FixedCode α) : Option α → List Bool
  | none => false :: List.replicate c.width false
  | some a => true :: c.enc a

def option (c : FixedCode α) : FixedCode (Option α) where
  width := c.width + 1
  enc := optionEnc c
  length_enc a := by cases a <;> simp [optionEnc, c.length_enc]
  injective {a b} h := by
    cases a <;> cases b <;> simp_all [optionEnc]
    exact c.injective h

def prod (c : FixedCode α) (d : FixedCode β) : FixedCode (α × β) where
  width := c.width + d.width
  enc x := c.enc x.1 ++ d.enc x.2
  length_enc x := by simp [c.length_enc, d.length_enc]
  injective h := by
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [c.length_enc, c.length_enc])
    exact Prod.ext (c.injective h1) (d.injective h2)

/-- The values `f 0, f 1, …` one after the other. -/
def piEnc (c : FixedCode α) : (k : Nat) → (Fin k → α) → List Bool
  | 0, _ => []
  | k + 1, f => c.enc (f 0) ++ piEnc c k (fun i => f i.succ)

theorem length_piEnc (c : FixedCode α) :
    ∀ k (f : Fin k → α), (piEnc c k f).length = k * c.width
  | 0, _ => by simp [piEnc]
  | k + 1, f => by simp [piEnc, c.length_enc, length_piEnc c k, Nat.succ_mul, Nat.add_comm]

theorem piEnc_injective (c : FixedCode α) :
    ∀ k (f g : Fin k → α), piEnc c k f = piEnc c k g → f = g
  | 0, _, _, _ => funext fun i => i.elim0
  | k + 1, f, g, h => by
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [c.length_enc, c.length_enc])
    have ih := piEnc_injective c k _ _ h2
    funext i
    cases i using Fin.cases with
    | zero => exact c.injective h1
    | succ j => exact congrFun ih j

/-- A table of `k` values. -/
def pi (c : FixedCode α) (k : Nat) : FixedCode (Fin k → α) where
  width := k * c.width
  enc := piEnc c k
  length_enc := length_piEnc c k
  injective {f g} h := piEnc_injective c k f g h

end FixedCode

/-- An identifier, through its number among all identifiers. -/
noncomputable def idCode (Id : Type) [Fintype Id] : FixedCode Id :=
  (FixedCode.fin (Fintype.card Id)).comap (Fintype.equivFin Id) (Fintype.equivFin Id).injective

/-! ## What is stored and what is sent -/

/-- A neighbour, and for how many ticks it has been silent. The age stops at `T`, and then
the neighbour is forgotten. -/
structure Entry (Id : Type) (T : Nat) where
  id : Id
  age : Fin (T + 1)

/-- `k` places, each empty or with a neighbour. -/
abbrev Table (Id : Type) (k T : Nat) := Fin k → Option (Entry Id T)

/-- What a node remembers. -/
structure Mem (Id : Type) (p : Params) where
  /-- Its own identifier. -/
  me : Id
  /-- Capable nodes forward walkers and accept links. Ordinary nodes do not. -/
  capable : Bool
  /-- The neighbours that this node has chosen. -/
  slots : Table Id p.ℓ p.timeout
  /-- A walker was launched for the slot, and this many ticks ago. -/
  waiting : Fin p.ℓ → Option (Fin (p.timeout + 1))
  /-- The neighbours that have linked with this node, and the ends of its walkers. -/
  links : Table Id p.linkCap p.timeout
  /-- The contact that this node waits for a list from. -/
  joining : Option (Entry Id p.timeout)
  /-- Ticks since the last ping. -/
  phase : Fin (p.pingEvery + 1)

/-- The messages. -/
inductive Msg (Id : Type) (p : Params)
  | askList
  /-- Up to `ℓ` identifiers of neighbours. -/
  | entries (ids : Fin p.ℓ → Option Id)
  /-- A walker: the node `origin` wants a neighbour, and `steps` steps are left. -/
  | walk (origin : Id) (steps : Fin (p.R + 1))
  | ping
  | pong

/-- What `step` produces: the new memory and the actions. -/
abbrev Out (Id : Type) (p : Params) := Mem Id p × List (Action Id (Msg Id p))

/-! ## Tables -/

namespace Table

variable {k T : Nat}

/-- The neighbours in the table. -/
def ids (t : Table Id k T) : List Id := (List.ofFn t).filterMap fun o => o.map Entry.id

theorem mem_ids {t : Table Id k T} {u : Id} : u ∈ ids t ↔ ∃ i e, t i = some e ∧ e.id = u := by
  simp [ids, List.mem_filterMap, List.mem_ofFn]

theorem length_ids_le (t : Table Id k T) : (ids t).length ≤ k := by
  simpa [ids] using List.length_filterMap_le _ (List.ofFn t)

/-- Change the age of every neighbour, or forget it. -/
def update (t : Table Id k T) (g : Entry Id T → Option (Fin (T + 1))) : Table Id k T :=
  fun i => (t i).bind fun e => (g e).map fun a => { e with age := a }

theorem ids_update {t : Table Id k T} {g u} (h : u ∈ ids (update t g)) : u ∈ ids t := by
  obtain ⟨i, e, hi, rfl⟩ := mem_ids.1 h
  simp only [update, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hi
  obtain ⟨e', he', a, -, rfl⟩ := hi
  exact mem_ids.2 ⟨i, e', he', rfl⟩

/-- One tick later: the age grows by one. `none` when the age is already `T`. -/
def older (a : Fin (T + 1)) : Option (Fin (T + 1)) :=
  if h : a.val < T then some ⟨a.val + 1, by omega⟩ else none

/-- The age of `u` is zero again. -/
def touch (t : Table Id k T) (u : Id) : Table Id k T :=
  t.update fun e => some (if e.id = u then 0 else e.age)

/-- One tick later. The neighbours that were silent for `T` ticks are forgotten. -/
def aged (t : Table Id k T) : Table Id k T := t.update fun e => older e.age

/-- The neighbours that `aged` forgets. -/
def expired (t : Table Id k T) : List Id :=
  ids (t.update fun e => if (older e.age).isNone then some e.age else none)

theorem ids_expired {t : Table Id k T} {u} (h : u ∈ expired t) : u ∈ ids t := ids_update h

/-- The first empty place. -/
def firstFree (t : Table Id k T) : Option (Fin k) := (List.finRange k).find? fun i => (t i).isNone

/-- Put `e` into the first empty place, if there is one. -/
def add (t : Table Id k T) (e : Entry Id T) : Option (Table Id k T) :=
  (firstFree t).map fun i => Function.update t i (some e)

theorem ids_set {t : Table Id k T} {i e u} (h : u ∈ ids (Function.update t i (some e))) :
    u = e.id ∨ u ∈ ids t := by
  obtain ⟨j, e', hj, rfl⟩ := mem_ids.1 h
  by_cases hji : j = i
  · subst hji; simp at hj; subst hj; exact Or.inl rfl
  · simp [Function.update_of_ne hji] at hj
    exact Or.inr (mem_ids.2 ⟨j, e', hj, rfl⟩)

theorem ids_add {t t' : Table Id k T} {e u} (h : add t e = some t') (hu : u ∈ ids t') :
    u = e.id ∨ u ∈ ids t := by
  simp only [add, Option.map_eq_some_iff] at h
  obtain ⟨i, -, rfl⟩ := h
  exact ids_set hu

theorem ids_clear {t : Table Id k T} {i u} (h : u ∈ ids (Function.update t i none)) :
    u ∈ ids t := by
  obtain ⟨j, e', hj, rfl⟩ := mem_ids.1 h
  by_cases hji : j = i
  · subst hji; simp at hj
  · simp [Function.update_of_ne hji] at hj
    exact mem_ids.2 ⟨j, e', hj, rfl⟩

end Table

/-! ## The memory -/

namespace Mem

variable {p : Params}

/-- The memory of a node that has just been created. -/
def start (me : Id) (capable : Bool) : Mem Id p where
  me := me
  capable := capable
  slots := fun _ => none
  waiting := fun _ => none
  links := fun _ => none
  joining := none
  phase := 0

/-- The nodes it is linked with, as far as it knows. -/
def neighbours (m : Mem Id p) : List Id := m.slots.ids ++ m.links.ids

/-- The first slot that is empty and has a walker on the way. -/
def waitingSlot (m : Mem Id p) : Option (Fin p.ℓ) :=
  (List.finRange p.ℓ).find? fun i => (m.waiting i).isSome && (m.slots i).isNone

/-- All the identifiers of other nodes in the memory. -/
def held (m : Mem Id p) : List Id := m.slots.ids ++ m.links.ids ++ m.joining.toList.map Entry.id

/-- A link opened by `u` is accepted if this node waits for a walker, or if it is capable and
has room. -/
def accepts (m : Mem Id p) (_ : Id) : Prop :=
  (∃ i, (m.waiting i).isSome) ∨ (m.capable = true ∧ ∃ i, m.links i = none)

end Mem

/-! ## Messages -/

/-- The identifiers in a list of entries. -/
def entryIds {p : Params} (ids : Fin p.ℓ → Option Id) : List Id := (List.ofFn ids).filterMap id

def Msg.mentions {p : Params} : Msg Id p → List Id
  | .entries ids => entryIds ids
  | .walk x _ => [x]
  | _ => []

/-! ## Handlers -/

/-- Run `f` for every `x` in turn, each on the memory that the previous one left. -/
def runAll {α : Type} {p : Params} (f : α → Mem Id p → Out Id p) : List α → Mem Id p → Out Id p
  | [], m => (m, [])
  | x :: xs, m =>
    let r := f x m
    let r' := runAll f xs r.1
    (r'.1, r.2 ++ r'.2)

/-- First `r`, and then `f` on the memory that `r` left. -/
def Out.then {p : Params} (r : Out Id p) (f : Mem Id p → Out Id p) : Out Id p :=
  let r' := f r.1
  (r'.1, r.2 ++ r'.2)

section Handlers

variable {p : Params}

/-- A node with no neighbours that is given a contact links to it and waits for a list. -/
def onContact (m : Mem Id p) (u : Id) : Out Id p :=
  if m.neighbours.isEmpty ∧ m.joining.isNone then
    ({ m with joining := some ⟨u, 0⟩ }, [.link u])
  else (m, [])

/-- Take `id` into a slot, and ask for a link with it if `dial`. -/
def adopt (dial : Bool) (id : Id) (m : Mem Id p) : Out Id p :=
  if id = m.me ∨ id ∈ m.neighbours then (m, [])
  else match m.slots.add ⟨id, 0⟩ with
    | some t => ({ m with slots := t }, if dial then [.link id] else [])
    | none => (m, [])

/-- A link with `u` has opened. A link that nobody expects is closed. -/
def onLinked (m : Mem Id p) (u : Id) : Out Id p :=
  if m.joining.map Entry.id = some u then (m, [.send u .askList])
  else if u ∈ m.neighbours then (m, [])
  else match m.waitingSlot with
    | some i => ({ m with slots := Function.update m.slots i (some ⟨u, 0⟩),
                          waiting := Function.update m.waiting i none }, [])
    | none =>
      if m.capable then
        match m.links.add ⟨u, 0⟩ with
        | some t => ({ m with links := t }, [])
        | none => (m, [.unlink u])
      else (m, [.unlink u])

/-- The neighbour `u` is alive: its age is zero. -/
def Mem.touch (m : Mem Id p) (u : Id) : Mem Id p :=
  { m with slots := m.slots.touch u, links := m.links.touch u }

/-- What a message asks for. Only neighbours are answered, since the node does not know the
identifier of anyone else. Walkers are handled later. -/
def onMessage (m : Mem Id p) (u : Id) (msg : Msg Id p) : Out Id p :=
  match msg with
  | .askList =>
    if m.capable ∧ u ∈ m.neighbours then
      (m, [.send u (.entries fun i => (m.slots i).map Entry.id)])
    else (m, [])
  | .entries ids =>
    if m.joining.map Entry.id = some u then
      (Out.then (Out.then ({ m with joining := none }, []) fun m => adopt false u m)
        (runAll (adopt true) (entryIds ids)))
    else (m, [])
  | .ping => if u ∈ m.neighbours then (m, [.send u .pong]) else (m, [])
  | .pong => (m, [])
  | .walk _ _ => (m, [])

/-- Any message shows that the sender is alive. -/
def onReceived (m : Mem Id p) (u : Id) (msg : Msg Id p) : Out Id p :=
  onMessage (m.touch u) u msg

def onEvent (m : Mem Id p) : Event Id (Msg Id p) → Out Id p
  | .woke => (m, [])
  | .contact u => onContact m u
  | .linked u => onLinked m u
  | .received u msg => onReceived m u msg

/-- The walkers that arrived, in the order of arrival, with their origin and steps left. -/
def walkers (evs : List (Event Id (Msg Id p))) : List (Id × Fin (p.R + 1)) :=
  evs.filterMap fun
    | .received _ (.walk x s) => some (x, s)
    | _ => none

/-- A walker at this node. An ordinary node drops it. A capable node keeps it for some steps
(each step with chance 1/2), and then, if steps are left, sends it to a random neighbour.
When no steps are left, it links to the origin and keeps the origin as a neighbour. -/
def forwardWalk (bits : Nat → Bool) (m : Mem Id p) (x : Id) (s : Fin (p.R + 1)) : Out Id p :=
  if m.capable = false then (m, [])
  else
    let k := keptSteps bits s.val
    if h : k < s.val then
      match pick m.neighbours p.indexBits p.tries (shift bits p.R) with
      | some w => (m, [.send w (.walk x ⟨s.val - k - 1, by omega⟩)])
      | none => (m, [])
    else if x = m.me ∨ x ∈ m.neighbours then (m, [])
    else match m.links.add ⟨x, 0⟩ with
      | some t => ({ m with links := t }, [.link x])
      | none => (m, [])

/-- The walker number `j` uses its own bits. -/
def forwardAt (bits : Nat → Bool) (m : Mem Id p) (jw : Nat × Id × Fin (p.R + 1)) : Out Id p :=
  forwardWalk (shift bits (p.forwardBase + jw.1 * p.walkBits)) m jw.2.1 jw.2.2

/-- A slot is dropped, with chance `1 / 2 ^ τexp`. -/
def refreshSlot (bits : Nat → Bool) (i : Fin p.ℓ) (m : Mem Id p) : Out Id p :=
  match m.slots i with
  | some e =>
    if allTrue (shift bits (i.val * p.τexp)) p.τexp then
      ({ m with slots := Function.update m.slots i none }, [.unlink e.id])
    else (m, [])
  | none => (m, [])

/-- A slot with no neighbour and no walker launches a walker to a random neighbour. -/
def launchSlot (bits : Nat → Bool) (i : Fin p.ℓ) (m : Mem Id p) : Out Id p :=
  if (m.slots i).isNone ∧ (m.waiting i).isNone then
    match pick m.neighbours p.indexBits p.tries (shift bits (p.launchBase + i.val * p.pickBits)) with
    | some w =>
      ({ m with waiting := Function.update m.waiting i (some 0) },
        [.send w (.walk m.me (Fin.last p.R))])
    | none => (m, [])
  else (m, [])

/-- One more tick: everybody is older, the silent ones are forgotten and unlinked, and
every `pingEvery + 1` ticks all neighbours are pinged. -/
def housekeeping (m : Mem Id p) : Out Id p :=
  let silentContact := (m.joining.filter fun e => (Table.older e.age).isNone).toList.map Entry.id
  let m' : Mem Id p :=
    { m with
      slots := m.slots.aged
      links := m.links.aged
      waiting := fun i => (m.waiting i).bind Table.older
      joining := m.joining.bind fun e => (Table.older e.age).map fun a => { e with age := a }
      phase := if h : m.phase.val < p.pingEvery then ⟨m.phase.val + 1, by omega⟩ else 0 }
  let forgotten := m.slots.expired ++ m.links.expired ++ silentContact
  let pings := if m.phase.val < p.pingEvery then [] else m'.neighbours.map fun u => Action.send u Msg.ping
  (m', forgotten.map .unlink ++ pings)

end Handlers

/-! ## One tick -/

/-- What a node does at a tick: handle the events, move the walkers, refresh the slots, launch
walkers, and age everything. -/
def step (p : Params) (m : Mem Id p) (evs : List (Event Id (Msg Id p))) (bits : Nat → Bool) :
    Out Id p :=
  (runAll (fun e m => onEvent m e) evs m)
    |>.then (runAll (fun jw m => forwardAt bits m jw) ((List.range p.cap).zip (walkers evs)))
    |>.then (runAll (refreshSlot bits) (List.finRange p.ℓ))
    |>.then (runAll (launchSlot bits) (List.finRange p.ℓ))
    |>.then housekeeping

/-! ## The codes of the memory and of the messages -/

section Codes

variable [Fintype Id] {p : Params}

/-- The fields of a memory, as a tuple. -/
def Mem.toTuple (m : Mem Id p) :=
  (m.me, m.capable, m.slots, m.waiting, m.links, m.joining, m.phase)

theorem Mem.toTuple_injective : Function.Injective (Mem.toTuple (Id := Id) (p := p)) := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩ ⟨b1, b2, b3, b4, b5, b6, b7⟩ h
  simp only [Mem.toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

noncomputable def entryCode (T : Nat) : FixedCode (Entry Id T) :=
  ((idCode Id).prod (FixedCode.fin (T + 1))).comap (fun e => (e.id, e.age))
    (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp at h; simp [h])

noncomputable def tableCode (k T : Nat) : FixedCode (Table Id k T) :=
  ((entryCode (Id := Id) T).option).pi k

noncomputable def Mem.code (p : Params) : FixedCode (Mem Id p) :=
  (((idCode Id).prod (FixedCode.bool.prod ((tableCode p.ℓ p.timeout).prod
    ((((FixedCode.fin (p.timeout + 1)).option).pi p.ℓ).prod ((tableCode p.linkCap p.timeout).prod
    (((entryCode p.timeout).option).prod (FixedCode.fin (p.pingEvery + 1)))))))).comap
      (Mem.toTuple (p := p)) Mem.toTuple_injective)

/-- A message as a tuple: a tag, and the fields that this kind of message uses. The other
fields are empty. -/
def Msg.toTuple : Msg Id p → Fin 5 × (Fin p.ℓ → Option Id) × Option Id × Fin (p.R + 1)
  | .askList => (0, fun _ => none, none, 0)
  | .entries ids => (1, ids, none, 0)
  | .walk x s => (2, fun _ => none, some x, s)
  | .ping => (3, fun _ => none, none, 0)
  | .pong => (4, fun _ => none, none, 0)

theorem Msg.toTuple_injective : Function.Injective (Msg.toTuple (Id := Id) (p := p)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Msg.toTuple, funext_iff]

/-- Every message is written with the same number of bits. -/
noncomputable def Msg.code (p : Params) : FixedCode (Msg Id p) :=
  ((FixedCode.fin 5).prod ((((idCode Id).option).pi p.ℓ).prod
    (((idCode Id).option).prod (FixedCode.fin (p.R + 1))))).comap
      (Msg.toTuple (p := p)) Msg.toTuple_injective

end Codes

/-! ## The protocol -/

/-- The first version of the algorithm. -/
noncomputable def protocol [Fintype Id] (p : Params) : Protocol Id (Msg Id p) (Mem Id p) where
  start := Mem.start
  step := step p
  accepts := Mem.accepts
  mentions := Msg.mentions
  held := Mem.held
  memBits := (Mem.code (Id := Id) p).enc
  msgBits := (Msg.code (Id := Id) p).enc
  mem_readable := (Mem.code (Id := Id) p).injective
  msg_readable := (Msg.code (Id := Id) p).injective
  packetBits := (Msg.code (Id := Id) p).width
  packet_small m := le_of_eq ((Msg.code (Id := Id) p).length_enc m)

/-! ## The proofs -/

/-- The memory holds few identifiers. -/
theorem held_length_le [Fintype Id] (p : Params) (m : Mem Id p) :
    ((protocol p).held m).length ≤ p.ℓ + p.linkCap + 1 := by
  have h1 := Table.length_ids_le m.slots
  have h2 := Table.length_ids_le m.links
  have h3 : m.joining.toList.length ≤ 1 := by cases m.joining <;> simp
  simp only [protocol, Mem.held, List.length_append, List.length_map]
  omega

/-! ### No guessing

`step` uses only identifiers that the node knows: its own, those that its memory holds, and
those in the events of this tick. The proof follows the order of `step`: after each handler,
all identifiers in the memory and in the actions are still among the known ones. -/

/-- The identifiers that an action uses. -/
def actionIds {p : Params} : Action Id (Msg Id p) → List Id
  | .link u => [u]
  | .unlink u => [u]
  | .send u msg => u :: msg.mentions

/-- The identifiers that an event teaches. -/
def eventIds {p : Params} : Event Id (Msg Id p) → List Id
  | .woke => []
  | .contact u => [u]
  | .linked u => [u]
  | .received _ msg => msg.mentions

section Safety

variable {p : Params} (S : Id → Prop) (me : Id)

/-- A memory of the node `me` that holds only identifiers that satisfy `S`. -/
structure Good (m : Mem Id p) : Prop where
  me_eq : m.me = me
  slots : ∀ u ∈ m.slots.ids, S u
  links : ∀ u ∈ m.links.ids, S u
  joining : ∀ e, m.joining = some e → S e.id

/-- A result in which the memory is `Good` and the actions use only identifiers with `S`. -/
structure Safe (r : Out Id p) : Prop where
  good : Good S me r.1
  acts : ∀ a ∈ r.2, ∀ u ∈ actionIds a, S u

variable {S me}

theorem Good.neighbours {m : Mem Id p} (h : Good S me m) : ∀ u ∈ m.neighbours, S u := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  exacts [h.slots u hu, h.links u hu]

theorem Safe.pure {m : Mem Id p} (h : Good S me m) : Safe S me ((m, []) : Out Id p) :=
  ⟨h, by simp⟩

theorem Safe.then {r : Out Id p} {f : Mem Id p → Out Id p} (hr : Safe S me r)
    (hf : ∀ m, Good S me m → Safe S me (f m)) : Safe S me (r.then f) := by
  have hf' := hf r.1 hr.good
  refine ⟨hf'.good, ?_⟩
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  exacts [hr.acts a ha, hf'.acts a ha]

theorem Safe.runAll {α : Type} {f : α → Mem Id p → Out Id p} {xs : List α}
    (h : ∀ x ∈ xs, ∀ m, Good S me m → Safe S me (f x m)) :
    ∀ m, Good S me m → Safe S me (runAll f xs m) := by
  induction xs with
  | nil => intro m hm; exact Safe.pure hm
  | cons x xs ih =>
    intro m hm
    have h1 := h x (by simp) m hm
    have h2 := ih (fun y hy => h y (by simp [hy])) _ h1.good
    refine ⟨h2.good, ?_⟩
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    exacts [h1.acts a ha, h2.acts a ha]

theorem pick_mem {ns : List Id} {width : Nat} :
    ∀ {t bits u}, pick ns width t bits = some u → u ∈ ns
  | 0, _, _, h => by simp [pick] at h
  | t + 1, bits, u, h => by
    unfold pick at h
    split at h
    · rename_i v hv
      cases h
      exact List.mem_of_getElem? hv
    · exact pick_mem h

theorem Safe.one {m : Mem Id p} {a : Action Id (Msg Id p)} (hm : Good S me m)
    (ha : ∀ u ∈ actionIds a, S u) : Safe S me ((m, [a]) : Out Id p) := by
  refine ⟨hm, ?_⟩
  intro b hb
  simp at hb
  subst hb
  exact ha

theorem mem_entryIds {g : Fin p.ℓ → Option Id} {v : Id} : v ∈ entryIds g ↔ ∃ i, g i = some v := by
  simp [entryIds, List.mem_filterMap, List.mem_ofFn]

theorem Good.touch {m : Mem Id p} (h : Good S me m) (u : Id) : Good S me (m.touch u) :=
  ⟨h.me_eq, fun v hv => h.slots v (Table.ids_update hv), fun v hv => h.links v (Table.ids_update hv),
    h.joining⟩

theorem onContact_safe {m : Mem Id p} {u} (hu : S u) (hm : Good S me m) :
    Safe S me (onContact m u) := by
  unfold onContact
  split_ifs
  · refine Safe.one ⟨hm.me_eq, hm.slots, hm.links, ?_⟩ (by simpa [actionIds] using hu)
    intro e he
    simp at he
    subst he
    exact hu
  · exact Safe.pure hm

theorem adopt_safe {m : Mem Id p} {dial id} (hid : S id) (hm : Good S me m) :
    Safe S me (adopt dial id m) := by
  unfold adopt
  by_cases h : id = m.me ∨ id ∈ m.neighbours
  · simp only [h, ↓reduceIte]; exact Safe.pure hm
  · simp only [h, ↓reduceIte]
    rcases hadd : m.slots.add ⟨id, 0⟩ with _ | t
    · exact Safe.pure hm
    · have hg : Good S me { m with slots := t } := by
        refine ⟨hm.me_eq, ?_, hm.links, hm.joining⟩
        intro v hv
        rcases Table.ids_add hadd hv with rfl | h
        exacts [hid, hm.slots v h]
      cases dial
      · exact Safe.pure hg
      · exact Safe.one hg (by simpa [actionIds] using hid)

theorem onLinked_safe {m : Mem Id p} {u} (hu : S u) (hm : Good S me m) :
    Safe S me (onLinked m u) := by
  have hact : ∀ a : Action Id (Msg Id p), (∀ v ∈ actionIds a, v = u) → ∀ v ∈ actionIds a, S v :=
    fun a h v hv => h v hv ▸ hu
  unfold onLinked
  by_cases h1 : m.joining.map Entry.id = some u
  · simp only [h1, ↓reduceIte]
    exact Safe.one hm (hact _ (by simp [actionIds, Msg.mentions]))
  simp only [h1, ↓reduceIte]
  by_cases h2 : u ∈ m.neighbours
  · simp only [h2, ↓reduceIte]; exact Safe.pure hm
  simp only [h2, ↓reduceIte]
  rcases hw : m.waitingSlot with _ | i
  · by_cases h3 : m.capable = true
    · simp only [h3, ↓reduceIte]
      rcases hadd : m.links.add ⟨u, 0⟩ with _ | t
      · exact Safe.one hm (hact _ (by simp [actionIds]))
      · refine Safe.pure ⟨hm.me_eq, hm.slots, ?_, hm.joining⟩
        intro v hv
        rcases Table.ids_add hadd hv with rfl | h
        exacts [hu, hm.links v h]
    · simp only [h3]
      exact Safe.one hm (hact _ (by simp [actionIds]))
  · refine Safe.pure ⟨hm.me_eq, ?_, hm.links, hm.joining⟩
    intro v hv
    rcases Table.ids_set hv with rfl | h
    exacts [hu, hm.slots v h]

theorem onMessage_safe {m : Mem Id p} {u msg} (hmsg : ∀ v ∈ msg.mentions, S v)
    (hm : Good S me m) : Safe S me (onMessage m u msg) := by
  unfold onMessage
  cases msg with
  | askList =>
    dsimp only
    by_cases h : m.capable = true ∧ u ∈ m.neighbours
    · simp only [h]
      refine Safe.one hm ?_
      intro v hv
      simp only [actionIds, Msg.mentions, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hm.neighbours _ h.2
      · obtain ⟨i, hi⟩ := mem_entryIds.1 hv
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hi
        exact hm.slots _ (Table.mem_ids.2 ⟨i, e, he, rfl⟩)
    · simp only [h, ↓reduceIte]; exact Safe.pure hm
  | entries ids =>
    dsimp only
    by_cases h : m.joining.map Entry.id = some u
    · simp only [h, ↓reduceIte]
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
      have hu : S e.id := hm.joining e he
      have hg : Good S me { m with joining := none } := ⟨hm.me_eq, hm.slots, hm.links, by simp⟩
      refine Safe.then (Safe.then (Safe.pure hg) fun m' hm' => adopt_safe hu hm') ?_
      exact Safe.runAll (fun x hx m' hm' => adopt_safe (hmsg x hx) hm')
    · simp only [h, ↓reduceIte]; exact Safe.pure hm
  | ping =>
    dsimp only
    by_cases h : u ∈ m.neighbours
    · simp only [h, ↓reduceIte]
      exact Safe.one hm (by simp [actionIds, Msg.mentions]; exact hm.neighbours _ h)
    · simp only [h, ↓reduceIte]; exact Safe.pure hm
  | pong => exact Safe.pure hm
  | walk _ _ => exact Safe.pure hm

theorem onEvent_safe {m : Mem Id p} {e} (he : ∀ v ∈ eventIds e, S v) (hm : Good S me m) :
    Safe S me (onEvent m e) := by
  cases e with
  | woke => exact Safe.pure hm
  | contact u => exact onContact_safe (he u (by simp [eventIds])) hm
  | linked u => exact onLinked_safe (he u (by simp [eventIds])) hm
  | received u msg => exact onMessage_safe he (hm.touch u)

theorem forwardWalk_safe {m : Mem Id p} {bits x s} (hx : S x) (hm : Good S me m) :
    Safe S me (forwardWalk bits m x s) := by
  unfold forwardWalk
  by_cases h1 : m.capable = false
  · simp only [h1, ↓reduceIte]; exact Safe.pure hm
  simp only [h1]
  by_cases h2 : keptSteps bits s.val < s.val
  · simp only [h2, ↓reduceDIte]
    rcases hp : pick m.neighbours p.indexBits p.tries (shift bits p.R) with _ | w
    · exact Safe.pure hm
    · refine Safe.one hm ?_
      intro v hv
      simp only [actionIds, Msg.mentions, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hm.neighbours _ (pick_mem hp)
      · exact hx
  · simp only [h2, ↓reduceDIte]
    by_cases h3 : x = m.me ∨ x ∈ m.neighbours
    · simp only [h3, ↓reduceIte]; exact Safe.pure hm
    · simp only [h3, ↓reduceIte]
      rcases hadd : m.links.add ⟨x, 0⟩ with _ | t
      · exact Safe.pure hm
      · refine Safe.one ⟨hm.me_eq, hm.slots, ?_, hm.joining⟩ (by simpa [actionIds] using hx)
        intro v hv
        rcases Table.ids_add hadd hv with rfl | h
        exacts [hx, hm.links v h]

theorem refreshSlot_safe {m : Mem Id p} {bits i} (hm : Good S me m) :
    Safe S me (refreshSlot bits i m) := by
  unfold refreshSlot
  rcases hs : m.slots i with _ | e
  · exact Safe.pure hm
  · dsimp only
    by_cases h : allTrue (shift bits (i.val * p.τexp)) p.τexp = true
    · simp only [h, ↓reduceIte]
      refine Safe.one ⟨hm.me_eq, ?_, hm.links, hm.joining⟩ ?_
      · exact fun v hv => hm.slots v (Table.ids_clear hv)
      · simpa [actionIds] using hm.slots _ (Table.mem_ids.2 ⟨i, e, hs, rfl⟩)
    · simp only [h]; exact Safe.pure hm

theorem launchSlot_safe {m : Mem Id p} {bits i} (hme : S me) (hm : Good S me m) :
    Safe S me (launchSlot bits i m) := by
  unfold launchSlot
  by_cases h : (m.slots i).isNone ∧ (m.waiting i).isNone
  · simp only [h, and_self, ↓reduceIte]
    rcases hp : pick m.neighbours p.indexBits p.tries
        (shift bits (p.launchBase + i.val * p.pickBits)) with _ | w
    · exact Safe.pure hm
    · refine Safe.one ⟨hm.me_eq, hm.slots, hm.links, hm.joining⟩ ?_
      intro v hv
      simp only [actionIds, Msg.mentions, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hm.neighbours _ (pick_mem hp)
      · rw [hm.me_eq]; exact hme
  · simp only [h, ↓reduceIte]; exact Safe.pure hm

theorem housekeeping_safe {m : Mem Id p} (hm : Good S me m) : Safe S me (housekeeping m) := by
  have hj : ∀ e, m.joining = some e → S e.id := hm.joining
  have hg : Good S me
      { m with
        slots := m.slots.aged
        links := m.links.aged
        waiting := fun i => (m.waiting i).bind Table.older
        joining := m.joining.bind fun e => (Table.older e.age).map fun a => { e with age := a }
        phase := if h : m.phase.val < p.pingEvery then ⟨m.phase.val + 1, by omega⟩ else 0 } := by
    refine ⟨hm.me_eq, fun v hv => hm.slots v (Table.ids_update hv),
      fun v hv => hm.links v (Table.ids_update hv), ?_⟩
    intro e he
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨e', he', a, -, rfl⟩ := he
    exact hj e' he'
  unfold housekeeping
  refine ⟨hg, ?_⟩
  intro a ha v hv
  simp only [List.mem_append, List.mem_map] at ha
  rcases ha with ⟨u, hu, rfl⟩ | ha
  · simp only [actionIds, List.mem_singleton] at hv
    subst hv
    rcases hu with (hu | hu) | ⟨e, he, rfl⟩
    · exact hm.slots _ (Table.ids_expired hu)
    · exact hm.links _ (Table.ids_expired hu)
    · cases hj' : m.joining with
      | none => simp [hj'] at he
      | some e' =>
        simp only [hj', Option.filter] at he
        split at he
        · simp at he; subst he; exact hj _ hj'
        · simp at he
  · split_ifs at ha with hph
    · simp at ha
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      simp only [actionIds, Msg.mentions, List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact hg.neighbours _ hu

theorem walkers_safe {evs : List (Event Id (Msg Id p))}
    (hev : ∀ e ∈ evs, ∀ v ∈ eventIds e, S v) : ∀ w ∈ walkers evs, S w.1 := by
  intro w hw
  simp only [walkers, List.mem_filterMap] at hw
  obtain ⟨e, he, h⟩ := hw
  rcases e with _ | _ | _ | ⟨u, msg⟩
  · simp at h
  · simp at h
  · simp at h
  · cases msg <;> simp at h
    subst h
    exact hev _ he _ (by simp [eventIds, Msg.mentions])

theorem step_safe {m : Mem Id p} {evs bits} (hme : S me)
    (hev : ∀ e ∈ evs, ∀ v ∈ eventIds e, S v) (hm : Good S me m) :
    Safe S me (step p m evs bits) := by
  unfold step
  refine Safe.then (Safe.then (Safe.then (Safe.then ?_ ?_) ?_) ?_) fun m' hm' => housekeeping_safe hm'
  · exact Safe.runAll (fun e he _ hm' => onEvent_safe (hev e he) hm') m hm
  · refine fun m' hm' => Safe.runAll (fun jw hjw _ hm'' => forwardWalk_safe ?_ hm'') m' hm'
    exact walkers_safe hev jw.2 (List.of_mem_zip hjw).2
  · exact fun m' hm' => Safe.runAll (fun i _ _ hm'' => refreshSlot_safe hm'') m' hm'
  · exact fun m' hm' => Safe.runAll (fun i _ _ hm'' => launchSlot_safe hme hm'') m' hm'

end Safety

/-- **`step` never guesses.** Every identifier in an action (the target of a `link`, `unlink`
or `send`, and the identifiers inside a sent message) is the node's own, or held by its memory
at the beginning of the tick, or told by an event of this tick. -/
theorem step_no_guessing [Fintype Id] (p : Params) (m : Mem Id p)
    (evs : List (Event Id (Msg Id p))) (bits : Nat → Bool) :
    ∀ a ∈ (step p m evs bits).2, ∀ u ∈ actionIds a,
      u = m.me ∨ u ∈ (protocol p).held m ∨ ∃ e ∈ evs, u ∈ eventIds e := by
  have h := step_safe (p := p) (m := m) (evs := evs) (bits := bits)
    (S := fun u => u = m.me ∨ u ∈ Mem.held m ∨ ∃ e ∈ evs, u ∈ eventIds e) (me := m.me)
    (Or.inl rfl) (fun e he v hv => Or.inr (Or.inr ⟨e, he, hv⟩))
    ⟨rfl, fun v hv => Or.inr (Or.inl (by simp [Mem.held, hv])),
      fun v hv => Or.inr (Or.inl (by simp [Mem.held, hv])),
      fun e he => Or.inr (Or.inl (by simp [Mem.held, he]))⟩
  exact h.acts

end Algorithm
end Mesh
