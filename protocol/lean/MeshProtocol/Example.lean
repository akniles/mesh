import MeshProtocol.BondFacts

/-!
# An example execution

Without an example, the rules of `Execution` could contradict each other, and then
every statement about executions would be true for nothing. Here is one execution
that satisfies all of them, with nodes that wake up, a contact, a link that opens
after a delay, and a protocol that reacts to a contact.

Two nodes, `true` and `false`, wake up at tick 1. At the same tick `true` is given the
identifier of `false` and asks for a link. The link opens at tick 2, after the delay
`Δ = 1`.
-/

namespace Mesh
namespace Example

/-- A node that is given a contact asks for a link with it, and does nothing else. -/
def protocol : Protocol Bool Unit Unit where
  start _ _ := ()
  step _ events _ := ((), events.filterMap fun e => match e with
    | Event.contact u => some (Action.link u)
    | _ => none)
  accepts _ _ := True
  mentions _ := []
  held _ := []
  memBits _ := []
  msgBits _ := []
  mem_readable _ := rfl
  msg_readable _ := rfl
  packetBits := 0
  packet_small _ := Nat.le_refl _

def events (t : Nat) (v : Bool) : List (Event Bool Unit) :=
  if t = 1 then (if v = true then [.woke, .contact false] else [.woke])
  else if t = 2 then [.linked (!v)]
  else []

def actions (t : Nat) (v : Bool) : List (Action Bool Unit) :=
  if t = 1 ∧ v = true then [.link false] else []

def finish (u : Bool) (s i : Nat) : Option Nat :=
  if s = 1 ∧ i = 0 ∧ u = true then some 2 else none

variable {s t i j : Nat} {u v : Bool} {m : Unit}

theorem actions_link : (actions s u)[i]? = some (.link v) ↔ s = 1 ∧ u = true ∧ i = 0 ∧ v = false := by
  unfold actions
  by_cases h : s = 1 ∧ u = true
  · obtain ⟨hs, hu⟩ := h
    subst hs hu
    rcases i with _ | i <;> simp
  · simp [h]
    exact fun h1 h2 _ => absurd ⟨h1, h2⟩ h

theorem actions_no_send : (actions s u)[i]? ≠ some (.send v m) := by
  unfold actions; split <;> rcases i with _ | i <;> simp

theorem actions_no_unlink : (actions s u)[i]? ≠ some (.unlink v) := by
  unfold actions; split <;> rcases i with _ | i <;> simp

theorem events_no_received : (events t v)[j]? ≠ some (.received u m) := by
  unfold events; by_cases h1 : t = 1 <;> by_cases h2 : t = 2 <;> cases v <;> rcases j with _ | _ | j <;> simp [h1,h2]

theorem events_woke : .woke ∈ events t v ↔ t = 1 := by
  unfold events; by_cases h1 : t = 1 <;> by_cases h2 : t = 2 <;> cases v <;> simp_all

theorem events_contact : .contact u ∈ events t v ↔ t = 1 ∧ v = true ∧ u = false := by
  unfold events; by_cases h1 : t = 1 <;> by_cases h2 : t = 2 <;> cases v <;> simp_all

theorem events_linked : .linked u ∈ events t v ↔ t = 2 ∧ u = !v := by
  unfold events; by_cases h1 : t = 1 <;> by_cases h2 : t = 2 <;> cases v <;> simp_all

/-- The execution described above. -/
def execution : Execution protocol 1 where
  bits _ _ _ := false
  online t _ := 1 ≤ t
  capable _ := false
  allowed t u v := 1 ≤ t ∧ u ≠ v
  contact t v u := t = 1 ∧ v = true ∧ u = false
  linked t u v := 2 ≤ t ∧ u ≠ v
  opened t u v := t = 2 ∧ u ≠ v
  memory _ _ := ()
  events := events
  actions := actions
  allowed_symm := fun ⟨h, ne⟩ => ⟨h, Ne.symm ne⟩
  allowed_online := fun ⟨h, ne⟩ => ⟨h, ne⟩
  opened_symm := fun ⟨h, ne⟩ => ⟨h, Ne.symm ne⟩
  nobody := fun _ h => by omega
  no_links := fun _ _ h => by omega
  start := fun _ => rfl
  runs := by
    intro t v ht
    simp only [events, actions, protocol]
    by_cases h1 : t = 1
    · subst h1; cases v <;> simp
    · by_cases h2 : t = 2
      · subst h2; simp
      · simp [h1, h2]
  sleeps := by
    intro t v h
    have : t = 0 := by omega
    subst this
    simp [actions]
  link_next := by
    intro t u v
    have h1 : Action.unlink v ∉ actions t u := by unfold actions; split <;> simp
    have h2 : Action.unlink u ∉ actions t v := by unfold actions; split <;> simp
    constructor
    · rintro ⟨h, ne⟩
      refine ⟨⟨by omega, ne⟩, ?_, h1, h2⟩
      by_cases h3 : 2 ≤ t
      · exact Or.inl ⟨h3, ne⟩
      · exact Or.inr ⟨by omega, ne⟩
    · rintro ⟨⟨_, ne⟩, ⟨h, _⟩ | ⟨h, _⟩, _, _⟩
      · exact ⟨by omega, ne⟩
      · exact ⟨by omega, ne⟩
  finish u s i := if s = 1 ∧ i = 0 ∧ u = true then some 2 else none
  opened_iff := by
    intro t u v
    constructor
    · rintro ⟨rfl, ne⟩
      refine ⟨1, 0, by omega, by omega, ?_⟩
      cases u <;> cases v <;> simp_all [actions, protocol]
    · rintro ⟨s, i, h1, h2, ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := actions_link.mp h3
        simp at h4
        subst h4
        exact ⟨rfl, by simp⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := actions_link.mp h3
        simp at h4
        subst h4
        exact ⟨rfl, by simp⟩
  asked_opens := by
    intro s i u v h _
    obtain ⟨rfl, rfl, rfl, rfl⟩ := actions_link.mp h
    exact ⟨2, by omega, by omega, by simp⟩
  arrival _ _ _ := none
  unique_source := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ h
    simp at h
  received_sent := by
    intro t j u v m
    constructor
    · intro h; exact absurd h events_no_received
    · rintro ⟨_, _, _, _, _, _, _, h⟩; simp at h
  sent_received := by
    intro s i u v m h
    exact absurd h actions_no_send
  initial_events := fun _ => rfl
  once := by
    intro t v i j e hi hj _
    unfold events at hi hj
    (by_cases h1 : t = 1 <;> by_cases h2 : t = 2 <;> cases v <;> simp [h1,h2] at hi hj) <;> rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      simp at hi hj <;>
      first | (subst hi; cases hj; done) | simp_all
  told_woke := by
    intro t v
    rw [events_woke]
    constructor
    · intro h; exact ⟨by omega, by omega⟩
    · rintro ⟨h, h2⟩; omega
  told_contact := by
    intro t v u
    rw [events_contact]
    constructor
    · intro h; exact ⟨by omega, h⟩
    · rintro ⟨_, h⟩; exact h
  told_linked := by
    intro t v u
    rw [events_linked]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨⟨by omega, by cases v <;> simp⟩, ?_⟩
      rintro ⟨h2, _⟩
      omega
    · rintro ⟨⟨h, ne⟩, h2⟩
      have h3 : ¬ 2 ≤ t := fun h3 => h2 ⟨h3, ne⟩
      refine ⟨by omega, ?_⟩
      cases u <;> cases v <;> simp_all

/-! ## The assumptions hold

The execution above satisfies every assumption of `Execution.Admissible`, with at most
4 changes near a node in 2 ticks, n₀ = 9 and 100% cut density. Both nodes are ordinary. So the assumptions are not contradictory, and the requirement
`KeepsBonds` is not asking for the impossible. This is a small world: it checks that the
definitions can be satisfied, not that they are right. -/

theorem fewChanges : execution.FewChanges 4 2 := by
  intro t v
  refine (AtMost.of_list [(0, Execution.Change.on true), (0, Execution.Change.on false),
    (1, Execution.Change.contact true), (1, Execution.Change.contact false)]).mono ?_
  rintro ⟨c, ch⟩ ⟨_, _, hn⟩
  cases ch with
  | off u => simp [Execution.Near, execution] at hn
  | on u =>
    simp [Execution.Near, execution] at hn
    obtain rfl : c = 0 := by omega
    cases u <;> simp
  | broken u =>
    simp [Execution.Near, execution] at hn
    exact absurd hn.2 hn.1.2
  | contact u =>
    simp [Execution.Near, execution] at hn
    obtain rfl : c = 1 := by rcases hn with h | h <;> exact h.1
    cases u <;> simp

theorem capablePairsAllowed : execution.CapablePairsAllowed 0 := by
  intro t v hv m _ l _ all
  cases l with
  | nil => simp
  | cons x xs =>
    obtain ⟨⟨hx, ho, _⟩, hn⟩ := all x (by simp)
    exact absurd ⟨ho, hx.symm⟩ hn

theorem enoughCapable : execution.EnoughCapable 2 9 1 := by
  intro t v m large
  exact (large ⟨2, by omega, (AtMost.of_list [true,false]).mono fun x _ => by cases x <;> simp⟩).elim

/-- Bonded nodes are the same node, or it is the tick 3 or later. -/
theorem bonded_late {t : Nat} : execution.Bonded 2 t u v → u = v ∨ 3 ≤ t := by
  intro h
  induction h with
  | self _ => exact Or.inl rfl
  | contact hc _ => exact Or.inr (by simp [execution] at hc; omega)
  | back hl _ _ _ _ => exact Or.inr (by simp [execution] at hl; omega)
  | keep _ _ _ ih => exact ih.imp id (fun _ => by omega)
  | symm _ ih => exact ih.imp Eq.symm id
  | trans _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1
    · rcases ih2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr h2
    · exact Or.inr h1

theorem dense : execution.DenseCuts 2 100 := by
  intro t v A B _ _ dis cover l _ all
  cases l with
  | nil => simp
  | cons p ps =>
    obtain ⟨a,b,no⟩ := all p (by simp)
    have ne : p.1 ≠ p.2 := fun e => dis _ a (e.symm ▸ b)
    have hb : execution.Bonded 2 t p.1 p.2 := .trans (.symm ((cover _).mpr (.inl a))) ((cover _).mpr (.inr b))
    have ht := (bonded_late hb).resolve_left ne
    exact (no (fun r hr _ => ⟨by omega, ne⟩)).elim

theorem smallNetworksGrow : execution.SmallNetworksGrow 2 9 := by
  intro t u v _ hne _
  exact ⟨by omega, hne⟩

theorem freshGroupsSmall : execution.FreshGroupsSmall 2 9 :=
  fun _ _ => ⟨2, by omega, (AtMost.of_list [true, false]).mono fun x _ => by cases x <;> simp⟩

theorem stableContacts (T : Nat) : execution.StableContacts T := by
  intro s u v hc t hs _
  change s = 1 ∧ u = true ∧ v = false at hc
  rcases hc with ⟨rfl,rfl,rfl⟩
  exact ⟨hs, by decide⟩

theorem admissible (quiet : Nat → Nat) : execution.Admissible 4 2 9 1 0 100 quiet := by
  refine ⟨fewChanges, capablePairsAllowed, enoughCapable, dense, smallNetworksGrow, freshGroupsSmall, stableContacts 2, ?_⟩
  intro s t n v _ _ _ x y z hx hy hz
  have self : ∀ w, execution.Contributor 2 s t v w → execution.Bonded 2 s w w :=
    fun _ hw => .self (hw.1 s (Nat.le_refl _) (by omega))
  have eqs : x = y ∨ x = z ∨ y = z := by cases x <;> cases y <;> cases z <;> simp
  rcases eqs with rfl | rfl | rfl
  · exact Or.inl (self _ hx)
  · exact Or.inr (Or.inl (self _ hx))
  · exact Or.inr (Or.inr (self _ hy))

theorem quotaAtThreshold : ¬ execution.EnoughCapable 2 2 a := by
  intro h
  have pair : execution.Bonded 2 3 true false :=
    Execution.Bonded.contact (s := 1) ⟨rfl,rfl,rfl⟩ (stableContacts 2 1 true false ⟨rfl,rfl,rfl⟩)
  have large : ¬ ∃ n < 2, AtMost n (execution.network 2 3 true) := by
    rintro ⟨n,lt,b⟩
    have size := b [true,false] (by decide) (by
      intro x _; cases x
      · exact pair
      · exact .self pair.onlineLeft)
    simp at size
    omega
  have zero : AtMost 0 (fun u => execution.Bonded 2 3 true u ∧ execution.capable u = true) := by
    intro l _ all
    cases l with
    | nil => simp
    | cons x xs => exact (Bool.false_ne_true (all x (by simp)).2).elim
  exact large ⟨a * 0, by simp, h _ _ 0 large zero⟩

theorem keepsBonds : execution.KeepsBonds 2 H := by
  intro t u v _ h
  rcases bonded_late h with rfl | h2
  · exact Path.here _
  · by_cases hne : u = v
    · subst hne; exact Path.here _
    · exact Path.next (Path.here u) ⟨by omega, hne⟩

end Example
end Mesh
