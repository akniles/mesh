import MeshProtocol.NAT

/-! Parent: refute NAT.Solvable via a realized wrong-way introduction.
First realize an ordinary pair unconditionally, then reuse the uninformed
node's entire local run when the other node becomes capable. -/
namespace Mesh.NAT.Pair
variable {Msg Mem : Type} (P : Protocol Bool Msg Mem)

def input (t : Nat) (v : Bool) : List (Event Bool Msg) :=
  if t = 1 then (if v then [.woke, .contact false] else [.woke]) else []

def state (ω : Randomness Bool) (v cap : Bool) : Nat → Mem
  | 0 => P.start v cap
  | t+1 => if t = 0 then state ω v cap t else
      (P.step (state ω v cap t) (input t v) (fun i => ω (t,v,i))).1

def acts (ω : Randomness Bool) (v cap : Bool) (t : Nat) :=
  if t = 0 then [] else (P.step (state P ω v cap t) (input t v) (fun i => ω (t,v,i))).2

def Safe (b : Bool) := b = true → ∀ ω t, Action.link true ∉ acts P ω false false t

def run (b : Bool) (safe : Safe P b) (ω : Randomness Bool) : Execution P 1 where
  bits t v i := ω (t,v,i)
  capable v := v && b
  online t _ := 1 ≤ t
  canMaintain t u v := 1 ≤ t ∧ u ≠ v
  canDial t u v := 1 ≤ t ∧ u ≠ v ∧ (v && b) = true
  dial_possible h := ⟨h.1,h.2.1⟩
  contact t u v := t = 1 ∧ u = true ∧ v = false
  linked _ _ _ := False
  opened _ _ _ := False
  memory t v := state P ω v (v && b) t
  events := input
  actions t v := acts P ω v (v && b) t
  canMaintain_symm h := ⟨h.1,h.2.symm⟩
  canMaintain_online h := h
  opened_symm := id
  nobody := by simp
  no_links := by simp
  start _ := rfl
  runs := by
    intro t v ht
    simp [state, acts, show t ≠ 0 by omega]
  sleeps := by
    intro t v ht
    simp [state, acts, show t = 0 by omega]
  link_next := by simp
  finish _ _ _ := none
  finish_valid := by simp
  opened_iff := by simp
  asked_opens := by
    intro s i u v act h
    obtain ⟨_,ne,hb⟩ := (h s le_rfl (by omega)).1
    obtain ⟨rfl, hb⟩ := Bool.and_eq_true_iff.mp hb
    cases u
    · exact (safe hb ω s (List.mem_of_getElem? act)).elim
    · exact (ne rfl).elim
  arrival _ _ _ := none
  unique_source := by simp
  received_sent := by
    intro t j u v m
    simp only [and_false, exists_false, reduceCtorEq, iff_false]
    intro h
    have := List.mem_of_getElem? h
    cases v <;> by_cases ht : t = 1 <;> simp [input,ht] at this
  sent_received := by
    intro s i u v m _ h
    exact (h s le_rfl (by omega)).elim
  initial_events _ := rfl
  once := by
    intro t v i j e hi hj _
    by_cases ht : t = 1
    · cases v <;> rcases i with _|_|i <;> rcases j with _|_|j <;> simp_all [input] <;> grind
    · simp [input,ht] at hi
  told_woke := by
    intro t v
    cases v <;> by_cases ht : t = 0 <;> simp [input,ht]
  told_contact := by
    intro t v u
    cases v <;> by_cases ht : t = 1 <;> simp [input,ht]
  told_linked := by
    intro t v u
    cases v <;> by_cases ht : t = 0 <;> simp [input,ht]

def env (b : Bool) (safe : Safe P b) : Environment P 1 where
  run := run P b safe
  bits_are_used _ _ _ _ := rfl
  canMaintain_is_fixed _ _ _ _ _ := Iff.rfl
  dial_fixed _ _ _ _ _ := Iff.rfl
  online_is_fixed _ _ _ _ := Iff.rfl
  contact_is_fixed _ _ _ _ _ := Iff.rfl
  link_delay _ _ _ := 1
  packet_delay _ _ _ := 1
  link_delay_is_fixed := by simp [run]
  packet_delay_is_fixed := by simp [run]

variable {P} {b : Bool} (safe : Safe P b) (ω : Randomness Bool) {T n₀ : Nat}

theorem late {t : Nat} {u v : Bool} (h : (run P b safe ω).Bonded T t u v) :
    u = v ∨ 1+T ≤ t := by
  induction h with
  | self _ => exact .inl rfl
  | contact hc _ => exact .inr (by rw [show _ = 1 from hc.1])
  | back hl _ _ _ _ => exact False.elim hl
  | keep _ _ _ ih => exact ih.imp id (fun _ => by omega)
  | symm _ ih => exact ih.imp Eq.symm id
  | trans _ _ i j => grind

theorem valid (large : 2 < n₀) (quiet : Nat → Nat) :
    (env P b safe).Admissible 4 T n₀ 1 0 100 quiet := by
  intro w
  have small : ∀ Q : Bool → Prop, ∃ n < n₀, AtMost n Q := fun _ =>
    ⟨2,large,(AtMost.of_list [true,false]).mono fun x _ => by cases x <;> simp⟩
  change (run P b safe w).Admissible 4 T n₀ 1 0 100 quiet ∧ (run P b safe w).JoinWindow T n₀
  refine ⟨⟨?_,?_,fun _ _ _ big => (big (small _)).elim,?_,?_,fun _ _ => small _,?_,?_⟩,
    fun _ _ => small _,?_⟩
  · intro t v
    refine (AtMost.of_list [(0, Execution.Change.on true), (0, Execution.Change.on false),
      (1, Execution.Change.contact true), (1, Execution.Change.contact false)]).mono ?_
    rintro ⟨c,ch⟩ ⟨_,_,hn⟩
    cases ch with
    | off u => simp [Execution.Near,run] at hn
    | on u =>
      have h : ¬ 1 ≤ c := hn.1
      obtain rfl : c = 0 := by omega
      cases u <;> simp
    | broken u => exact False.elim hn.1
    | contact u =>
      obtain rfl : c = 1 := by rcases hn with h | h <;> exact h.1
      cases u <;> simp
  · intro t v hv m _ l _ all
    cases l with
    | nil => simp
    | cons x xs =>
      obtain ⟨⟨hx,_,cap⟩,no⟩ := all x (by simp)
      exact (no ⟨hv,hx.symm,cap⟩).elim
  · intro t v A B _ _ dis cover l _ all
    cases l with
    | nil => simp
    | cons p ps =>
      obtain ⟨a,c,no⟩ := all p (by simp)
      have ne : p.1 ≠ p.2 := fun e => dis _ a (e.symm ▸ c)
      have hb : (run P b safe w).Bonded T t p.1 p.2 :=
        .trans (.symm ((cover _).mpr (.inl a))) ((cover _).mpr (.inr c))
      have ht := (late safe w hb).resolve_left ne
      exact (no (fun r hr _ => ⟨by omega,ne⟩)).elim
  · exact fun _ _ _ _ ne _ => ⟨by omega, ne⟩
  · rintro s u v ⟨rfl,rfl,rfl⟩ t ht _
    exact ⟨ht,by decide⟩
  · intro s t n v _ _ _ x y z hx hy hz
    have self : ∀ u, (run P b safe w).Contributor T s t v u → (run P b safe w).Bonded T s u u :=
      fun _ hw => .self (hw.1 s le_rfl (by omega))
    have eqs : x = y ∨ x = z ∨ y = z := by cases x <;> cases y <;> cases z <;> simp
    rcases eqs with rfl | rfl | rfl
    · exact Or.inl (self _ hx)
    · exact Or.inr (Or.inl (self _ hx))
    · exact Or.inr (Or.inr (self _ hy))
  · intro s x y h _ t z _ _ g
    simp only [Execution.Intro,run] at h g
    grind

end Mesh.NAT.Pair
