import MeshProtocol.Cone
import MeshProtocol.BondFacts

namespace Mesh.Flood
open Algorithm
variable {Id : Type} [Fintype Id] [DecidableEq Id]
noncomputable section

def encode (c : FixedCode Id) : List Id → List Bool
  | [] => []
  | x :: xs => true :: (c.enc x ++ encode c xs)

omit [Fintype Id] [DecidableEq Id] in
theorem readable (c : FixedCode Id) : Function.Injective (encode c) := by
  intro a
  induction a with
  | nil => intro b; cases b <;> simp [encode]
  | cons x xs ih =>
    intro b
    cases b with
    | nil => simp [encode]
    | cons y ys =>
      simp only [encode,List.cons.injEq,true_and]
      intro eq
      have h := congrArg (List.take c.width) eq
      have e : c.enc x = c.enc y := by
        simpa [List.take_append,c.length_enc] using h
      exact ⟨c.injective e,ih (List.append_cancel_left (e ▸ eq))⟩

def learn : Event Id Id → List Id
  | .woke => []
  | .contact x | .linked x => [x]
  | .received x y => [x,y]

def emit (l : List Id) : List (Action Id Id) :=
  l.flatMap fun x => .link x :: l.map (Action.send x)

def proto (Id : Type) [Fintype Id] [DecidableEq Id] : Protocol Id Id (List Id) where
  start _ _ := []
  step m es _ := let l := (m ++ es.flatMap learn).dedup; (l, emit l)
  accepts _ _ := True
  mentions x := [x]
  held := id
  memBits := encode (idCode Id)
  msgBits := (idCode Id).enc
  mem_readable := fun h => readable (idCode Id) h
  msg_readable := (idCode Id).injective
  packetBits := (idCode Id).width
  packet_small _ := ((idCode Id).length_enc _).le

variable {Δ : Nat} (E : Execution (proto Id) Δ)

theorem state (t : Nat) (v : Id) : (E.memory (t+1) v).Nodup ∧
    ∀ x ∈ E.memory (t+1) v, E.Knows t v x := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have old : (E.memory t v).Nodup ∧ ∀ x ∈ E.memory t v, E.Knows t v x := by
      cases t with
      | zero => simp [E.start,proto]
      | succ t =>
        have h := ih t (by omega)
        exact ⟨h.1,fun x hx => .remembers (h.2 x hx) hx⟩
    by_cases on : E.online t v
    · have h := congrArg Prod.fst (E.runs on)
      simp only [proto] at h
      rw [h]
      refine ⟨List.nodup_dedup _,?_⟩
      intro x hx
      rcases List.mem_append.mp (List.mem_dedup.mp hx) with a | b
      · exact old.2 x a
      obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp b
      cases e with
      | woke => simp [learn] at hx
      | contact u => simp [learn] at hx; subst x; exact .contact he
      | linked u => simp [learn] at hx; subst x; exact .linked he
      | received u m =>
        simp [learn] at hx
        rcases hx with rfl | rfl
        · exact .sender he
        exact .message he (by simp [proto])
    rw [(E.sleeps on).1]
    exact old

theorem acts (t : Nat) (v : Id) (a : Action Id Id) : a ∈ E.actions t v ↔
    E.online t v ∧ ∃ x ∈ E.memory (t+1) v,
      a = .link x ∨ ∃ y ∈ E.memory (t+1) v, .send x y = a := by
  by_cases on : E.online t v
  · have h := E.runs on
    have f := congrArg Prod.fst h
    have g := congrArg Prod.snd h
    dsimp only [proto] at f g
    simp [f,g,emit,on]
  simp [(E.sleeps on).2,on]

theorem safe : E.NoGuessing := by
  intro t v
  constructor
  · intro u h
    obtain ⟨_,x,hx,a⟩ := (acts E _ _ _).mp h
    simp at a
    exact (state E t v).2 u (a.symm ▸ hx)
  intro u m h w hw
  obtain ⟨_,x,_,a⟩ := (acts E _ _ _).mp h
  simp at a
  simp [proto] at hw
  subst w
  exact (state E t v).2 m (by grind)

theorem mergeReserve {k T : Nat} (few : E.FewChanges k T) (pos : 0 < T)
    (stable : E.StableContacts T) (delay : Δ ≤ T) :
    (∀ t v, (E.memory (t+1) v).length ≤ Execution.budget k t) ∧
    ∀ s u v, E.contact s u v → E.linked (s+T) u v := by
  constructor
  · intro t v
    have h := state E t v
    exact (h.1.length_le_of_subset (fun x hx => (E.coneSafety (safe E) t).2 v x (h.2 x hx))).trans
      (E.coneBound few pos t v)
  intro s u v c
  have on := (E.allowed_online (stable s u v c s le_rfl (by omega))).1
  have dial : .link v ∈ E.actions s u := by
    refine (acts E _ _ _).mpr ⟨on,v,?_,.inl rfl⟩
    have f := congrArg Prod.fst (E.runs on)
    dsimp only [proto] at f
    rw [f]
    exact List.mem_dedup.mpr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(E.told_contact _ _ _).mpr ⟨on,c⟩,by simp [learn]⟩)))
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp dial
  apply stable.linkByDeadline c delay hi (fun _ _ _ => trivial)
  intro t _ _
  simp [acts]

theorem retain {t : Nat} {u v : Id} (h : u ∈ E.memory t v) : u ∈ E.memory (t+1) v := by
  by_cases on : E.online t v
  · have f := congrArg Prod.fst (E.runs on)
    dsimp only [proto] at f
    rw [f]
    exact List.mem_dedup.mpr (List.mem_append.mpr (.inl h))
  rwa [(E.sleeps on).1]

theorem linkedStored {t : Nat} {u v : Id} (l : E.linked t u v) :
    (u ∈ E.memory t v ∨ .linked u ∈ E.events t v) ∧ u ∈ E.memory (t+1) v := by
  induction t with
  | zero => exact (E.no_links _ _ l).elim
  | succ t ih =>
    by_cases old : E.linked t u v
    · exact ⟨.inl (ih old).2,retain E (ih old).2⟩
    have a := (E.told_linked t v u).mpr ⟨l,old⟩
    have on := (E.allowed_online (E.allowed_symm ((E.link_next _ _ _).mp l).1)).1
    have f := congrArg Prod.fst (E.runs on)
    dsimp only [proto] at f
    refine ⟨.inr a,?_⟩
    rw [f]
    exact List.mem_dedup.mpr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,a,by simp [learn]⟩)))

theorem backDeadline {r s T : Nat} {u v : Id} (l : E.linked r u v) (rs : r < s)
    (avail : ∀ t, s ≤ t → t ≤ s+T → E.allowed t u v) (delay : Δ ≤ T) :
    E.linked (s+T) u v := by
  have mem : u ∈ E.memory s v := by
    clear avail
    induction rs with
    | refl => exact (linkedStored E l).2
    | step _ ih => exact retain E ih
  have on := (E.allowed_online (E.allowed_symm (avail s le_rfl (by omega)))).1
  have dial := (acts E s v (.link u)).mpr ⟨on,u,retain E mem,.inl rfl⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp dial
  obtain ⟨q,lo,up,fin⟩ := E.asked_opens hi (fun t a b =>
    ⟨E.allowed_symm (avail t a (by omega)),trivial⟩)
  have op := (E.opened_iff q u v).mpr ⟨s,i,lo,up,.inr ⟨hi,fin,trivial⟩⟩
  suffices ∀ t, q ≤ t → t ≤ s+T → E.linked t u v from this _ (by omega) le_rfl
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro a b
    refine (E.link_next _ _ _).mpr ⟨avail _ (by omega) b,?_,by simp [acts]⟩
    by_cases eq : q = t+1
    · exact .inr (eq ▸ op)
    exact .inl (ih (by omega) (by omega))
end
end Mesh.Flood
