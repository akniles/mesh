import MeshProtocol.ChannelProvenance

namespace Mesh.Channel
variable {Id Addr M : Type}
abbrev Desc (Id Addr : Type) := Id × Addr
structure Frame (Id Addr : Type) where
  refs : List (Desc Id Addr)
  payload : List Bool
inductive Notice (Id Addr : Type) where
  | external (peer : Desc Id Addr)
  | ordinary (peer : Desc Id Addr)
  | receive (peer : Id) (ext : Bool) (frame : Frame Id Addr)
inductive Act (Id Addr : Type) where
  | call (peer : Desc Id Addr)
  | close (peer : Id)
  | send (peer : Id) (ext : Bool) (frame : Frame Id Addr)
def Notice.refs : Notice Id Addr → List (Desc Id Addr)
  | .external p | .ordinary p => [p]
  | .receive _ _ f => f.refs
def Act.refs : Act Id Addr → List (Desc Id Addr)
  | .call p => [p]
  | .close _ => []
  | .send _ _ f => f.refs

structure Machine (Id Addr M : Type) where
  init : Id → Bool → M
  held : M → List (Desc Id Addr)
  accepts : M → Id → Prop
  step : M → Desc Id Addr → List (Notice Id Addr) → (Nat → Bool) → M × List (Act Id Addr)
  empty : ∀ u c, held (init u c) = []
  localRefs : ∀ m self es bits p,
    p ∈ held (step m self es bits).1 ∨ (∃ a ∈ (step m self es bits).2, p ∈ a.refs) →
    p ∈ held m ∨ p = self ∨ ∃ e ∈ es, p ∈ e.refs

namespace Trace
variable (E : Trace Id Addr) (T : Nat)
def Via (t : Nat) (u v : Id) (ext : Bool) := if ext then E.ChannelAt T t u v else E.linked t u v
def Back (s : Nat) (u v : Id) :=
  (∃ r, E.linked r u v ∧ r < s ∧ ¬ E.online (r+1) v ∧ ∀ t, r < t → t < s → ¬ E.online t v) ∧
  (E.Direction s (s+T) u v ∨ E.Direction s (s+T) v u)
inductive Obl : Nat → Id → Id → Prop
  | self : E.online t u → Obl t u u
  | meet : E.intro s u v → Obl (s+T) u v
  | back : E.Back T s u v → Obl (s+T) u v
  | keep : Obl t u v → E.online (t+1) u → E.online (t+1) v → Obl (t+1) u v
  | symm : Obl t u v → Obl t v u
  | trans : Obl t u v → Obl t v w → Obl t u w
end Trace

structure Run (P : Machine Id Addr M) (Δ T : Nat) extends Trace Id Addr where
  pos : 0 < Δ
  stable : ∀ t u, online t u → online (t+1) u → addr t u = addr (t+1) u
  directs : ∀ t u v, dial t u v → u ≠ v ∧ online t u ∧ online t v
  channels : ∀ t u v, toTrace.ChannelAt T t u v → u ≠ v ∧ online t u ∧ online t v
  bonds : ∀ t u v, bond t u v ↔ toTrace.Obl T t u v
  capable : Id → Bool
  bits : Nat → Id → Nat → Bool
  mem : Nat → Id → M
  obs : Nat → Id → List (Notice Id Addr)
  acts : Nat → Id → List (Act Id Addr)
  start : ∀ u, mem 0 u = P.init u (capable u)
  runs : ∀ t u, online t u → (mem (t+1) u, acts t u) =
    P.step (mem t u) (u,addr t u) (obs t u) (bits t u)
  sleeps : ∀ t u, ¬ online t u → mem (t+1) u = mem t u ∧ acts t u = [] ∧ obs t u = []
  broken : Nat → Id → Id → Prop
  breaks : ∀ t u v, broken t u v ↔ broken t v u
  finish : Id → Nat → Nat → Option Nat
  sound : ∀ u s i d, finish u s i = some d → ∃ v a, (acts s u)[i]? = some (.call (v,a)) ∧
    toTrace.Handshake s d u v a ∧ d ≤ s+Δ ∧ P.accepts (mem d v) u
  opens : ∀ u s i v a, (acts s u)[i]? = some (.call (v,a)) → addr s v = a →
    toTrace.Direction s (s+Δ) u v → (∀ t, s ≤ t → t ≤ s+Δ → P.accepts (mem t v) u) →
    ∃ d, finish u s i = some d
  initial : ∀ u v, ¬ linked 0 u v
  next : ∀ t u v, linked (t+1) u v ↔ online (t+1) u ∧ online (t+1) v ∧
    .close v ∉ acts t u ∧ .close u ∉ acts t v ∧
    ((linked t u v ∧ ¬ broken (t+1) u v) ∨ ∃ s i a,
      ((acts s u)[i]? = some (.call (v,a)) ∧ finish u s i = some (t+1)) ∨
      ((acts s v)[i]? = some (.call (u,a)) ∧ finish v s i = some (t+1)))
  external : ∀ t u v a, .external (v,a) ∈ obs t u ↔ toTrace.ChannelAt T t u v ∧ addr t v = a
  ordinary : ∀ t u v a, .ordinary (v,a) ∈ obs t u ↔ linked t u v ∧ addr t v = a
  arrival : Id → Nat → Nat → Option (Nat × Nat)
  receive : ∀ t v j u b f, (obs t v)[j]? = some (.receive u b f) ↔
    ∃ s i, (acts s u)[i]? = some (.send v b f) ∧ arrival u s i = some (t,j)
  arrives : ∀ u s i t j, arrival u s i = some (t,j) → ∃ v b f,
    (acts s u)[i]? = some (.send v b f) ∧ s < t ∧ t ≤ s+Δ ∧
    (∀ r, s ≤ r → r ≤ t → toTrace.Via T r u v b) ∧ (obs t v)[j]? = some (.receive u b f)
  unique : ∀ u s i s' i' t j v b f, (acts s u)[i]? = some (.send v b f) →
    (acts s' u)[i']? = some (.send v b f) → arrival u s i = some (t,j) →
    arrival u s' i' = some (t,j) → s = s' ∧ i = i'
  delivers : ∀ u s i v b f, (acts s u)[i]? = some (.send v b f) →
    (∀ r, s ≤ r → r ≤ s+Δ → toTrace.Via T r u v b) → ∃ t j, arrival u s i = some (t,j)

namespace Run
variable {P : Machine Id Addr M} {Δ T : Nat} (E : Run P Δ T)

theorem handshake {u v : Id} {a : Addr} {s i d : Nat}
    (act : (E.acts s u)[i]? = some (.call (v,a))) (fin : E.finish u s i = some d) :
    E.toTrace.Handshake s d u v a := by
  obtain ⟨w,b,h,hs,_⟩ := E.sound _ _ _ _ fin
  rw [act] at h
  cases h
  exact hs

theorem transport : E.toTrace.Transport T := by
  refine ⟨E.stable,E.directs,?_,E.channels,fun s u v h => (E.bonds _ _ _).2 (.meet h)⟩
  intro t
  induction t with
  | zero => exact fun u v h => (E.initial u v h).elim
  | succ t ih =>
    intro u v h
    obtain ⟨a,b,d,e,g⟩ := (E.next t u v).1 h
    have rev := (E.next t v u).2
    refine ⟨?_,a,b,rev ⟨b,a,e,d,?_⟩⟩
    · rcases g with ⟨old,c⟩ | ⟨s,i,z,⟨act,fin⟩ | ⟨act,fin⟩⟩
      · exact (ih u v old).1
      · have hs := E.handshake act fin
        exact (E.directs _ _ _ (hs.2.2 _ (Nat.le_of_lt hs.1) (Nat.le_refl _))).1
      · have hs := E.handshake act fin
        exact (E.directs _ _ _ (hs.2.2 _ (Nat.le_of_lt hs.1) (Nat.le_refl _))).1.symm
    · rcases g with ⟨old,c⟩ | ⟨s,i,z,pair⟩
      · exact .inl ⟨(ih u v old).2.2.2,fun f => c ((E.breaks _ _ _).2 f)⟩
      · exact .inr ⟨s,i,z,pair.symm⟩

theorem provenance (t : Nat) : ∀ u p,
    p ∈ P.held (E.mem (t+1) u) ∨ (∃ a ∈ E.acts t u, p ∈ a.refs) →
    E.toTrace.Source T t u p.1 p.2 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro u p out
    have old : p ∈ P.held (E.mem t u) → E.toTrace.Source T t u p.1 p.2 := by
      cases t with
      | zero => simp [E.start,P.empty]
      | succ r => exact fun m => .retain (ih r (by omega) u p (.inl m))
    by_cases onl : E.online t u
    · have step := E.runs t u onl
      have localStep := P.localRefs (E.mem t u) (u,E.addr t u) (E.obs t u) (E.bits t u) p
      rw [← step] at localStep
      rcases localStep out with prior | rfl | ⟨e,he,hp⟩
      · exact old prior
      · exact .own onl
      cases e with
      | external q =>
        obtain ⟨v,a⟩ := q
        obtain ⟨ch,rfl⟩ := (E.external _ _ _ _).1 he
        obtain rfl := List.mem_singleton.mp hp
        exact .channel ch
      | ordinary q =>
        obtain ⟨v,a⟩ := q
        obtain ⟨link,rfl⟩ := (E.ordinary _ _ _ _).1 he
        obtain rfl := List.mem_singleton.mp hp
        exact .ordinary link
      | receive w b f =>
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp he
        obtain ⟨s,i,act,arr⟩ := (E.receive _ _ _ _ _ _).1 hj
        obtain ⟨v,c,g,h,lt,_,via,_⟩ := E.arrives _ _ _ _ _ arr
        rw [act] at h
        cases h
        refine .packet (ih s lt w p (.inr ⟨_,List.mem_iff_getElem?.mpr ⟨i,act⟩,hp⟩)) lt ?_
        have route := via s (Nat.le_refl _) (Nat.le_of_lt lt)
        cases b
        · exact .inl route
        · exact .inr route
    · obtain ⟨same,nil,_⟩ := E.sleeps _ _ onl
      apply old
      simpa [same,nil] using out

theorem causal : E.toTrace.Causal T := by
  intro t u v edge
  cases t with
  | zero => exact (E.initial _ _ edge).elim
  | succ t =>
    rcases ((E.next t u v).1 edge).2.2.2.2 with ⟨prev,_⟩ | ⟨s,i,a,⟨act,fin⟩ | ⟨act,fin⟩⟩
    · exact .inl ⟨t,rfl,prev⟩
    · exact .inr ⟨s,a,.inl ⟨E.provenance s u (v,a) (.inr
        ⟨_,List.mem_iff_getElem?.mpr ⟨i,act⟩,List.mem_singleton_self _⟩),E.handshake act fin⟩⟩
    · exact .inr ⟨s,a,.inr ⟨E.provenance s v (u,a) (.inr
        ⟨_,List.mem_iff_getElem?.mpr ⟨i,act⟩,List.mem_singleton_self _⟩),E.handshake act fin⟩⟩

end Run
end Mesh.Channel
