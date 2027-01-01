import MeshProtocol.Dynamics
/- Frozen pre-fix regression only. -/

/-! Observable contract; the execution layer must derive bond and descriptor provenance. -/
namespace Mesh.LegacyChannel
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
end Mesh.LegacyChannel

namespace Mesh.LegacyChannel.Trace
variable {Id Addr : Type} (E : Trace Id Addr) (T : Nat)

/-- An upper bound, not a local oracle. Forgetting is ignored. A received
address has to come from a sender who already had it at send time. -/
inductive Source : Nat → Id → Id → Addr → Prop
  | own : E.online t v → Source t v v (E.addr t v)
  | channel : E.ChannelAt T t u v → Source t u v (E.addr t v)
  | ordinary : E.linked t u v → Source t u v (E.addr t v)
  | retain : Source t u v a → Source (t+1) u v a
  | packet : Source s w v a → s < t → (E.linked s w u ∨ E.ChannelAt T s w u) → Source t u v a

/-- Obligation for the indexed execution layer, NOT an admissibility clause.
A retained edge has the preceding link; a new one needs a causal dial. -/
def Causal := ∀ t u v, E.linked t u v →
  (∃ r, t = r+1 ∧ E.linked r u v) ∨
  ∃ r a, (E.Source T r u v a ∧ E.Handshake r t u v a) ∨
    (E.Source T r v u a ∧ E.Handshake r t v u a)

variable {E T} {s d : Nat} {x : Id} {a : Addr}

/-- Parent: isolatedReturn. Even delayed messages originating before the
return cannot disclose a fresh address. The owner itself is exempt. -/
theorem noLeak (tr : E.Transport T)
    (fresh : ∀ t, t < s → E.online t x → E.addr t x ≠ a)
    (closed : ∀ t, s ≤ t → t ≤ d → ∀ u, ¬ E.ChannelAt T t x u ∧ ¬ E.linked t x u)
    {t : Nat} {u : Id} (src : E.Source T t u x a) (ht : t ≤ d) : u = x ∧ s ≤ t := by
  induction src with
  | own onl => exact ⟨rfl,Nat.le_of_not_gt fun h => fresh _ h onl rfl⟩
  | @channel t u v edge =>
    have st := Nat.le_of_not_gt fun h => fresh t h (tr.2.2.2.1 _ _ _ edge).2.2 rfl
    obtain ⟨p,hp,hi,or⟩ := edge
    exact ((closed t st ht u).1 ⟨p,hp,hi,or.symm⟩).elim
  | @ordinary t u v edge =>
    have f := tr.2.2.1 _ _ _ edge
    have st := Nat.le_of_not_gt fun h => fresh t h f.2.2.1 rfl
    exact ((closed t st ht u).2 f.2.2.2).elim
  | retain _ ih =>
    obtain ⟨eq,lo⟩ := ih fresh closed (by omega)
    exact ⟨eq,by omega⟩
  | @packet r w v b t u _ lt path ih =>
    obtain ⟨eq,lo⟩ := ih fresh closed (by omega)
    rw [eq] at path
    have h := closed _ lo (by omega) u
    exact (path.elim h.2 h.1).elim

/-- Parent: first path on a historical return. The only possible initiation
is *toward* x. No old link, cache, or packet can bootstrap that direction. -/
theorem isolatedReturn (tr : E.Transport T) (causal : E.Causal T)
    (gap : ∀ r, r+1 = s → ¬ E.online r x)
    (fresh : ∀ t, t < s → E.online t x → E.addr t x ≠ a)
    (current : ∀ t, s ≤ t → t ≤ d → E.addr t x = a)
    (quiet : ∀ t, s ≤ t → t ≤ d → ∀ u, ¬ E.ChannelAt T t x u ∧ ¬ E.dial t x u) :
    ∀ t, s ≤ t → t ≤ d → ∀ u, ¬ E.linked t x u := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro st td u edge
    rcases causal t x u edge with ⟨r,rfl,old⟩ | ⟨r,b,openPair⟩
    · have lo : s ≤ r := by
        apply Nat.le_of_not_gt
        intro h
        exact gap r (by omega) (tr.2.2.1 _ _ _ old).2.1
      exact ih r (by omega) lo (by omega) u old
    have start : ∀ {y z}, (y = x ∨ z = x) → E.Handshake r t y z b → s ≤ r := by
      intro y z eq hs
      apply Nat.le_of_not_gt
      intro h
      have g := tr.2.1 _ _ _ (hs.2.2 (s-1) (by omega) (by omega))
      rcases eq with rfl | rfl
      · exact gap (s-1) (by omega) g.2.1
      · exact gap (s-1) (by omega) g.2.2
    rcases openPair with ⟨_,hs⟩ | ⟨src,hs⟩
    · have hrt := hs.1
      exact (quiet r (start (.inl rfl) hs) (by omega) u).2 (hs.2.2 r (Nat.le_refl _) (by omega))
    have lo := start (.inr rfl) hs
    have rt := hs.1
    have eq := hs.2.1.symm.trans (current r lo (by omega))
    subst b
    have same := noLeak (d := r) tr fresh (fun i l h v =>
      ⟨(quiet i l (by omega) v).1,ih i (by omega) l (by omega) v⟩) src (Nat.le_refl _)
    exact (tr.2.2.1 _ _ _ edge).1 same.1.symm

/-- A stable incoming direction keeps the session alive but does not
publish its descriptor. Test the first deadline independently of R. -/
theorem missedReturn (tr : E.Transport T) (causal : E.Causal T)
    {u : Id} {H R : Nat} (time : s+T < H)
    (gap : ∀ r, r+1 = s → ¬ E.online r x)
    (fresh : ∀ t, t < s → E.online t x → E.addr t x ≠ E.addr s x)
    (incoming : E.Direction s (s+T) u x)
    (quiet : ∀ t, s ≤ t → t ≤ s+T → ∀ v, ¬ E.ChannelAt T t x v ∧ ¬ E.dial t x v)
    (due : E.bond (s+T) u x) (new : ¬ E.bond (s+T-1) u x) : ¬ E.Recovery R H := by
  have online : ∀ t, s ≤ t → t ≤ s+T → E.online t x :=
    fun t l h => (tr.2.1 _ _ _ (incoming t l h)).2.2
  have same : ∀ t, s ≤ t → t ≤ s+T → E.addr t x = E.addr s x := by
    intro t
    induction t with
    | zero => intro l _; rw [show s = 0 by omega]
    | succ t ih =>
      intro l h
      by_cases eq : s = t+1
      · rw [eq]
      · exact (tr.1 t x (online t (by omega) (by omega)) (online _ l h)).symm.trans
          (ih (by omega) (by omega))
  have iso := isolatedReturn tr causal gap fresh same quiet (s+T) (by omega) (Nat.le_refl _)
  have ne := (tr.2.1 _ _ _ (incoming s (Nat.le_refl _) (by omega))).1
  intro good
  have path := good.1 _ _ _ time due (.inr new)
  cases path with
  | here => exact ne rfl
  | next _ edge => exact iso _ (tr.2.2.1 _ _ _ edge).2.2.2

end Mesh.LegacyChannel.Trace

namespace Mesh.LegacyChannel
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
    ¬ broken (t+1) u v ∧ .close v ∉ acts t u ∧ .close u ∉ acts t v ∧
    (linked t u v ∨ ∃ s i a,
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
    obtain ⟨a,b,c,d,e,g⟩ := (E.next t u v).1 h
    have rev := (E.next t v u).2
    refine ⟨?_,a,b,rev ⟨b,a,fun f => c ((E.breaks _ _ _).2 f),e,d,?_⟩⟩
    · rcases g with old | ⟨s,i,z,⟨act,fin⟩ | ⟨act,fin⟩⟩
      · exact (ih u v old).1
      · have hs := E.handshake act fin
        exact (E.directs _ _ _ (hs.2.2 _ (Nat.le_of_lt hs.1) (Nat.le_refl _))).1
      · have hs := E.handshake act fin
        exact (E.directs _ _ _ (hs.2.2 _ (Nat.le_of_lt hs.1) (Nat.le_refl _))).1.symm
    · rcases g with old | ⟨s,i,z,pair⟩
      · exact .inl (ih u v old).2.2.2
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
    rcases ((E.next t u v).1 edge).2.2.2.2.2 with prev | ⟨s,i,a,⟨act,fin⟩ | ⟨act,fin⟩⟩
    · exact .inl ⟨t,rfl,prev⟩
    · exact .inr ⟨s,a,.inl ⟨E.provenance s u (v,a) (.inr
        ⟨_,List.mem_iff_getElem?.mpr ⟨i,act⟩,List.mem_singleton_self _⟩),E.handshake act fin⟩⟩
    · exact .inr ⟨s,a,.inr ⟨E.provenance s v (u,a) (.inr
        ⟨_,List.mem_iff_getElem?.mpr ⟨i,act⟩,List.mem_singleton_self _⟩),E.handshake act fin⟩⟩

end Run
end Mesh.LegacyChannel
namespace Mesh.LegacyChannel.Run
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
end Mesh.LegacyChannel.Run

/-! Unit-delay transport for the synchronous realization of arbitrary machines.
Index packets before projecting to notices, even for repeated identical sends. -/
namespace Mesh.LegacyChannel.Slots
noncomputable section
open Classical
variable {I A : Type}

private theorem reduceList {α : Type} (l : List α) :
    ∃ r : List α, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨r,n,h⟩ := ih
    by_cases ha : a ∈ r
    · refine ⟨r,n,fun x => ?_⟩
      rw [List.mem_cons, ← h]
      exact ⟨Or.inr,fun g => g.elim (fun e => e.symm ▸ ha) id⟩
    · exact ⟨a::r,List.nodup_cons.mpr ⟨ha,n⟩,by simp [h]⟩

abbrev Packet (I A : Type) := I × Nat × Bool × Frame I A
structure Batch (I A : Type) where
  nodes : List I
  all : ∀ u, u ∈ nodes
  out : I → List (Act I A)
  through : I → I → Bool → Prop

namespace Batch
variable (B : Batch I A)

def one (v u : I) (i : Nat) : List (Packet I A) :=
  match (B.out u)[i]? with
  | some (.send w b f) => if w = v ∧ B.through u v b then [(u,i,b,f)] else []
  | _ => []

def raw (v : I) := B.nodes.flatMap fun u =>
  (List.range (B.out u).length).flatMap (B.one v u)
def packets (v : I) := (reduceList (B.raw v)).choose

theorem spec (v u : I) (i : Nat) (b : Bool) (f : Frame I A) :
    (u,i,b,f) ∈ B.packets v ↔ (B.out u)[i]? = some (.send v b f) ∧ B.through u v b := by
  unfold packets
  rw [(reduceList (B.raw v)).choose_spec.2]
  constructor
  · intro h
    obtain ⟨w,_,mid⟩ := List.mem_flatMap.mp h
    clear h
    obtain ⟨k,_,h⟩ := List.mem_flatMap.mp mid
    unfold one at h
    split at h
    · split at h
      · rename_i z c g act ok
        obtain ⟨rfl,ok⟩ := ok
        cases List.mem_singleton.mp h
        exact ⟨act,ok⟩
      · contradiction
    · contradiction
  · rintro ⟨act,ok⟩
    exact List.mem_flatMap.mpr ⟨u,B.all _,List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp act).choose,by simp [one,act,ok]⟩⟩

def mail (v : I) := (B.packets v).map fun p => Notice.receive p.1 p.2.2.1 p.2.2.2

def slot (u : I) (i : Nat) : Option Nat :=
  if h : ∃ j v b f, (B.packets v)[j]? = some (u,i,b,f) then some h.choose else none

theorem indexed (u : I) (i j : Nat) : B.slot u i = some j ↔
    ∃ v b f, (B.packets v)[j]? = some (u,i,b,f) := by
  unfold slot
  split
  · rename_i h
    constructor
    · intro e; cases e; exact h.choose_spec
    · rintro ⟨v,b,f,g⟩
      obtain ⟨w,c,r,k⟩ := h.choose_spec
      have a := ((B.spec _ _ _ _ _).mp (List.mem_of_getElem? g)).1
      have d := ((B.spec _ _ _ _ _).mp (List.mem_of_getElem? k)).1
      rw [a] at d; cases d
      exact congrArg some ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp k).choose
        (reduceList (B.raw _)).choose_spec.1).mp (k.trans g.symm))
  · rename_i h
    exact ⟨by simp,fun g => (h ⟨j,g⟩).elim⟩

theorem incoming (v : I) (j : Nat) (u : I) (b : Bool) (f : Frame I A) :
    (B.mail v)[j]? = some (.receive u b f) ↔
    ∃ i, (B.out u)[i]? = some (.send v b f) ∧ B.slot u i = some j := by
  unfold mail
  rw [List.getElem?_map]
  constructor
  · intro h
    cases e : (B.packets v)[j]? with
    | none => simp [e] at h
    | some p =>
      obtain ⟨w,i,c,g⟩ := p
      rw [e] at h; cases h
      exact ⟨i,((B.spec _ _ _ _ _).mp (List.mem_of_getElem? e)).1,
        (B.indexed _ _ _).mpr ⟨_,_,_,e⟩⟩
  · rintro ⟨i,act,s⟩
    obtain ⟨w,c,g,k⟩ := (B.indexed _ _ _).mp s
    have a := ((B.spec _ _ _ _ _).mp (List.mem_of_getElem? k)).1
    rw [act] at a; cases a
    rw [k]; rfl

theorem guaranteed {u v : I} {i : Nat} {b : Bool} {f : Frame I A}
    (a : (B.out u)[i]? = some (.send v b f)) (ok : B.through u v b) :
    ∃ j, B.slot u i = some j := by
  obtain ⟨j,g⟩ := List.mem_iff_getElem?.mp ((B.spec _ _ _ _ _).mpr ⟨a,ok⟩)
  exact ⟨j,(B.indexed _ _ _).mpr ⟨_,_,_,g⟩⟩

theorem inject {u w v : I} {i k j : Nat} {b c : Bool} {f g : Frame I A}
    (a : (B.out u)[i]? = some (.send v b f)) (d : (B.out w)[k]? = some (.send v c g))
    (s : B.slot u i = some j) (t : B.slot w k = some j) : u = w ∧ i = k := by
  obtain ⟨x,y,z,h⟩ := (B.indexed _ _ _).mp s
  obtain ⟨x',y',z',h'⟩ := (B.indexed _ _ _).mp t
  have p := ((B.spec _ _ _ _ _).mp (List.mem_of_getElem? h)).1
  have q := ((B.spec _ _ _ _ _).mp (List.mem_of_getElem? h')).1
  rw [a] at p; cases p
  rw [d] at q; cases q
  rw [h] at h'; cases h'; exact ⟨rfl,rfl⟩
theorem repeated {u v : I} {b : Bool} {f : Frame I A}
    (a : (B.out u)[0]? = some (.send v b f)) (d : (B.out u)[1]? = some (.send v b f))
    (ok : B.through u v b) : ∃ j k : Nat, j ≠ k ∧
      (B.mail v)[j]? = some (.receive u b f) ∧ (B.mail v)[k]? = some (.receive u b f) := by
  obtain ⟨j,s⟩ := B.guaranteed a ok
  obtain ⟨k,t⟩ := B.guaranteed d ok
  refine ⟨j,k,?_,(B.incoming _ _ _ _ _).mpr ⟨_,a,s⟩,(B.incoming _ _ _ _ _).mpr ⟨_,d,t⟩⟩
  intro e; subst k
  exact Nat.zero_ne_one (B.inject a d s t).2
end Batch
end
end Mesh.LegacyChannel.Slots

/-! Parent: realization of a single break at introduction maturity, for every machine.
Finite, always-online synchronous scheduler; no choice of inputs based on actions. -/
namespace Mesh.LegacyChannel.Sync
noncomputable section
open Classical
variable {I M : Type} {T : Nat}
structure Plan (I : Type) (T : Nat) where
  nodes : List I
  all : ∀ u, u ∈ nodes
  role : I → Bool
  intro : Nat → I → I → Prop
  distinct : ∀ s u v, intro s u v → u ≠ v
  dial : Nat → I → I → Prop
  proper : ∀ t u v, dial t u v → u ≠ v
  broken : Nat → I → I → Prop
  sym : ∀ t u v, broken t u v ↔ broken t v u

abbrev Tape (I : Type) := Nat → I → Nat → Bool
structure State (I M : Type) where
  mem : I → M
  link : I → I → Prop
  inbox : I → List (Notice I Unit)

variable (D : Plan I T) (P : Machine I Unit M) (ω : Tape I)
def base : Trace I Unit := ⟨fun _ _ => True, fun _ _ => (), D.intro, D.dial,
  fun _ _ _ => False, fun _ _ _ => False⟩
def chan (t : Nat) (u v : I) := (base D).ChannelAt T t u v
def suffixN (t : Nat) (l : I → I → Prop) (u : I) :=
  ((D.nodes.filter fun v => decide (chan D t u v)).map fun v => Notice.external (v,())) ++
  ((D.nodes.filter fun v => decide (l u v)).map fun v => Notice.ordinary (v,()))
def view (t : Nat) (x : State I M) (u : I) := x.inbox u ++ suffixN D t x.link u
def step (t : Nat) (x : State I M) (u : I) := P.step (x.mem u) (u,()) (view D t x u) (ω t u)
def finish (t : Nat) (x : State I M) (u : I) (i : Nat) :=
  if ∃ v, ((step D P ω t x u).2)[i]? = some (.call (v,())) ∧
    (base D).Direction t (t+1) u v ∧ P.accepts (step D P ω t x v).1 u
  then some (t+1) else none
def launch (t : Nat) (x : State I M) (u v : I) :=
  ∃ i, ((step D P ω t x u).2)[i]? = some (.call (v,())) ∧ finish D P ω t x u i = some (t+1)
def edge (t : Nat) (x : State I M) (u v : I) :=
  ¬ D.broken (t+1) u v ∧ .close v ∉ (step D P ω t x u).2 ∧ .close u ∉ (step D P ω t x v).2 ∧
    (x.link u v ∨ launch D P ω t x u v ∨ launch D P ω t x v u)
def batch (t : Nat) (x : State I M) : Slots.Batch I Unit :=
  ⟨D.nodes,D.all,fun u => (step D P ω t x u).2,fun u v b =>
    (if b then chan D t u v else x.link u v) ∧
    (if b then chan D (t+1) u v else edge D P ω t x u v)⟩
def state : Nat → State I M
  | 0 => ⟨fun u => P.init u (D.role u),fun _ _ => False,fun _ => []⟩
  | t+1 => let x := state t
           ⟨fun u => (step D P ω t x u).1,edge D P ω t x,(batch D P ω t x).mail⟩
def B (t : Nat) := batch D P ω t (state D P ω t)
def obs (t : Nat) := view D t (state D P ω t)
def arrive (u : I) (s i : Nat) := ((B D P ω s).slot u i).map fun j => (s+1,j)
def raw : Trace I Unit := {base D with linked := fun t => (state D P ω t).link}
def trace : Trace I Unit := {raw D P ω with bond := (raw D P ω).Obl T}

theorem arr (u : I) (s i t j : Nat) : arrive D P ω u s i = some (t,j) ↔
    s+1 = t ∧ (B D P ω s).slot u i = some j := by
  unfold arrive
  cases (B D P ω s).slot u i <;> simp

theorem slotObs (t j : Nat) (u v : I) (b : Bool) (f : Frame I Unit) :
    (obs D P ω t v)[j]? = some (.receive u b f) ↔
    ∃ s i, ((B D P ω s).out u)[i]? = some (.send v b f) ∧ arrive D P ω u s i = some (t,j) := by
  have same : (obs D P ω t v)[j]? = some (.receive u b f) ↔
      ((state D P ω t).inbox v)[j]? = some (.receive u b f) := by
    unfold obs view
    by_cases h : j < ((state D P ω t).inbox v).length
    · rw [List.getElem?_append_left h]
    rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (Nat.le_of_not_gt h)]
    constructor
    · intro a; have m := List.mem_of_getElem? a; simp [suffixN] at m
    · simp
  rw [same]
  simp only [arr]
  cases t with
  | zero => simp [state]
  | succ t =>
    change ((B D P ω t).mail v)[j]? = _ ↔ _
    rw [Slots.Batch.incoming]
    constructor
    · rintro ⟨i,a,h⟩; exact ⟨t,i,a,rfl,h⟩
    · rintro ⟨s,i,a,e,h⟩; cases Nat.succ.inj e; exact ⟨i,a,h⟩

theorem neighbours (t : Nat) (u : I) : ∀ n ∈ (state D P ω t).inbox u,
    ∃ v b f, n = .receive v b f := by
  cases t with
  | zero => simp [state]
  | succ t =>
    intro n h
    obtain ⟨⟨v,i,b,f⟩,_,rfl⟩ := List.mem_map.mp (show n ∈ (B D P ω t).mail u from h)
    exact ⟨v,b,f,rfl⟩

theorem doneAt (u : I) (s i d : Nat) (h : finish D P ω s (state D P ω s) u i = some d) :
    s+1 = d ∧ ∃ v, ((B D P ω s).out u)[i]? = some (.call (v,())) ∧
      (base D).Direction s (s+1) u v ∧ P.accepts ((state D P ω (s+1)).mem v) u := by
  unfold finish at h
  split at h
  · cases h; exact ⟨rfl,by assumption⟩
  · contradiction

def run : Run P 1 T where
  toTrace := trace D P ω
  pos := by decide
  stable := by intros; rfl
  directs := fun t u v h => ⟨D.proper t u v h,trivial,trivial⟩
  channels := by
    rintro t u v ⟨s,_,_,h|h⟩
    · exact ⟨D.distinct _ _ _ h,trivial,trivial⟩
    · exact ⟨(D.distinct _ _ _ h).symm,trivial,trivial⟩
  bonds := by
    intro t u v
    change (raw D P ω).Obl T t u v ↔ (trace D P ω).Obl T t u v
    constructor <;> intro h <;> induction h <;>
      first | exact .self (by assumption) | exact .meet (by assumption) | exact .back (by assumption)
            | exact .keep (by assumption) (by assumption) (by assumption)
            | exact .symm (by assumption) | exact .trans (by assumption) (by assumption)
  capable := D.role
  bits := ω
  mem t := (state D P ω t).mem
  obs := obs D P ω
  acts t := (B D P ω t).out
  start := by intros; rfl
  runs := by intros; rfl
  sleeps := fun _ _ h => (h trivial).elim
  broken := D.broken
  breaks := D.sym
  finish u s := finish D P ω s (state D P ω s) u
  sound := by
    intro u s i d h
    obtain ⟨rfl,v,a,g,c⟩ := doneAt D P ω u s i d h
    exact ⟨v,(),a,⟨by omega,rfl,g⟩,(Nat.le_refl _),c⟩
  opens := by
    intro u s i v a act _ dir acc
    exact ⟨s+1,ite_eq_left ⟨v,act,dir,acc (s+1) (by omega) (Nat.le_refl _)⟩⟩
  initial := fun _ _ h => h
  next := by
    intro t u v
    constructor
    · rintro ⟨a,b,c,h⟩
      refine ⟨trivial,trivial,a,b,c,?_⟩
      rcases h with old | ⟨i,g,f⟩ | ⟨i,g,f⟩
      · exact .inl old
      · exact .inr ⟨t,i,(),.inl ⟨g,f⟩⟩
      · exact .inr ⟨t,i,(),.inr ⟨g,f⟩⟩
    · rintro ⟨_,_,a,b,c,h⟩
      refine ⟨a,b,c,?_⟩
      rcases h with old | ⟨s,i,z,⟨g,f⟩ | ⟨g,f⟩⟩
      · exact .inl old
      · cases Nat.succ.inj (doneAt D P ω u s i _ f).1; exact .inr (.inl ⟨i,g,f⟩)
      · cases Nat.succ.inj (doneAt D P ω v s i _ f).1; exact .inr (.inr ⟨i,g,f⟩)
  external := by
    intro t u v a
    have no : Notice.external (v,a) ∉ (state D P ω t).inbox u := by
      intro h; obtain ⟨_,_,_,e⟩ := neighbours D P ω t u _ h; contradiction
    cases a
    simp [obs,view,no,suffixN,D.all,trace,raw,base]
    <;> exact Iff.rfl
  ordinary := by
    intro t u v a
    have no : Notice.ordinary (v,a) ∉ (state D P ω t).inbox u := by
      intro h; obtain ⟨_,_,_,e⟩ := neighbours D P ω t u _ h; contradiction
    cases a
    simp [obs,view,no,suffixN,D.all,trace,raw,base]
  arrival := arrive D P ω
  receive := fun t v j u => slotObs D P ω t j u v
  arrives := by
    intro u s i t j h
    obtain ⟨rfl,slot⟩ := (arr D P ω _ _ _ _ _).mp h
    obtain ⟨v,b,f,k⟩ := ((B D P ω s).indexed _ _ _).mp slot
    obtain ⟨act,g⟩ := ((B D P ω s).spec _ _ _ _ _).mp (List.mem_of_getElem? k)
    refine ⟨v,b,f,act,by omega,(Nat.le_refl _),?_,(slotObs D P ω _ _ _ _ _ _).mpr ⟨s,i,act,h⟩⟩
    intro r lo hi
    rcases (show r = s ∨ r = s+1 by omega) with rfl | rfl
    · exact g.1
    · exact g.2
  unique := by
    intro u s i r k t j v b f a d h l
    obtain ⟨rfl,p⟩ := (arr D P ω _ _ _ _ _).mp h
    obtain ⟨e,q⟩ := (arr D P ω _ _ _ _ _).mp l
    cases Nat.succ.inj e
    exact ⟨rfl,((B D P ω _).inject a d p q).2⟩
  delivers := by
    intro u s i v b f a g
    obtain ⟨j,h⟩ := (B D P ω s).guaranteed a ⟨g s (Nat.le_refl _) (by omega),g (s+1) (by omega) (Nat.le_refl _)⟩
    exact ⟨s+1,j,(arr D P ω _ _ _ _ _).mpr ⟨rfl,h⟩⟩
end
end Mesh.LegacyChannel.Sync

namespace Mesh.LegacyChannel.Block
open Sync Run
noncomputable section
variable {M : Type}
def plan (T : Nat) : Plan Bool T where
  nodes := [false,true]
  all := by intro u; cases u <;> simp
  role _ := true
  intro s u v := s = 0 ∧ u = false ∧ v = true
  distinct := by rintro _ _ _ ⟨_,rfl,rfl⟩; decide
  dial _ u v := u ≠ v
  proper := fun _ _ _ h => h
  broken t u v := t = T ∧ u ≠ v
  sym := by intros; simp [ne_comm]

variable (P : Machine Bool Unit M) (ω : Tape Bool) (T : Nat)
local notation "E" => Sync.run (plan T) P ω

theorem prior {t : Nat} {x y : Bool} (h : (E).bond t x y) : x = y ∨ T ≤ t := by
  have g := ((E).bonds _ _ _).mp h
  clear h
  induction g with
  | self => exact .inl rfl
  | meet | back => right; omega
  | symm _ ih => exact ih.imp Eq.symm id
  | keep _ _ _ ih => exact ih.imp id (by omega)
  | trans _ _ i j =>
    rcases i with rfl | a
    · exact j
    · exact .inr a

theorem absent (u v : Bool) : ¬ (E).linked T u v := by
  intro g
  have ne := ((E).transport.2.2.1 _ _ _ g).1
  cases T with
  | zero => exact (Sync.run (plan 0) P ω).initial u v g
  | succ t => exact (((Sync.run (plan (t+1)) P ω).next t u v).mp g).2.2.1 ⟨rfl,ne⟩

theorem onset : (E).bond T false true ∧ (T = 0 ∨ ¬ (E).bond (T-1) false true) := by
  constructor
  · have g := (E).transport.2.2.2.2 0 false true ⟨rfl,rfl,rfl⟩
    rwa [Nat.zero_add] at g
  · by_cases z : T = 0
    · exact .inl z
    right; intro h
    rcases prior P ω T h with e|a
    · contradiction
    · omega

theorem failed (R H : Nat) (long : T < H) : ¬ (E).toTrace.Recovery R H := by
  intro h
  have on := onset P ω T
  have p := h.1 T false true long on.1 on.2
  cases p with
  | next _ l => exact absent P ω T _ _ l

theorem few : (E).FewChanges 2 := by
  intro t v
  refine (AtMost.of_list [(0,Change.contact (!v)),(T-1,Change.broken (!v))]).mono ?_
  rintro ⟨s,c⟩ ⟨_,_,h⟩
  cases c with
  | off u => exact (h.2.1 trivial).elim
  | on u => exact (h.1 trivial).elim
  | broken u =>
    obtain ⟨a,b⟩ := (show s+1 = T ∧ v ≠ u from h.2.2.2)
    have e : s = T-1 := by omega
    cases u <;> cases v <;> simp_all
  | contact u =>
    change (s = 0 ∧ v = false ∧ u = true) ∨ (s = 0 ∧ u = false ∧ v = true) at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp

theorem singleton {p : Bool → Bool → Prop} (empty : ∀ x y, ¬ p x y) (x : Bool) :
    AtMost 1 (Path p x) := by
  refine (AtMost.of_list [x]).mono ?_
  intro y h
  cases h with
  | here => simp
  | next _ a => exact (empty _ _ a).elim

theorem scope (n : Nat) (hn : 1 < n) (q : Nat → Nat) : (E).Admissible 2 n 1 0 100 q := by
  refine ⟨few P ω T,?_,?_,?_,fun _ _ _ _ _ _ => ⟨trivial,trivial⟩,?_,?_,?_,?_,?_⟩
  · intro t v _ m _
    refine ((AtMost.of_list ([] : List Bool)).mono ?_).weaken (Nat.zero_le _)
    exact fun u h => (h.2 h.1.1.symm).elim
  · intro t v m _ h
    rw [Nat.one_mul]
    exact h.mono (fun _ g => ⟨g,rfl⟩)
  · intro t v A B _ _ dis _
    refine ((AtMost.of_list ([] : List (Bool × Bool))).mono ?_).weaken (Nat.zero_le _)
    rintro ⟨x,y⟩ ⟨a,b,g⟩
    have ne : x ≠ y := by intro e; subst y; exact dis x a b
    exact (g (.inl (fun _ _ _ => ne))).elim
  · intro t x
    exact ⟨1,hn,singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · intro s u v _ t x y a _ _ _ b _
    obtain ⟨rfl,rfl,rfl⟩ := (show s = 0 ∧ u = false ∧ v = true from a.1)
    obtain ⟨rfl,rfl,rfl⟩ := (show t = 0 ∧ x = false ∧ y = true from b.1)
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · intro s _ _ _ _ _ _ x y z _ _ _
    have self (w : Bool) := ((E).bonds s w w).mpr (.self trivial)
    cases x <;> cases y <;> cases z <;> simp [self]
  · intro t x
    exact ⟨1,hn,singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · exact fun _ _ _ _ h => (h (fun _ _ _ => trivial)).elim
end
end Mesh.LegacyChannel.Block

namespace Mesh.LegacyChannel.Flood
variable {I : Type}
abbrev Memory (I : Type) := List (Desc I Unit)
def learn (m : Memory I) (self : Desc I Unit) (es : List (Notice I Unit)) :=
  self :: (m ++ es.flatMap Notice.refs)
def share (l : Memory I) : Notice I Unit → List (Act I Unit)
  | .external p => [.send p.1 true ⟨l,[]⟩]
  | .ordinary p => [.send p.1 false ⟨l,[]⟩]
  | .receive _ _ _ => []

theorem output (l : Memory I) (es : List (Notice I Unit)) (p : Desc I Unit)
    (a : Act I Unit) (ha : a ∈ l.map Act.call ++ es.flatMap (share l)) (h : p ∈ a.refs) : p ∈ l := by
  rcases List.mem_append.mp ha with c|s
  · obtain ⟨q,g,rfl⟩ := List.mem_map.mp c
    cases List.mem_singleton.mp h; exact g
  obtain ⟨e,_,g⟩ := List.mem_flatMap.mp s
  cases e <;> simp [share] at g <;> subst a <;> exact h

def agent : Machine I Unit (Memory I) where
  init _ _ := []
  held := id
  accepts _ _ := True
  step m self es _ :=
    let l := learn m self es
    (l,l.map Act.call ++ es.flatMap (share l))
  empty _ _ := rfl
  localRefs := by
    intro m self es _ p h
    have g : p ∈ learn m self es := by
      rcases h with a|⟨a,b,c⟩
      · exact a
      · exact output _ _ _ a b c
    simp only [learn,List.mem_cons,List.mem_append,List.mem_flatMap] at g
    exact g.elim (fun a => .inr (.inl a)) (fun b => b.imp_right Or.inr)

variable {Δ T : Nat} (F : Run (agent (I:=I)) Δ T)
theorem active {t : Nat} {u : I} (onl : F.online t u) :
    F.mem (t+1) u = learn (F.mem t u) (u,()) (F.obs t u) ∧
    F.acts t u = (F.mem (t+1) u).map Act.call ++ (F.obs t u).flatMap (share (F.mem (t+1) u)) := by
  have g := F.runs t u onl
  have a : F.mem (t+1) u = learn (F.mem t u) (u,()) (F.obs t u) := congrArg Prod.fst g
  exact ⟨a,by rw [a]; exact congrArg Prod.snd g⟩

theorem noClose (t : Nat) (u v : I) : .close v ∉ F.acts t u := by
  by_cases onl : F.online t u
  · rw [(active F onl).2]
    intro h
    rcases List.mem_append.mp h with a|a
    · simp at a
    obtain ⟨e,_,g⟩ := List.mem_flatMap.mp a
    cases e <;> simp [share] at g
  · rw [(F.sleeps _ _ onl).2.1]; simp

theorem ready {s : Nat} {u v : I} (known : (v,()) ∈ F.mem (s+1) u)
    (dir : F.toTrace.Direction s (s+Δ) u v) :
    ∃ i d, (F.acts s u)[i]? = some (.call (v,())) ∧ F.finish u s i = some d ∧ s < d ∧ d ≤ s+Δ := by
  have onl := (F.directs _ _ _ (dir s (Nat.le_refl _) (by omega))).2.1
  have c : .call (v,()) ∈ F.acts s u := by
    rw [(active F onl).2]; exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,known,rfl⟩))
  obtain ⟨i,a⟩ := List.mem_iff_getElem?.mp c
  obtain ⟨d,h⟩ := F.opens _ _ _ _ _ a rfl dir (fun _ _ _ => trivial)
  obtain ⟨_,_,_,g,b,_⟩ := F.sound _ _ _ _ h
  exact ⟨i,d,a,h,g.1,b⟩

theorem one {s : Nat} {u v : I} (unit : Δ = 1) (ch : F.toTrace.ChannelAt T s u v)
    (dir : F.toTrace.Direction s (s+1) u v) :
    (∃ i, (F.acts s u)[i]? = some (.call (v,())) ∧ F.finish u s i = some (s+1)) ∧
    (F.linked (s+1) u v ↔ ¬ F.broken (s+1) u v) := by
  subst Δ
  have onl := (F.channels _ _ _ ch).2.1
  have known : (v,()) ∈ F.mem (s+1) u := by
    rw [(active F onl).1]
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(F.external _ _ _ _).mpr ⟨ch,rfl⟩,List.mem_singleton_self _⟩))))
  obtain ⟨i,d,a,h,l,b⟩ := ready F known dir
  have eq : d = s+1 := by omega
  subst d
  have z := (F.directs _ _ _ (dir (s+1) (by omega) (Nat.le_refl _))).2
  refine ⟨⟨i,a,h⟩,fun g => ((F.next _ _ _).mp g).2.2.1,fun ok => ?_⟩
  exact (F.next _ _ _).mpr ⟨z.1,z.2,ok,noClose F _ _ _,noClose F _ _ _,.inr ⟨s,i,(),.inl ⟨a,h⟩⟩⟩

open Sync
noncomputable section
variable (ω : Tape Bool) (m : Nat)
local notation "X" => Sync.run (Block.plan (m+2)) agent ω

theorem genuine : (X).linked (m+1) false true ∧ (X).broken (m+2) false true ∧
    (∃ i, ((X).acts (m+1) false)[i]? = some (.call (true,())) ∧
      (X).finish false (m+1) i = some (m+2)) ∧ ¬ (X).linked (m+2) false true := by
  have ch (s : Nat) (b : s ≤ m+2) : (X).toTrace.ChannelAt (m+2) s false true :=
    ⟨0,Nat.zero_le _,by omega,.inl ⟨rfl,rfl,rfl⟩⟩
  have r (s : Nat) (b : s ≤ m+2) := one (X) rfl (ch s b) (fun _ _ _ => Bool.false_ne_true)
  exact ⟨(r m (by omega)).2.mpr (fun h => (show m+1 ≠ m+2 by omega) h.1),
    ⟨rfl,Bool.false_ne_true⟩,(r (m+1) (by omega)).1,Block.absent _ _ _ _ _⟩
end
end Mesh.LegacyChannel.Flood

namespace Mesh.LegacyChannel.Block
open Sync

/-- The strict bound on mixed groups already excludes n₀ ≤ 1 even offline. -/
theorem threshold {I M : Type} {P : Machine I Unit M} {Δ T n : Nat}
    (F : Run P Δ T) (x : I) (j : F.JoinWindow n) : 1 < n := by
  obtain ⟨k,b,h⟩ := j.1 0 x
  have a : 1 ≤ k := h [x] (by simp) (by intro y hy; cases List.mem_singleton.mp hy; exact .here _)
  omega

/-- A fixed plan before machine and bits. H = m+1, Δ = 1. -/
theorem allTapes (m n : Nat) (hn : 1 < n) :
    ∃ D : Plan Bool (m*1), ∀ (M : Type) (P : Machine Bool Unit M) (q : Nat → Nat) (ω : Tape Bool),
      let F := Sync.run D P ω
      F.bits = ω ∧ F.Admissible 2 n 1 0 100 q ∧
      ∀ (r : Nat) (S L : Nat → Nat), ¬ F.toTrace.Success (r*1) (m+1) S L := by
  rw [Nat.mul_one]
  exact ⟨plan m, fun _ P q ω => ⟨rfl,scope P ω m n hn q,
    fun r _ _ h => failed P ω m (r*1) (m+1) (by omega) h.1⟩⟩

/-- Regression: the only loss is charged even under the link-dependent filter;
the external channel survives at expiry but no ordinary path does. -/
theorem expiry (ω : Tape Bool) (q : Nat → Nat) :
    let F := Sync.run (plan 2) Flood.agent ω
    F.Admissible 2 3 1 0 100 q ∧ F.Near 1 false (.broken true) ∧
    F.toTrace.ChannelAt 2 2 false true ∧ F.bond 2 false true ∧ ¬ F.bond 1 false true ∧
    ¬ Path (F.linked 2) false true ∧ ¬ F.toTrace.Recovery 10 3 := by
  obtain ⟨l,b,_,_⟩ := Flood.genuine ω 0
  have g := onset Flood.agent ω 2
  refine ⟨scope _ _ _ _ (by decide) _,⟨l,trivial,trivial,b⟩,
    ⟨0,by decide,by decide,.inl ⟨rfl,rfl,rfl⟩⟩,g.1,g.2.resolve_left (by decide),?_,
    failed _ _ _ _ _ (by decide)⟩
  intro p
  cases p with
  | next _ h => exact absent Flood.agent ω 2 _ _ h
end Mesh.LegacyChannel.Block

/-! Parent: can fixed breaks veto every finish without using the loss budget? -/
namespace Mesh.LegacyChannel.Veto
open Sync Run
noncomputable section
variable {M : Type}
def plan (T : Nat) : Plan Bool T := { Block.plan T with
  broken := fun _ u v => u ≠ v
  sym := by intros; exact ne_comm }

variable (P : Machine Bool Unit M) (ω : Tape Bool) (T : Nat)
local notation "E" => Sync.run (plan T) P ω

theorem noneLinked (t : Nat) (u v : Bool) : ¬ (E).linked t u v := by
  intro h
  have ne := ((E).transport.2.2.1 _ _ _ h).1
  cases t with
  | zero => exact (E).initial _ _ h
  | succ t => exact (((E).next t u v).mp h).2.2.1 ne

theorem few : (E).FewChanges 1 := by
  intro t v
  refine (AtMost.of_list [(0,Change.contact (!v))]).mono ?_
  rintro ⟨s,c⟩ ⟨_,_,h⟩
  cases c with
  | off u => exact (h.2.1 trivial).elim
  | on u => exact (h.1 trivial).elim
  | broken u => exact (noneLinked P ω T s v u h.1).elim
  | contact u =>
    change (s = 0 ∧ v = false ∧ u = true) ∨ (s = 0 ∧ u = false ∧ v = true) at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp

theorem scope (n : Nat) (hn : 1 < n) (q : Nat → Nat) : (E).Admissible 1 n 1 0 100 q := by
  refine ⟨few P ω T,?_,?_,?_,fun _ _ _ _ _ _ => ⟨trivial,trivial⟩,?_,?_,?_,?_,?_⟩
  · intro t v _ m _
    refine ((AtMost.of_list ([] : List Bool)).mono ?_).weaken (Nat.zero_le _)
    exact fun u h => (h.2 h.1.1.symm).elim
  · intro t v m _ h
    rw [Nat.one_mul]
    exact h.mono (fun _ g => ⟨g,rfl⟩)
  · intro t v A B _ _ dis _
    refine ((AtMost.of_list ([] : List (Bool × Bool))).mono ?_).weaken (Nat.zero_le _)
    rintro ⟨x,y⟩ ⟨a,b,g⟩
    have ne : x ≠ y := by intro e; subst y; exact dis x a b
    exact (g (.inl (fun _ _ _ => ne))).elim
  · intro t x
    exact ⟨1,hn,Block.singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · intro s u v _ t x y a _ _ _ b _
    obtain ⟨rfl,rfl,rfl⟩ := (show s = 0 ∧ u = false ∧ v = true from a.1)
    obtain ⟨rfl,rfl,rfl⟩ := (show t = 0 ∧ x = false ∧ y = true from b.1)
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · intro s _ _ _ _ _ _ x y z _ _ _
    have self (w : Bool) := ((E).bonds s w w).mpr (.self trivial)
    cases x <;> cases y <;> cases z <;> simp [self]
  · intro t x
    exact ⟨1,hn,Block.singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · exact fun _ _ _ _ h => (h (fun _ _ _ => trivial)).elim
local notation "X" => Sync.run (plan T) Flood.agent ω

theorem freeRetry (s : Nat) (hs : s ≤ T) :
    (∃ i, ((X).acts s false)[i]? = some (.call (true,())) ∧
      (X).finish false s i = some (s+1)) ∧ (X).broken (s+1) false true ∧
    ¬ (X).linked (s+1) false true ∧ ¬ (X).Near s false (.broken true) := by
  have ch : (X).toTrace.ChannelAt T s false true :=
    ⟨0,Nat.zero_le _,by omega,.inl ⟨rfl,rfl,rfl⟩⟩
  exact ⟨(Flood.one (X) rfl ch (fun _ _ _ => Bool.false_ne_true)).1,Bool.false_ne_true,
    noneLinked _ _ _ _ _ _,fun h => noneLinked _ _ _ _ _ _ h.1⟩

/-- Alternative local event order only, not a second run. -/
def survives (old broken finished : Prop) := (old ∧ ¬ broken) ∨ finished

theorem replay (s : Nat) (hs : s ≤ T) :
    survives ((X).linked s false true) ((X).broken (s+1) false true)
      (∃ i, ((X).acts s false)[i]? = some (.call (true,())) ∧
        (X).finish false s i = some (s+1)) := .inr (freeRetry ω T s hs).1
end
end Mesh.LegacyChannel.Veto
