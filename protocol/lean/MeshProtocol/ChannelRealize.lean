import MeshProtocol.ChannelReturn

/-! Concrete, deterministic witness protocol (not Flood). Calls every external
neighbour at every tick. Unit delay; no messages, breaks or closes. -/
namespace Mesh.Channel
noncomputable section
open Classical
variable {I A : Type}
namespace Trial

def calls : Notice I A → List (Act I A)
  | .external p => [.call p]
  | _ => []

def agent : Machine I A Unit where
  init _ _ := ()
  held _ := []
  accepts _ _ := True
  step _ _ es _ := ((),es.flatMap calls)
  empty _ _ := rfl
  localRefs := by
    rintro _ _ es _ p (h | ⟨a,h,ha⟩)
    · contradiction
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp h
    right; right; refine ⟨e,he,?_⟩
    cases e <;> simp [calls] at h
    subst a; exact ha

structure Plan (I A : Type) (T : Nat) extends Trace I A where
  nodes : List I
  all : ∀ i, i ∈ nodes
  role : I → Bool
  stable : ∀ t u, online t u → online (t+1) u → addr t u = addr (t+1) u
  directs : ∀ t u v, dial t u v → u ≠ v ∧ online t u ∧ online t v
  channels : ∀ t u v, toTrace.ChannelAt T t u v → u ≠ v ∧ online t u ∧ online t v
  initial : ∀ u v, ¬ linked 0 u v
  live : ∀ t u v, linked t u v → online t u ∧ online t v
  update : ∀ t u v, linked (t+1) u v ↔ online (t+1) u ∧ online (t+1) v ∧
    (linked t u v ∨ (toTrace.ChannelAt T t u v ∧ toTrace.Direction t (t+1) u v) ∨
      (toTrace.ChannelAt T t v u ∧ toTrace.Direction t (t+1) v u))

namespace Plan
variable {T : Nat} (D : Plan I A T)

def view (t : Nat) (u : I) :=
  ((D.nodes.filter fun v => decide (D.toTrace.ChannelAt T t u v)).map fun v =>
    Notice.external (v,D.addr t v)) ++
  ((D.nodes.filter fun v => decide (D.linked t u v)).map fun v =>
    Notice.ordinary (v,D.addr t v))

theorem ext (t : Nat) (u v : I) (a : A) :
    .external (v,a) ∈ D.view t u ↔ D.toTrace.ChannelAt T t u v ∧ D.addr t v = a := by
  simp [view,D.all]; exact ⟨by rintro ⟨_,h,rfl,g⟩; exact ⟨h,g⟩, fun h => ⟨_,h.1,rfl,h.2⟩⟩

theorem asleep (t : Nat) (u : I) (off : ¬ D.online t u) : D.view t u = [] := by
  have no (v : I) : ¬ D.toTrace.ChannelAt T t u v := fun h => off (D.channels _ _ _ h).2.1
  have nl (v : I) : ¬ D.linked t u v := fun h => off (D.live _ _ _ h).1
  simp [view,no,nl]

def out (t : Nat) (u : I) := (D.view t u).flatMap calls

theorem only {t : Nat} {u : I} {a : Act I A} (h : a ∈ D.out t u) :
    ∃ v, a = .call (v,D.addr t v) ∧ D.toTrace.ChannelAt T t u v := by
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp h
  cases e with
  | external p =>
    obtain ⟨v,b⟩ := p
    obtain ⟨c,rfl⟩ := (D.ext _ _ _ _).1 he
    exact ⟨v,List.mem_singleton.mp h,c⟩
  | _ => simp [calls] at h

def doneAt (u : I) (s i : Nat) := if ∃ v a, (D.out s u)[i]? = some (.call (v,a)) ∧
    D.toTrace.Direction s (s+1) u v then some (s+1) else none

theorem completed {u : I} {s i d : Nat} (h : D.doneAt u s i = some d) :
    d = s+1 ∧ ∃ v a, (D.out s u)[i]? = some (.call (v,a)) ∧ D.toTrace.Direction s d u v := by
  unfold doneAt at h
  split at h
  · cases h; exact ⟨rfl,by assumption⟩
  · contradiction

theorem launch (t : Nat) (u v : I) :
    (∃ s i a, (D.out s u)[i]? = some (.call (v,a)) ∧ D.doneAt u s i = some (t+1)) ↔
    D.toTrace.ChannelAt T t u v ∧ D.toTrace.Direction t (t+1) u v := by
  constructor
  · rintro ⟨s,i,a,h,f⟩
    obtain ⟨eq,w,b,g,dir⟩ := D.completed f
    cases Nat.succ.inj eq
    rw [h] at g; cases g
    obtain ⟨_,e,c⟩ := D.only (List.mem_of_getElem? h)
    cases e; exact ⟨c,dir⟩
  · rintro ⟨c,dir⟩
    have mem : Act.call (v,D.addr t v) ∈ D.out t u :=
      List.mem_flatMap.mpr ⟨_,(D.ext _ _ _ _).2 ⟨c,rfl⟩,by simp [calls]⟩
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨t,i,_,h,ite_eq_left ⟨v,_,h,dir⟩⟩

def trace : Trace I A := { D.toTrace with bond := D.toTrace.Obl T }

def run (ω : Nat → I → Nat → Bool) : Run (agent (I:=I) (A:=A)) 1 T where
  toTrace := D.trace
  pos := by decide
  stable := D.stable
  directs := D.directs
  channels := D.channels
  bonds := by
    intro t u v
    change D.toTrace.Obl T t u v ↔ D.trace.Obl T t u v
    constructor <;> intro h <;> induction h <;>
      first | exact .self (by assumption) | exact .meet (by assumption) | exact .back (by assumption)
            | exact .keep (by assumption) (by assumption) (by assumption)
            | exact .symm (by assumption) | exact .trans (by assumption) (by assumption)
  capable := D.role
  bits := ω
  mem _ _ := ()
  obs := D.view
  acts := D.out
  start _ := rfl
  runs _ _ _ := rfl
  sleeps := by
    intro t u off
    simp [out,D.asleep t u off]
  broken _ _ _ := False
  breaks _ _ _ := Iff.rfl
  finish := D.doneAt
  sound := by
    intro u s i d h
    obtain ⟨rfl,v,a,g,dir⟩ := D.completed h
    obtain ⟨_,e,_⟩ := D.only (List.mem_of_getElem? g)
    cases e
    exact ⟨_,_,g,⟨by omega,rfl,dir⟩,Nat.le_refl _,trivial⟩
  opens := fun _ s _ v a h _ dir _ => ⟨s+1,ite_eq_left ⟨v,a,h,dir⟩⟩
  initial := D.initial
  next := by
    intro t u v
    have nc (x y : I) : Act.close y ∉ D.out t x := by
      intro h; obtain ⟨_,e,_⟩ := D.only h; contradiction
    simp only [trace, D.update,nc,not_false_eq_true,and_true,true_and,exists_or,D.launch]
  external := D.ext
  ordinary := by intro t u v a; simp [view,trace,D.all]; exact ⟨by rintro ⟨_,h,rfl,g⟩; exact ⟨h,g⟩, fun h => ⟨_,h.1,rfl,h.2⟩⟩
  arrival _ _ _ := none
  receive := by
    intro t v j u b f
    simp only [reduceCtorEq,and_false,exists_false,iff_false]
    intro h
    have := List.mem_of_getElem? h
    simp [view] at this
  arrives := by intros; contradiction
  unique := by intros; contradiction
  delivers := by
    intro u s i v b f h
    obtain ⟨_,e,_⟩ := D.only (List.mem_of_getElem? h)
    contradiction
end Plan
end Trial
end
end Mesh.Channel
