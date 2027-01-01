import MeshProtocol.ChannelSlots

/-! Parent: realization of a single break at introduction maturity, for every machine.
Finite, always-online synchronous scheduler; no choice of inputs based on actions. -/
namespace Mesh.Channel.Sync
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
  .close v ∉ (step D P ω t x u).2 ∧ .close u ∉ (step D P ω t x v).2 ∧
    ((x.link u v ∧ ¬ D.broken (t+1) u v) ∨ launch D P ω t x u v ∨ launch D P ω t x v u)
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
    · rintro ⟨a,b,h⟩
      refine ⟨trivial,trivial,a,b,?_⟩
      rcases h with old | ⟨i,g,f⟩ | ⟨i,g,f⟩
      · exact .inl old
      · exact .inr ⟨t,i,(),.inl ⟨g,f⟩⟩
      · exact .inr ⟨t,i,(),.inr ⟨g,f⟩⟩
    · rintro ⟨_,_,a,b,h⟩
      refine ⟨a,b,?_⟩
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
end Mesh.Channel.Sync
