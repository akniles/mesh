import MeshProtocol.ChannelRetry

/-! Parent: missed first onset despite full effective availability. Sync with a hole
is only a state generator. In the actual run all distinct pairs are dialable;
requests spanning T complete together at T+2, when a fresh retry also links. -/
namespace Mesh.Channel.Gap
noncomputable section
open Sync Flood Classical
variable (ω : Tape Bool) (T : Nat)
def seed : Plan Bool T := { Block.plan T with
  dial := fun t u v => u ≠ v ∧ t ≠ T
  proper := fun _ _ _ h => h.1 }
local notation "X" => Sync.run (seed T) agent ω

theorem restored {u v : Bool} (ne : u ≠ v) : (X).linked (T+2) u v := by
  have ch : (X).toTrace.ChannelAt T 0 u v := by
    refine ⟨0,by omega,by omega,?_⟩
    cases u <;> cases v <;> first | contradiction | exact .inl ⟨rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl⟩
  have kn : (v,()) ∈ (X).mem 1 u := by
    rw [(active (X) (t:=0) (u:=u) trivial).1]
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,((X).external _ _ _ _).mpr ⟨ch,rfl⟩,List.mem_singleton_self _⟩))))
  obtain ⟨i,d,a,h,l,b⟩ := ready (X) (retain (X) kn (show 1 ≤ T+1+1 by omega))
    (fun _ lo _ => ⟨ne,by omega⟩)
  have e : d = T+2 := by omega
  subst d
  exact ((X).next _ _ _).mpr ⟨trivial,trivial,noClose (X) _ _ _,noClose (X) _ _ _,
    .inr ⟨T+1,i,(),.inl ⟨a,h⟩⟩⟩

def late (u : Bool) (s i : Nat) :=
  if (s = T ∨ s+1 = T) ∧ ∃ v, ((X).acts s u)[i]? = some (.call (v,())) ∧ u ≠ v
  then some (T+2) else (X).finish u s i

theorem keep {u s i d} (h : (X).finish u s i = some d) : late ω T u s i = some d := by
  obtain ⟨_,_,_,g,_,_⟩ := (X).sound _ _ _ _ h
  unfold late
  split
  · rename_i a
    have b := (g.2.2 s (by omega) (by have := g.1; omega)).2
    have c := (g.2.2 (s+1) (by omega) (by have := g.1; omega)).2
    exact (a.1.elim b c).elim
  exact h

def full : Trace Bool Unit := {(X).toTrace with dial := fun _ u v => u ≠ v}

def run : Run (agent (I:=Bool)) 3 T where
  toTrace := full ω T
  pos := by decide
  stable := (X).stable
  directs := fun _ _ _ h => ⟨h,trivial,trivial⟩
  channels := (X).channels
  bonds := by
    intro t u v
    rw [show (full ω T).bond t u v = (X).bond t u v from rfl, (X).bonds]
    constructor <;> intro h <;> induction h with
    | self a => exact .self a
    | meet a => exact .meet a
    | back a => exact (a.1.choose_spec.2.2.1 trivial).elim
    | keep _ a b ih => exact .keep ih a b
    | symm _ ih => exact .symm ih
    | trans _ _ i j => exact .trans i j
  capable := (X).capable
  bits := ω
  mem := (X).mem
  obs := (X).obs
  acts := (X).acts
  start := (X).start
  runs := (X).runs
  sleeps := (X).sleeps
  broken := (X).broken
  breaks := (X).breaks
  finish := late ω T
  sound := by
    intro u s i d h
    unfold late at h
    split at h
    · rename_i a
      cases h
      obtain ⟨b,v,c,n⟩ := a
      exact ⟨v,(),c,⟨by omega,rfl,fun _ _ _ => n⟩,by omega,trivial⟩
    obtain ⟨v,a,c,g,b,_⟩ := (X).sound _ _ _ _ h
    exact ⟨v,a,c,⟨g.1,g.2.1,fun k l r => (g.2.2 k l r).1⟩,by omega,trivial⟩
  opens := by
    intro u s i v a act _ dir _
    cases a
    have ne : u ≠ v := dir s (by omega) (by omega)
    unfold late
    split
    · exact ⟨_,rfl⟩
    rename_i z
    have b : ¬ (s = T ∨ s+1 = T) := fun h => z ⟨h,v,act,ne⟩
    exact (X).opens _ _ _ _ _ act rfl (fun _ _ _ => ⟨ne,by omega⟩) (fun _ _ _ => trivial)
  initial := (X).initial
  next := by
    intro t u v
    constructor
    · intro h
      obtain ⟨a,b,c,d,e⟩ := ((X).next _ _ _).mp h
      refine ⟨a,b,c,d,?_⟩
      rcases e with old|⟨s,i,z,⟨g,f⟩|⟨g,f⟩⟩
      · exact .inl old
      · exact .inr ⟨s,i,z,.inl ⟨g,keep ω T f⟩⟩
      · exact .inr ⟨s,i,z,.inr ⟨g,keep ω T f⟩⟩
    · rintro ⟨a,b,c,d,e⟩
      rcases e with old|⟨s,i,z,⟨g,f⟩|⟨g,f⟩⟩
      · exact ((X).next _ _ _).mpr ⟨a,b,c,d,.inl old⟩
      · unfold late at f
        split at f
        · rename_i p
          obtain ⟨w,h,n⟩ := p.2
          rw [g] at h; cases h
          rw [← Option.some.inj f]; exact restored ω T n
        exact ((X).next _ _ _).mpr ⟨a,b,c,d,.inr ⟨s,i,z,.inl ⟨g,f⟩⟩⟩
      · unfold late at f
        split at f
        · rename_i p
          obtain ⟨w,h,n⟩ := p.2
          rw [g] at h; cases h
          rw [← Option.some.inj f]; exact restored ω T n.symm
        exact ((X).next _ _ _).mpr ⟨a,b,c,d,.inr ⟨s,i,z,.inr ⟨g,f⟩⟩⟩
  external := (X).external
  ordinary := (X).ordinary
  arrival := (X).arrival
  receive := (X).receive
  arrives := by
    intro u s i t j h
    obtain ⟨v,b,f,a,l,r,g,c⟩ := (X).arrives _ _ _ _ _ h
    exact ⟨v,b,f,a,l,by omega,g,c⟩
  unique := (X).unique
  delivers := fun _ _ _ _ _ _ a g => (X).delivers _ _ _ _ _ _ a (fun k l r => g k l (by omega))
end
end Mesh.Channel.Gap
