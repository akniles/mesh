import MeshProtocol.ChannelRun

/-! Unit-delay transport for the synchronous realization of arbitrary machines.
Index packets before projecting to notices, even for repeated identical sends. -/
namespace Mesh.Channel.Slots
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
end Mesh.Channel.Slots
