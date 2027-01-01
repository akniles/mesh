import MeshProtocol.Vacancy

namespace Mesh.Algorithm.Space
open Execution
set_option linter.unusedSectionVars false
variable {Id : Type} [DecidableEq Id] {p : Params} {n d t : Nat}

def Young (t : Nat) (a : Table Id n d) := ∀ i e, a i = some e → e.age.val ≤ t

theorem put {a b : Table Id n d} {u : Id} (h : Young t a)
    (add : a.add ⟨u,0⟩ = some b) : Young t b := by
  obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp add
  intro j e he
  by_cases ji : j = i
  · subst j; simp at he; subst e; exact Nat.zero_le _
  rw [Function.update_of_ne ji] at he; exact h j e he

theorem touched {a : Table Id n d} (h : Young t a) (u : Id) : Young t (a.touch u) := by
  intro i e he
  simp only [Table.touch,Table.update,Option.bind_eq_some_iff,Option.map_eq_some_iff] at he
  obtain ⟨x,hx,_,hy,rfl⟩ := he
  cases hy
  dsimp; split
  · exact Nat.zero_le _
  exact h i x hx

theorem ages {a : Table Id n d} (h : Young t a) : Young (t+1) a.aged := by
  intro i e he
  simp only [Table.aged,Table.update,Option.bind_eq_some_iff,Option.map_eq_some_iff] at he
  obtain ⟨x,hx,y,hy,rfl⟩ := he
  unfold Table.older at hy
  split at hy
  · cases hy; exact Nat.succ_le_succ (h i x hx)
  contradiction

theorem fresh {a : Table Id n d} (h : Young t a) (lt : t < d) (u : Id) : u ∉ a.expired := by
  intro hu
  obtain ⟨i,e,he,_⟩ := Table.mem_ids.mp hu
  simp only [Table.update,Option.bind_eq_some_iff,Option.map_eq_some_iff] at he
  obtain ⟨x,hx,y,hy,_⟩ := he
  simp [Table.older,lt_of_le_of_lt (h i x hx) lt] at hy

def Y (t : Nat) (m : Mem Id p) := Young t m.links ∧ Young t m.slots
def Clean (r : Out Id p) := ∀ u, .unlink u ∉ r.2

theorem batch {α : Type} {f : α → Mem Id p → Out Id p} {I : Mem Id p → Prop}
    {xs : List α} (hf : ∀ x ∈ xs, ∀ m, I m → I (f x m).1 ∧ Clean (f x m))
    (m) (h : I m) : I (runAll f xs m).1 ∧ Clean (runAll f xs m) := by
  induction xs generalizing m with
  | nil => exact ⟨h,by simp [Clean,runAll]⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := hf x (by simp) m h
    obtain ⟨c,d⟩ := ih (fun y hy => hf y (by simp [hy])) _ a
    exact ⟨c,fun u hu => (List.mem_append.mp hu).elim (b u) (d u)⟩

theorem msg (m : Mem Id p) (h : Y t m) (u) (z : Msg Id p) :
    Y t (onMessage m u z).1 ∧ Clean (onMessage m u z) := by
  cases z <;> simp only [onMessage]
  · split <;> exact ⟨h,by simp [Clean]⟩
  · split
    · apply batch _ m h
      intro x _ a ha; unfold adopt; split
      · exact ⟨ha,by simp [Clean]⟩
      split
      next b hb => exact ⟨⟨ha.1,put ha.2 hb⟩,by simp [Clean]⟩
      exact ⟨ha,by simp [Clean]⟩
    exact ⟨h,by simp [Clean]⟩
  · exact ⟨h,by simp [Clean]⟩
  · split <;> exact ⟨h,by simp [Clean]⟩
  · exact ⟨h,by simp [Clean]⟩

theorem handle (e : Event Id (Msg Id p)) (m : Mem Id p) (h : Y t m)
    (vac : ∃ i, m.links i = none) : Y t (onEvent m e).1 ∧ Clean (onEvent m e) := by
  cases e with
  | woke => exact ⟨h,by simp [Clean,onEvent]⟩
  | contact => exact ⟨h,by simp [Clean,onEvent,onContact]⟩
  | received u z => exact msg (m.touch u) ⟨touched h.1 u,touched h.2 u⟩ u z
  | linked u =>
    simp only [onEvent,onLinked]; split
    · exact ⟨h,by simp [Clean]⟩
    split
    next a ha => exact ⟨⟨put h.1 ha,h.2⟩,by simp [Clean]⟩
    next ha =>
      obtain ⟨i,hi⟩ := vac
      simp only [Table.add,Option.map_eq_none_iff,Table.firstFree,List.find?_eq_none] at ha
      have := ha i (by simp)
      simp [hi] at this

theorem walk (bits) (w : Nat × Id × Fin (p.R+1)) (m : Mem Id p) (h : Y t m) :
    Y t (forwardAt bits m w).1 ∧ Clean (forwardAt bits m w) := by
  unfold forwardAt forwardWalk; split
  · exact ⟨h,by simp [Clean]⟩
  dsimp only; split
  · split <;> exact ⟨h,by simp [Clean]⟩
  split
  · exact ⟨h,by simp [Clean]⟩
  split
  next a ha => exact ⟨⟨put h.1 ha,h.2⟩,by simp [Clean]⟩
  exact ⟨h,by simp [Clean]⟩

end Mesh.Algorithm.Space
