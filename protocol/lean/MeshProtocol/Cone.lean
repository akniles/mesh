import MeshProtocol.Algorithm

namespace Mesh.Execution
variable {Id Msg Mem : Type} {P : Protocol Id Msg Mem} {Δ : Nat}
  (E : Execution P Δ) [Fintype Id]
noncomputable section
open Classical

def localPeers (t : Nat) (v : Id) :=
  Finset.univ.toList.filter fun u => decide (E.Near t v (.contact u))

def cone : Nat → Id → List Id
  | 0, v => [v]
  | t+1, v => E.localPeers (t+1) v ++ (cone t v).flatMap (cone t)

def budget (k : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => k + budget k t * budget k t

theorem coneBound {T k : Nat} (few : E.FewChanges k T) (pos : 0 < T) (t : Nat) (v : Id) :
    (E.cone t v).length ≤ budget k t := by
  induction t generalizing v with
  | zero => simp [cone,budget]
  | succ t ih =>
    have small : AtMost k (fun u => E.Near (t+1) v (.contact u)) :=
      (few (t+1) v).of_injective (fun u => (t+1, Change.contact u))
        (by simp) (fun u hu => ⟨le_rfl, by dsimp; omega, hu⟩)
    have a := small (E.localPeers (t+1) v) (List.Nodup.filter _ (Finset.nodup_toList _))
      (by simp [localPeers])
    have b (l : List Id) : (l.flatMap (E.cone t)).length ≤ l.length * budget k t := by
      induction l with
      | nil => simp
      | cons x l h =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        rw [Nat.add_comm]
        exact Nat.add_le_add h (ih x)
    rw [cone,budget,List.length_append]
    exact Nat.add_le_add a ((b _).trans (Nat.mul_le_mul_right _ (ih v)))

theorem coneSelf (t : Nat) (v : Id) : v ∈ E.cone t v := by
  induction t with
  | zero => simp [cone]
  | succ t ih => exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨v,ih,ih⟩))

theorem coneSym {t : Nat} {u v : Id} (h : u ∈ E.cone t v) : v ∈ E.cone t u := by
  induction t generalizing u v with
  | zero => simpa [cone,eq_comm] using h
  | succ t ih =>
    simp only [cone,List.mem_append,List.mem_flatMap,localPeers,List.mem_filter,
      ] at h ⊢
    rcases h with ⟨_,c⟩ | ⟨w,a,b⟩
    · have h' : E.Near (t+1) v (.contact u) := of_decide_eq_true c
      exact .inl ⟨by simp,decide_eq_true (show E.Near (t+1) u (.contact v) from Or.symm h')⟩
    exact .inr ⟨w,ih b,ih a⟩

theorem coneLater {s t : Nat} {v u : Id} (h : u ∈ E.cone s v) (le : s ≤ t) : u ∈ E.cone t v := by
  induction le with
  | refl => exact h
  | step _ ih => exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨u,ih,E.coneSelf _ _⟩))

/-- Even internal dials and forwarded identifiers stay inside the symmetric causal cone. -/
theorem coneSafety (safe : E.NoGuessing) (t : Nat) :
    (∀ v u, E.linked t v u → u ∈ E.cone t v) ∧
    (∀ v u, E.Knows t v u → u ∈ E.cone t v) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have links : ∀ v u, E.linked t v u → u ∈ E.cone t v := by
      intro v u h
      cases t with
      | zero => exact (E.no_links _ _ h).elim
      | succ t =>
        rcases ((E.link_next _ _ _).mp h).2.1 with old | op
        · exact E.coneLater ((ih t (by omega)).1 _ _ old) (by omega)
        obtain ⟨s,i,lt,_,a⟩ := (E.opened_iff _ _ _).mp op
        rcases a with ⟨a,_⟩ | ⟨a,_⟩
        · exact E.coneLater ((ih s lt).2 _ _ ((safe s v).1 u (List.mem_of_getElem? a))) lt.le
        exact E.coneSym (E.coneLater ((ih s lt).2 _ _ ((safe s u).1 v (List.mem_of_getElem? a))) lt.le)
    refine ⟨links, ?_⟩
    intro v u h
    cases h with
    | self => exact E.coneSelf _ _
    | contact a =>
      cases t with
      | zero => simp [E.initial_events] at a
      | succ t =>
        exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨by simp,
          decide_eq_true (.inl ((E.told_contact _ _ _).mp a).2)⟩))
    | linked a =>
      cases t with
      | zero => simp [E.initial_events] at a
      | succ t => exact E.coneSym (links _ _ ((E.told_linked _ _ _).mp a).1)
    | remembers a _ => exact E.coneLater ((ih _ (Nat.lt_succ_self _)).2 _ _ a) (by omega)
    | sender a =>
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp a
      obtain ⟨s,_,lt,_,l,_⟩ := (E.received_sent _ j _ _ _).mp hj
      exact E.coneSym (E.coneLater ((ih s lt).1 _ _ l) lt.le)
    | message a b =>
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp a
      obtain ⟨s,i,lt,_,l,_,send,_⟩ := (E.received_sent _ j _ _ _).mp hj
      have x := E.coneSym ((ih s lt).1 _ _ l)
      have y := (ih s lt).2 _ _ ((safe s _).2 _ _ (List.mem_of_getElem? send) _ b)
      exact E.coneLater (s := s+1) (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,x,y⟩))) lt
end
end Mesh.Execution
