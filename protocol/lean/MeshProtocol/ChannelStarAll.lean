import MeshProtocol.ChannelStarForced
namespace Mesh.Channel.Trial.Star.Inputs
open Run
local notation "N" => Fin 3
variable {M : Type} {P : Machine N Nat M} {Δ : Nat} {F : Run P Δ 2} (h : Inputs F)
include h

theorem settled (s : Nat) (x : N) : F.Settled s x ↔ (E F.bits).Settled s x := by
  unfold Settled; rw [h.online]; rfl

theorem oldPair {s : Nat} (hs : 2 ≤ s) : F.toTrace.Obl 2 s 0 1 := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases e : s = 1
    · subst s; exact .meet (s:=0) (by rw [h.intro]; exact .inl ⟨rfl,rfl,rfl⟩)
    apply Trace.Obl.keep (ih (by omega)) <;> rw [h.online] <;> exact .inl (by decide)

theorem allFour (x : N) : F.toTrace.Obl 2 4 0 x := by
  rcases show x = 0 ∨ x = 1 ∨ x = 2 by omega with rfl|rfl|rfl
  · exact .self (by rw [h.online]; exact .inl (by decide))
  · exact h.oldPair (by decide)
  · exact .meet (s:=2) (by rw [h.intro]; exact .inr ⟨rfl,rfl,rfl⟩)

theorem few : F.FewChanges 2 := by
  intro t v
  let wake : List (Nat × Change N) := [(4,.off 2),(5,.on 2)]
  let first : List (Nat × Change N) := [(0,.contact (if v = 0 then 1 else 0)),(1,.on 2)]
  let second : List (Nat × Change N) := [(2,.contact (if v = 0 then 2 else 0)),(1,.on 2)]
  let events := if t = 0 then first else if t ≤ 2 then second else wake
  have len : events.length = 2 := by unfold events; split <;> simp [first,second,wake]; split <;> rfl
  refine ((AtMost.of_list events).weaken (show events.length ≤ 2 by omega)).mono ?_
  rintro ⟨i,c⟩ ⟨lo,hi,g⟩
  change t ≤ i at lo; change i < t+2 at hi
  change F.Near i v c at g
  cases c with
  | broken u => exact (h.breaks _ _ _ g.2.2.2).elim
  | contact u =>
    change F.intro i v u ∨ F.intro i u v at g
    rw [h.intro] at g
    rcases g with ((⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|(⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)) <;>
      simp [events,first,second,wake] <;> split <;> first | omega | simp_all
  | off u =>
    have a := g.1; have b := g.2.1
    simp only [h.online,base,up] at a b
    have e : i = 4 := by omega
    have f : u = 2 := by omega
    subst i u; simp [events,show t ≠ 0 by omega,show ¬ t ≤ 2 by omega,wake]
  | on u =>
    have a := g.1; have b := g.2.1
    simp only [h.online,base,up] at a b
    have f : u = 2 := by omega
    subst u
    rcases show i = 1 ∨ i = 5 by omega with rfl|rfl
    · by_cases z : t = 0 <;> simp [events,z,show t ≤ 2 by omega,first,second]
    · simp [events,show t ≠ 0 by omega,show ¬ t ≤ 2 by omega,wake]

theorem scope (q : Nat → Nat) : F.Admissible 2 3 3 0 100 q := by
  have fresh {s : Nat} {x : N} (a : ¬ F.Settled s x) : x = 2 :=
    young F.bits (fun b => a ((h.settled _ _).2 b))
  have merge {s : Nat} {x y : N} (a : F.MergeStart s x y) : s = 0 ∧ x = 0 ∧ y = 1 := by
    obtain ⟨g,_,b,_⟩ := a
    rw [h.intro] at g
    rcases g with g|⟨rfl,rfl,rfl⟩
    · exact g
    · have := late F.bits ((h.settled _ _).1 b); omega
  refine ⟨h.few,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold CapablePairsAllowed CapablePeer; rw [h.online,h.role,h.dial]; exact capable F.bits
  · intro t v m big cap
    have b : F.bond t v 2 := by
      apply Classical.byContradiction; intro no
      refine big ⟨2,by decide,(AtMost.of_list [0,1]).mono ?_⟩
      intro x a
      have ne : x ≠ 2 := fun e => no (e ▸ a)
      simp; omega
    have lo := cap [2] (by simp) (by intro x a; simp at a; subst x; exact ⟨b,by rw [h.role]; rfl⟩)
    change 1 ≤ m at lo
    exact ((AtMost.of_list [0,1,2]).mono (fun x _ => plan.all x)).weaken (by simp; omega)
  · intro t v A B _ _ dis cover l _ all
    cases l with
    | nil => exact Nat.zero_le _
    | cons p ps =>
      obtain ⟨x,y⟩ := p
      obtain ⟨a,b,no⟩ := all (x,y) (by simp)
      have ne : x ≠ y := fun e => dis x a (e.symm ▸ b)
      have bx := (F.bonds t v x).1 ((cover x).2 (.inl a))
      have by' := (F.bonds t v y).1 ((cover y).2 (.inr b))
      have win := F.window ((F.bonds t x y).2 (.trans (.symm bx) by')) ne
      rw [h.online] at win
      exfalso; apply no
      unfold Trace.Direction; rw [h.dial]
      rcases show x < y ∨ y < x by omega with g|g
      · left; intro i lo hi; exact ⟨g,win i hi (by omega)⟩
      · right; intro i lo hi; exact ⟨g,(win i hi (by omega)).symm⟩
  · rintro t u v b ne ⟨n,lt,cap⟩
    by_cases eq : t = 4
    · subst t
      have bound := cap [0,1,2] (by decide) (fun x _ => (F.bonds _ _ _).2
        (.trans (.symm (h.allFour v)) (h.allFour x)))
      change 3 ≤ n at bound; omega
    have a := F.window b ne t (by omega) (by omega)
    simp only [h.online,base,up] at a ⊢; omega
  · intro t; apply single; rintro x y ⟨_,_,_,_,a,b⟩; exact (fresh a).trans (fresh b).symm
  · intro s u v n t x y a _ _ _ g _
    obtain ⟨rfl,rfl,rfl⟩ := merge a
    obtain ⟨rfl,rfl,rfl⟩ := merge g
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · intro s t n v _ _ _ x y z a b c
    have pair (i j : N) (hi : F.Settled s i) (hj : F.Settled s j)
        (cond : i = j ∨ (2 ≤ s ∧ i ≠ 2 ∧ j ≠ 2)) : F.bond s i j := by
      apply (F.bonds _ _ _).2
      rcases cond with rfl|⟨lo,_,_⟩
      · exact .self (hi s (by omega) (by omega))
      rcases show i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .self (hj s (by omega) (by omega))
      · exact h.oldPair lo
      · exact .symm (h.oldPair lo)
    have big (i : N) (g : F.Settled s i) (e : i = 2) : 4 ≤ s := late F.bits ((h.settled _ _).1 (e ▸ g))
    have hx := big x a.1
    have hy := big y b.1
    have hz := big z c.1
    apply Or.imp (pair x y a.1 b.1) (Or.imp (pair x z a.1 c.1) (pair y z b.1 c.1))
    omega
  · intro t; apply single; rintro x y ⟨_,_,_,_,a,b⟩; exact (fresh a).trans (fresh b).symm
  · unfold Intro; simp only [h.intro,h.settled]; exact (joins F.bits).2
end Mesh.Channel.Trial.Star.Inputs
