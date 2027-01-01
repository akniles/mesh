import MeshProtocol.ChannelScope
import MeshProtocol.ChannelStar
namespace Mesh.Channel.Trial.Star
open Run
local notation "N" => Fin 3
variable (ω : tape)

theorem late {s : Nat} (h : (E ω).Settled s 2) : 4 ≤ s := by
  apply Classical.byContradiction; intro g
  have p := h 1 (by have a := h s (by omega) (by omega); change up s 2 at a; simp [up] at a; omega) (by omega)
  change up 1 2 at p; simp [up] at p

theorem young {s : Nat} {x : N} (h : ¬ (E ω).Settled s x) : x = 2 := by
  apply Classical.byContradiction; intro ne; exact h (fun _ _ _ => Or.inl ne)

theorem isolated (t : Nat) (x y : N) (h : (E ω).Mixed t x y) : x = y := by
  obtain ⟨_,_,_,_,a,b⟩ := h
  exact (young ω a).trans (young ω b).symm

theorem single {p : N → N → Prop} (hp : ∀ x y, p x y → x = y) (x : N) :
    ∃ n < 3, AtMost n (Path p x) := by
  refine ⟨1,by decide,(AtMost.of_list [x]).mono ?_⟩
  intro y h
  induction h with
  | here => simp
  | next _ e ih => rwa [← hp _ _ e]

theorem joins : (E ω).JoinWindow 3 := by
  refine ⟨fun t => single (isolated ω t),?_⟩
  intro s x y h a t z _ _ g
  have := young ω a
  change base.intro s x y ∨ base.intro s y x at h
  change base.intro t x z ∨ base.intro t z x at g
  simp only [base] at h g; omega

theorem onlyMerge {s : Nat} {x y : N} (h : (E ω).MergeStart s x y) :
    s = 0 ∧ x = 0 ∧ y = 1 := by
  rcases h with ⟨a,_,b,_⟩
  change base.intro s x y at a
  rcases a with h|⟨rfl,rfl,rfl⟩
  · exact h
  · have := late ω b; omega

theorem old {s : Nat} (hs : 2 ≤ s) : (E ω).toTrace.Obl 2 s 0 1 := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : s = 1
    · subst s; exact .meet (s:=0) (.inl ⟨rfl,rfl,rfl⟩)
    exact .keep (ih (by omega)) (.inl (by decide)) (.inl (by decide))

theorem origins (q : Nat → Nat) : (E ω).TwoOrigins q := by
  intro s t n v _ _ _ x y z a b c
  have pair (i j : N) (hi : (E ω).Settled s i) (hj : (E ω).Settled s j)
      (cond : i = j ∨ (2 ≤ s ∧ i ≠ 2 ∧ j ≠ 2)) : (E ω).bond s i j := by
    apply ((E ω).bonds _ _ _).2
    rcases cond with rfl|⟨lo,_,_⟩
    · exact .self (hi s (by omega) (by omega))
    rcases show i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .self (hj s (by omega) (by omega))
    · exact old ω lo
    · exact .symm (old ω lo)
  have big (i : N) (h : (E ω).Settled s i) (e : i = 2) : 4 ≤ s := late ω (e ▸ h)
  have hx := big x a.1
  have hy := big y b.1
  have hz := big z c.1
  apply Or.imp (pair x y a.1 b.1) (Or.imp (pair x z a.1 c.1) (pair y z b.1 c.1))
  omega

theorem quota : (E ω).EnoughCapable 3 3 := by
  intro t v m big cap
  have b : (E ω).bond t v 2 := by
    apply Classical.byContradiction; intro no
    refine big ⟨2,by decide,(AtMost.of_list [0,1]).mono ?_⟩
    intro x h
    have ne : x ≠ 2 := fun e => no (e ▸ h)
    simp; omega
  have lo := cap [2] (by simp) (by intro x h; simp at h; subst x; exact ⟨b,rfl⟩)
  change 1 ≤ m at lo
  exact ((AtMost.of_list [0,1,2]).mono (fun x _ => plan.all x)).weaken (by simp; omega)

theorem capable : (E ω).CapablePairsAllowed 0 := by
  intro t v hv m _ l _ all
  cases l with
  | nil => exact Nat.zero_le _
  | cons u us =>
    obtain ⟨⟨ne,hu,c⟩,no⟩ := all u (by simp)
    change decide (u = 2) = true at c
    simp at c
    exact (no ⟨by omega,hv,hu⟩).elim

theorem changes : (E ω).FewChanges 7 := by
  intro t v
  let events : List (Nat × Change N) := [(0,.contact 0),(0,.contact 1),(2,.contact 0),
    (2,.contact 2),(1,.on 2),(4,.off 2),(5,.on 2)]
  refine (AtMost.of_list events).mono ?_
  rintro ⟨i,c⟩ ⟨_,_,h⟩
  change (E ω).Near i v c at h
  cases c with
  | broken u => exact False.elim h.2.2.2
  | off u =>
    have a : up i u := h.1
    have b : ¬ up (i+1) u := h.2.1
    unfold up at a b
    have e : i = 4 := by omega
    have f : u = 2 := by omega
    subst i u; simp [events]
  | on u =>
    have a : ¬ up i u := h.1
    have b : up (i+1) u := h.2.1
    unfold up at a b
    have f : u = 2 := by omega
    subst u
    rcases show i = 1 ∨ i = 5 by omega with rfl|rfl <;> simp [events]
  | contact u =>
    change base.intro i v u ∨ base.intro i u v at h
    rcases h with ((⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩)|(⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩)) <;> simp [events]

theorem admissible (q : Nat → Nat) : (E ω).Admissible 7 3 3 0 100 q := by
  refine ⟨changes ω,capable ω,quota ω,density ω,protect ω,?_,?_,origins ω q,joins ω⟩
  · intro t; apply single
    rintro x y ⟨_,_,_,_,a,b⟩
    exact (young ω a).trans (young ω b).symm
  · intro s u v n t x y h _ _ _ g _
    obtain ⟨rfl,rfl,rfl⟩ := onlyMerge ω h
    obtain ⟨rfl,rfl,rfl⟩ := onlyMerge ω g
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩

end Mesh.Channel.Trial.Star
