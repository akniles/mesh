import MeshProtocol.ChannelSync
import MeshProtocol.ChannelScope

namespace Mesh.Channel.Block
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
end Mesh.Channel.Block
