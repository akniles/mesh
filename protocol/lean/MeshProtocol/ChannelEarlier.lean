import MeshProtocol.ChannelRolling
namespace Mesh.Channel.Batch.Earlier
noncomputable section
open Sync Run
variable {M : Type} (P : Machine Bool Unit M) (ω : Tape Bool) (T : Nat)
def shift (n : Nat) : Plan Bool n := { Block.plan n with
  intro := fun s u v => s = 1 ∧ u = false ∧ v = true
  distinct := by rintro _ _ _ ⟨_,rfl,rfl⟩; decide }
local notation "E" => Batch.run (shift T) P ω
theorem prior {t : Nat} {x y : Bool} (h : (E).bond t x y) : x = y ∨ T < t := by
  have g := ((E).bonds _ _ _).mp h
  clear h
  induction g with
  | self => exact .inl rfl
  | @meet s u v h => have e : s = 1 := h.1; right; omega
  | back h => exact (h.1.choose_spec.2.2.1 trivial).elim
  | symm _ ih => exact ih.imp Eq.symm id
  | keep _ _ _ ih => exact ih.imp id (by omega)
  | trans _ _ i j =>
    rcases i with rfl | a
    · exact j
    · exact .inr a

theorem onset : (E).bond (T+1) false true ∧ ¬ (E).bond T false true := by
  constructor
  · have g := (E).transport.2.2.2.2 1 false true ⟨rfl,rfl,rfl⟩
    rwa [Nat.add_comm 1] at g
  · intro h
    rcases prior P ω T h with e|a
    · contradiction
    · omega

theorem few : (E).FewChanges 2 := by
  intro t v
  refine (AtMost.of_list [(1,Change.contact (!v)),(T-1,Change.broken (!v))]).mono ?_
  rintro ⟨s,c⟩ ⟨_,_,h⟩
  cases c with
  | off u => exact (h.2.1 trivial).elim
  | on u => exact (h.1 trivial).elim
  | broken u =>
    obtain ⟨a,b⟩ := (show s+1 = T ∧ v ≠ u from h.2.2.2)
    have e : s = T-1 := by omega
    cases u <;> cases v <;> simp_all
  | contact u =>
    change (s = 1 ∧ v = false ∧ u = true) ∨ (s = 1 ∧ u = false ∧ v = true) at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp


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
    obtain ⟨rfl,rfl,rfl⟩ := (show s = 1 ∧ u = false ∧ v = true from a.1)
    obtain ⟨rfl,rfl,rfl⟩ := (show t = 1 ∧ x = false ∧ y = true from b.1)
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · intro s _ _ _ _ _ _ x y z _ _ _
    have self (w : Bool) := ((E).bonds s w w).mpr (.self trivial)
    cases x <;> cases y <;> cases z <;> simp [self]
  · intro t x
    exact ⟨1,hn,singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · exact fun _ _ _ _ h => (h (fun _ _ _ => trivial)).elim
theorem empty (u v : Bool) : ¬ (E).linked T u v := by
  cases T with
  | zero => exact (Batch.run (shift 0) P ω).initial u v
  | succ t =>
    let Y := Batch.run (shift (t+1)) P ω
    intro h
    obtain ⟨_,_,_,_,z⟩ := (Y.next t u v).mp h
    rcases z with ⟨old,b⟩|⟨s,i,a,⟨_,f⟩|⟨_,f⟩⟩
    · exact b ⟨rfl,(Y.transport.2.2.1 _ _ _ old).1⟩
    · exact (bounds (t+1) s).2.2 (doneAt (shift (t+1)) P ω u s i _ f).1
    · exact (bounds (t+1) s).2.2 (doneAt (shift (t+1)) P ω v s i _ f).1

theorem clearAtDeadline (u v : Bool) : ¬ (E).broken (T+1) u v ∧ ¬ (E).linked (T+1) u v := by
  have no (x : Bool) (s i : Nat) (f : (E).finish x s i = some (T+1)) : False := by
    have g := (doneAt (shift T) P ω x s i _ f).1
    unfold due at g; split at g <;> omega
  refine ⟨fun h => Nat.succ_ne_self T h.1,?_⟩
  intro h
  obtain ⟨_,_,_,_,z⟩ := ((E).next T u v).mp h
  rcases z with ⟨a,_⟩|⟨s,i,_,⟨_,f⟩|⟨_,f⟩⟩
  · exact empty P ω T _ _ a
  · exact no u s i f
  · exact no v s i f

theorem fails (R H : Nat) (lt : T+1 < H) : ¬ (E).toTrace.Recovery R H := by
  intro h
  obtain ⟨a,b⟩ := onset P ω T
  have p := h.1 _ _ _ lt a (.inr b)
  cases p with
  | next _ e => exact (clearAtDeadline P ω T _ _).2 e

theorem counter (m r n H : Nat) (q : Nat → Nat) (hn : 1 < n) (hh : m*3+1 < H) :
    ∀ {S : Type} (A : Machine Bool Unit S) (tape : Tape Bool),
      let Y := Batch.run (shift (m*3)) A tape
      Y.bits = tape ∧ Y.Admissible 2 n 1 0 100 q ∧ (∀ u v, ¬ Y.broken (m*3+1) u v) ∧
      ¬ Y.toTrace.Recovery (r*3) H := by
  intro S A tape
  exact ⟨rfl,scope A tape _ n hn q,fun u v => (clearAtDeadline A tape _ u v).1,fails A tape _ _ _ hh⟩
end
end Mesh.Channel.Batch.Earlier
