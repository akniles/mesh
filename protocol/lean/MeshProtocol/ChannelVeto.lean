import MeshProtocol.ChannelVerdict

/-! Parent: can fixed breaks veto every finish without using the loss budget? -/
namespace Mesh.Channel.Veto
open Sync Run
noncomputable section
variable {M : Type}
def plan (T : Nat) : Plan Bool T := { Block.plan T with
  broken := fun _ u v => u ≠ v
  sym := by intros; exact ne_comm }

variable (P : Machine Bool Unit M) (ω : Tape Bool) (T : Nat)
local notation "E" => Sync.run (plan T) P ω

theorem few : (E).FewChanges T := by
  intro t v
  let event := fun i : Nat => (t+i, if t+i = 0 then Change.contact (!v) else Change.broken (!v))
  have cap := AtMost.of_list ((List.range T).map event)
  rw [List.length_map,List.length_range] at cap
  refine cap.mono ?_
  rintro ⟨s,c⟩ ⟨lo,hi,h⟩
  refine List.mem_map.mpr ⟨s-t,List.mem_range.mpr (by omega),?_⟩
  simp only [event, Nat.add_sub_of_le lo]
  cases c with
  | off u => exact (h.2.1 trivial).elim
  | on u => exact (h.1 trivial).elim
  | broken u =>
    have ne : v ≠ u := h.2.2.2
    have nz : s ≠ 0 := by intro e; subst s; exact (E).initial _ _ h.1
    cases v <;> cases u <;> simp_all
  | contact u =>
    change (s = 0 ∧ v = false ∧ u = true) ∨ (s = 0 ∧ u = false ∧ v = true) at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp

theorem scope (n : Nat) (hn : 1 < n) (q : Nat → Nat) : (E).Admissible T n 1 0 100 q := by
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
    exact ⟨1,hn,Block.singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · intro s u v _ t x y a _ _ _ b _
    obtain ⟨rfl,rfl,rfl⟩ := (show s = 0 ∧ u = false ∧ v = true from a.1)
    obtain ⟨rfl,rfl,rfl⟩ := (show t = 0 ∧ x = false ∧ y = true from b.1)
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · intro s _ _ _ _ _ _ x y z _ _ _
    have self (w : Bool) := ((E).bonds s w w).mpr (.self trivial)
    cases x <;> cases y <;> cases z <;> simp [self]
  · intro t x
    exact ⟨1,hn,Block.singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · exact fun _ _ _ _ h => (h (fun _ _ _ => trivial)).elim
local notation "X" => Sync.run (plan T) Flood.agent ω

theorem retry (s : Nat) (hs : s ≤ T) :
    (∃ i, ((X).acts s false)[i]? = some (.call (true,())) ∧
      (X).finish false s i = some (s+1)) ∧ (X).broken (s+1) false true ∧
    (X).linked (s+1) false true := by
  have ch : (X).toTrace.ChannelAt T s false true :=
    ⟨0,Nat.zero_le _,by omega,.inl ⟨rfl,rfl,rfl⟩⟩
  have h := Flood.one (X) rfl ch (fun _ _ _ => Bool.false_ne_true)
  exact ⟨h.1,Bool.false_ne_true,h.2⟩

theorem charged (s : Nat) (hs : s ≤ T) : (X).Near (s+1) false (.broken true) :=
  ⟨(retry ω T s hs).2.2,trivial,trivial,Bool.false_ne_true⟩

theorem over (h : 2 ≤ T) : ¬ (X).FewChanges 1 := by
  intro small
  have bad := small 0 false [(0,.contact true),(1,.broken true)] (by simp) (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨by decide,by simp; omega,.inl ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨by decide,by simp; omega,charged ω T 0 (Nat.zero_le _)⟩)
  contradiction
end
end Mesh.Channel.Veto
