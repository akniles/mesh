import MeshProtocol.ChannelBypass

/-! Parent: a realized two-network merger without phone-to-phone dial. -/
namespace Mesh.Channel.Phones
open Sync Run
noncomputable section
abbrev I := Bool × Bool
def phone (a : Bool) : I := (a,false)
def hub (a : Bool) : I := (a,true)
def contact (s : Nat) (u v : I) :=
  (s = 0 ∧ ∃ a, u = phone a ∧ v = hub a) ∨ (s = 4 ∧ u = phone false ∧ v = phone true)
def plan : Plan I 2 where
  nodes := [phone false,hub false,phone true,hub true]
  all := by rintro ⟨a,b⟩; cases a <;> cases b <;> simp [phone,hub]
  role := Prod.snd
  intro := contact
  distinct := by
    rintro _ _ _ (⟨_,a,rfl,rfl⟩|⟨_,rfl,rfl⟩) <;> simp [phone,hub]
  dial _ u v := u ≠ v ∧ (u.2 = true ∨ v.2 = true)
  proper := fun _ _ _ h => h.1
  broken _ _ _ := False
  sym := by intros; rfl
variable (ω : Tape I)
local notation "F" => Sync.run plan Flood.agent ω

theorem localEdge (a : Bool) (t : Nat) (ht : 1 ≤ t) : (F).linked t (phone a) (hub a) := by
  induction ht with
  | refl => exact (Flood.one (F) rfl (s:=0) ⟨0,by decide,by decide,.inl (.inl ⟨rfl,a,rfl,rfl⟩)⟩
      (fun _ _ _ => ⟨by simp [phone,hub],.inr rfl⟩)).2
  | step _ ih => exact ((F).next _ _ _).mpr ⟨trivial,trivial,Flood.noClose _ _ _ _,
      Flood.noClose _ _ _ _,.inl ⟨ih,id⟩⟩

theorem crossing : (∀ t, ¬ (F).dial t (phone false) (phone true) ∧
    ¬ (F).dial t (phone true) (phone false)) ∧ Path ((F).linked 6) (phone false) (phone true) := by
  constructor
  · intro t; constructor <;> intro h <;> rcases h.2 with h|h <;> contradiction
  exact Flood.bypass (F) (s:=4) (.inl (.inr ⟨rfl,rfl,rfl⟩)) (by decide)
    (localEdge ω false 4 (by decide)) (localEdge ω false 6 (by decide))
    (fun _ _ _ => ⟨by decide,.inr rfl⟩) (fun _ _ _ => id)

theorem shape {t : Nat} {u v : I} (b : (F).bond t u v) :
    (t < 2 → u = v) ∧ (t < 6 → u.1 = v.1) := by
  have g := ((F).bonds _ _ _).mp b
  clear b
  induction g with
  | self => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | meet h =>
    rcases h with ⟨rfl,a,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨by omega,fun _ => rfl⟩
    · exact ⟨by omega,by omega⟩
  | back h => exact (h.1.choose_spec.2.2.1 trivial).elim
  | keep _ _ _ ih => exact ⟨fun _ => ih.1 (by omega),fun _ => ih.2 (by omega)⟩
  | symm _ ih => exact ⟨fun l => (ih.1 l).symm,fun l => (ih.2 l).symm⟩
  | trans _ _ i j => exact ⟨fun l => (i.1 l).trans (j.1 l),fun l => (i.2 l).trans (j.2 l)⟩

theorem side {t : Nat} {u v : I} (l : 2 ≤ t) (h : u.1 = v.1) : (F).bond t u v := by
  apply ((F).bonds _ _ _).mpr
  induction l with
  | step _ ih => exact .keep ih trivial trivial
  | refl =>
    obtain ⟨a,b⟩ := u
    obtain ⟨c,d⟩ := v
    change a = c at h
    subst c
    have g : (F).toTrace.Obl 2 2 (phone a) (hub a) := .meet (s:=0) (.inl ⟨rfl,a,rfl,rfl⟩)
    cases b <;> cases d
    · exact .self trivial
    · exact g
    · exact .symm g
    · exact .self trivial

theorem dense : (F).toTrace.DenseCuts 2 66 := by
  intro t v A B _ _ dis whole
  let bad := fun p : I × I => p.1 ∈ A ∧ p.2 ∈ B ∧
    ¬ ((F).toTrace.Direction (t-2) t p.1 p.2 ∨ (F).toTrace.Direction (t-2) t p.2 p.1)
  have split : ∀ p, bad p → ∃ a, p = (phone a,phone (!a)) := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨x,y,no⟩
    have ne : (a,b) ≠ (c,d) := fun e => dis _ x (e.symm ▸ y)
    have z : ¬ (b = true ∨ d = true) := fun h => no (.inl (fun _ _ _ => ⟨ne,h⟩))
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [phone]
  by_cases ex : ∃ p, bad p
  case neg =>
    refine ((AtMost.of_list ([] : List (I × I))).mono ?_).weaken (Nat.zero_le _)
    exact fun p h => (ex ⟨p,h⟩).elim
  obtain ⟨p,g⟩ := ex
  obtain ⟨a,rfl⟩ := split p g
  have x := (whole _).mpr (.inl g.1)
  have y := (whole _).mpr (.inr g.2.1)
  have late : 6 ≤ t := by
    apply Nat.le_of_not_gt; intro h
    have e : a = !a := (shape ω x).2 (by omega) |>.symm.trans ((shape ω y).2 (by omega))
    cases a <;> contradiction
  have both (i : Bool) : hub i ∈ A ++ B := by
    rw [List.mem_append,← whole]
    apply ((F).bonds _ _ _).mpr
    have ext (j : Bool) (z : (F).bond t v (phone j)) : (F).toTrace.Obl 2 t v (hub j) :=
      .trans (((F).bonds _ _ _).mp z) (((F).bonds _ _ _).mp (side ω (by omega) rfl))
    cases a <;> cases i <;> first | exact ext _ x | exact ext _ y
  have size : 4 ≤ A.length+B.length := by
    rw [← List.length_append]
    apply List.Nodup.length_le_of_subset (l₁:=[phone a,phone (!a),hub a,hub (!a)])
    · cases a <;> decide
    · intro u h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact List.mem_append.mpr (.inl g.1)
      · exact List.mem_append.mpr (.inr g.2.1)
      · exact both _
      · exact both _
  have area : 3 ≤ A.length*B.length := by
    have la := List.length_pos_of_mem g.1
    have lb := List.length_pos_of_mem g.2.1
    by_cases e : A.length = 1
    · rw [e,Nat.one_mul]; omega
    by_cases f : B.length = 1
    · rw [f,Nat.mul_one]; omega
    exact Nat.le_trans (by decide : 3 ≤ 2*2) (Nat.mul_le_mul (by omega) (by omega))
  refine ((AtMost.of_list [(phone a,phone (!a))]).mono ?_).weaken (by simp; omega)
  intro p h
  obtain ⟨b,rfl⟩ := split p h
  by_cases e : b = a
  · simp [e]
  have eq : b = !a := by cases b <;> cases a <;> simp_all
  exact (dis _ (eq ▸ h.1) g.2.1).elim
end
end Mesh.Channel.Phones
