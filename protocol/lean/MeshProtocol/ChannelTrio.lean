import MeshProtocol.ChannelTriple
import MeshProtocol.ChannelSync
/-! Parent: nonvacuous Triple.last with two consecutive mergers. -/
namespace Mesh.Channel.Trio
open Sync Run
noncomputable section
local notation "I" => Fin 3
theorem singleton {p : I → I → Prop} (empty : ∀ x y, ¬ p x y) (x : I) :
    AtMost 1 (Path p x) := by
  refine (AtMost.of_list [x]).mono ?_
  intro y h
  cases h with
  | here => simp
  | next _ a => exact (empty _ _ a).elim
def contact (s : Nat) (u v : I) :=
  (s = 0 ∧ u = 0 ∧ v = 1) ∨ (s = 3 ∧ u = 1 ∧ v = 2)
def plan : Plan I 3 where
  nodes := [0,1,2]
  all := by intro i; simp; omega
  role _ := true
  intro := contact
  distinct := by rintro _ _ _ (⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩) <;> decide
  dial _ u v := u ≠ v
  proper := fun _ _ _ h => h
  broken _ _ _ := False
  sym := by intros; rfl
variable (ω : Tape I)
local notation "F" => Sync.run plan Flood.agent ω

theorem prior {t : Nat} {x y : I} (b : (F).bond t x y) :
    x = y ∨ (3 ≤ t ∧ (6 ≤ t ∨ (x ≠ 2 ∧ y ≠ 2))) := by
  have g := ((F).bonds _ _ _).mp b
  clear b
  induction g with
  | self => exact .inl rfl
  | meet h => change contact _ _ _ at h; unfold contact at h; omega
  | back h => exact (h.1.choose_spec.2.2.1 trivial).elim
  | symm | keep | trans => omega

theorem pair {s : Nat} (h : 3 ≤ s) : (F).bond s 0 1 := by
  induction h with
  | refl => exact ((F).bonds _ _ _).mpr (.meet (s:=0) (.inl ⟨rfl,rfl,rfl⟩))
  | step _ ih => exact ((F).bonds _ _ _).mpr (.keep (((F).bonds _ _ _).mp ih) trivial trivial)

theorem origins : (F).TwoOrigins (fun _ => 3) := by
  intro s t n v _ hi _ x y z hx hy hz
  change t < s+3 at hi
  have close (i j : I) (h : i = j ∨ (3 ≤ s ∧ i ≠ 2 ∧ j ≠ 2)) : (F).bond s i j := by
    rcases h with rfl|⟨l,a,b⟩
    · exact ((F).bonds _ _ _).mpr (.self trivial)
    have p := pair ω l
    have q := ((F).bonds s 1 0).mpr (.symm (((F).bonds _ _ _).mp p))
    rcases (show i = j ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ((F).bonds _ _ _).mpr (.self trivial)
    · exact p
    · exact q
  have a := prior ω hx.2.2
  have b := prior ω hy.2.2
  have c := prior ω hz.2.2
  by_cases e : x = y
  · exact .inl (close _ _ (.inl e))
  by_cases f : x = z
  · exact .inr (.inl (close _ _ (.inl f)))
  by_cases g : y = z
  · exact .inr (.inr (close _ _ (.inl g)))
  by_cases d : x = 2
  · exact .inr (.inr (close _ _ (by omega)))
  by_cases u : y = 2
  · exact .inr (.inl (close _ _ (by omega)))
  exact .inl (close _ _ (by omega))

theorem scope : (F).Admissible 2 4 1 0 51 (fun _ => 3) := by
  refine ⟨?_,?_,?_,?_,fun _ _ _ _ _ _ => ⟨trivial,trivial⟩,?_,?_,origins ω,?_,?_⟩
  · intro t v
    refine (AtMost.of_list [(0,Change.contact (if v = 0 then 1 else 0)),
      (3,Change.contact (if v = 1 then 2 else 1))]).mono ?_
    rintro ⟨s,c⟩ ⟨_,_,h⟩
    cases c with
    | off u => exact (h.2.1 trivial).elim
    | on u => exact (h.1 trivial).elim
    | broken u => exact h.2.2.2.elim
    | contact u =>
      change contact s v u ∨ contact s u v at h
      rcases h with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|(⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp
  · intro t v _ m _
    refine ((AtMost.of_list ([] : List I)).mono ?_).weaken (Nat.zero_le _)
    exact fun u h => (h.2 h.1.1.symm).elim
  · intro t v m _ h
    rw [Nat.one_mul]
    exact h.mono (fun _ g => ⟨g,rfl⟩)
  · intro t v A B _ _ dis _
    refine ((AtMost.of_list ([] : List (I × I))).mono ?_).weaken (Nat.zero_le _)
    rintro ⟨x,y⟩ ⟨a,b,g⟩
    have ne : x ≠ y := by intro e; subst y; exact dis x a b
    exact (g (.inl (fun _ _ _ => ne))).elim
  · intro t x
    exact ⟨1,by decide,singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · intro s u v n t x y h _ lo hi g _
    change t < s+3 at hi
    have p : contact s u v := h.1
    have q : contact t x y := g.1
    rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> first | exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩ | omega
  · intro t x
    exact ⟨1,by decide,singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · exact fun _ _ _ _ h => (h (fun _ _ _ => trivial)).elim

theorem realized : (F).Admissible 2 4 1 0 51 (fun _ => 3) ∧
    ¬ (F).bond 5 0 2 ∧ (F).bond 6 0 2 ∧
    ∃ d, 3 ≤ d ∧ d ≤ 6 ∧ Path ((F).linked d) 0 2 ∧ Execution.Within ((F).linked d) 2 0 2 := by
  have a := scope ω
  have b := ((F).bonds 6 0 2).mpr (.trans (((F).bonds _ _ _).mp (pair ω (s:=6) (by decide)))
    (.meet (s:=3) (.inr ⟨rfl,rfl,rfl⟩)))
  refine ⟨a,fun e => ?_,b,?_⟩
  · have := prior ω e; omega
  obtain ⟨d,l,h,p⟩ := Flood.Triple.last (F) a.2.2.2.2.1 (by decide) a.2.2.2.1 (by decide) a.1 (by decide) b
  exact ⟨d,by omega,h,p⟩
end
end Mesh.Channel.Trio
