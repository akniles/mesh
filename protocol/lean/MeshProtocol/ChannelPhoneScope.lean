import MeshProtocol.ChannelPhones
namespace Mesh.Channel.Phones
open Sync Run
noncomputable section
variable (ω : Tape I)
local notation "F" => Sync.run plan Flood.agent ω

theorem few : (F).FewChanges 2 := by
  intro t v
  refine (AtMost.of_list [(0,Change.contact (v.1,!v.2)),(4,Change.contact (phone (!v.1)))]).mono ?_
  rintro ⟨s,c⟩ ⟨_,_,h⟩
  cases c with
  | off u => exact (h.2.1 trivial).elim
  | on u => exact (h.1 trivial).elim
  | broken u => exact h.2.2.2.elim
  | contact u =>
    change contact s v u ∨ contact s u v at h
    rcases h with (⟨rfl,a,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|(⟨rfl,a,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp [phone,hub]

theorem rare : (F).RareMerges (fun _ => 3) := by
  intro s u v n t x y h _ lo hi g touch
  change t < s+3 at hi
  have p : contact s u v := h.1
  have q : contact t x y := g.1
  rcases p with ⟨rfl,a,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases q with ⟨rfl,b,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have eq : a = b := by
      rcases touch with ⟨z,e,_,k⟩|⟨z,e,_,k⟩ <;> rcases e with e|e <;>
        exact ((shape ω e).2 (by decide)).trans ((shape ω k).2 (by decide))
    subst b; exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · omega
  · omega
  · exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩

theorem origins : (F).TwoOrigins (fun _ => 3) := by
  intro s t n v _ hi _ x y z hx hy hz
  change t < s+3 at hi
  by_cases e : 2 ≤ s
  · have pair : x.1 = y.1 ∨ x.1 = z.1 ∨ y.1 = z.1 := by
      cases x.1 <;> cases y.1 <;> cases z.1 <;> simp
    exact pair.imp (side ω e) (Or.imp (side ω e) (side ω e))
  have ab := (shape ω hx.2.2).2 (by omega)
  have ac := (shape ω hy.2.2).2 (by omega)
  have ad := (shape ω hz.2.2).2 (by omega)
  have pair : x.2 = y.2 ∨ x.2 = z.2 ∨ y.2 = z.2 := by
    cases x.2 <;> cases y.2 <;> cases z.2 <;> simp
  have self (w : I) := ((F).bonds s w w).mpr (.self trivial)
  rcases pair with h|h|h
  · have eq := Prod.ext (ab.symm.trans ac) h; subst y; exact .inl (self _)
  · have eq := Prod.ext (ab.symm.trans ad) h; subst z; exact .inr (.inl (self _))
  · have eq := Prod.ext (ac.symm.trans ad) h; subst z; exact .inr (.inr (self _))

theorem singleton {p : I → I → Prop} (empty : ∀ x y, ¬ p x y) (x : I) :
    AtMost 1 (Path p x) := by
  refine (AtMost.of_list [x]).mono ?_
  intro y h
  cases h with
  | here => simp
  | next _ a => exact (empty _ _ a).elim

theorem scope : (F).Admissible 2 5 2 0 66 (fun _ => 3) := by
  refine ⟨few ω,?_,?_,dense ω,fun _ _ _ _ _ _ => ⟨trivial,trivial⟩,?_,rare ω,origins ω,?_,?_⟩
  · intro t v _ m _
    refine ((AtMost.of_list ([] : List I)).mono ?_).weaken (Nat.zero_le _)
    exact fun u h => (h.2 ⟨h.1.1.symm,.inr h.1.2.2⟩).elim
  · intro t v m big
    exact (big ⟨4,by decide,(AtMost.of_list plan.nodes).mono (fun x _ => plan.all x)⟩).elim
  · intro t x
    exact ⟨1,by decide,singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · intro t x
    exact ⟨1,by decide,singleton (fun _ _ h => h.choose_spec.2.2.2.1 (fun _ _ _ => trivial)) x⟩
  · exact fun _ _ _ _ h => (h (fun _ _ _ => trivial)).elim
end
end Mesh.Channel.Phones
