import MeshProtocol.ChannelGapScope
namespace Mesh.Channel.Gap
open Sync
variable (ω : Tape Bool)
local notation "G" => Gap.run ω 3

theorem boundary (r : Nat) : (G).Admissible 2 3 1 0 100 (fun _ => 4) ∧
    (G).toTrace.Direction 0 5 false true ∧ (G).toTrace.Direction 0 5 true false ∧
    (G).linked 2 false true ∧ (G).Near 2 false (.broken true) ∧
    ¬ (G).linked 3 false true ∧ (G).linked 5 false true ∧
    (∃ i, ((G).acts 2 false)[i]? = some (.call (true,())) ∧ (G).finish false 2 i = some 5) ∧
    ¬ (G).toTrace.Recovery (r*3) 4 := by
  obtain ⟨a,b,c⟩ := counter 1 r 3 4 (fun _ => 4) (by decide) (by decide) (by decide) ω
  refine ⟨a,fun _ _ _ => Bool.false_ne_true,fun _ _ _ => Bool.false_ne_true.symm,b.1,b,
    empty ω 3 _ _,restored ω 3 Bool.false_ne_true,?_,c⟩
  have kn := Flood.remembered (G) (r:=2) (u:=false) (v:=true) b.1 (show 2 < 2+1 by decide)
  obtain ⟨i,_,h,_⟩ := Flood.ready (G) kn (fun _ _ _ => Bool.false_ne_true)
  exact ⟨i,h,ite_eq_left ⟨.inr rfl,true,h,Bool.false_ne_true⟩⟩
end Mesh.Channel.Gap
