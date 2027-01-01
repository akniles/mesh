import MeshProtocol.ChannelGrace
namespace Mesh.Channel.Batch
open Flood
variable (ω : Sync.Tape Bool)
local notation "Y" => Batch.run (Block.plan 3) agent ω

theorem boundary : (Y).Admissible 2 3 1 0 100 (fun _ => 9) ∧
    (Y).Near 2 false (.broken true) ∧ ¬ (Y).linked 3 false true ∧
    ¬ (Y).linked 4 false true ∧ Attempt (Y) 2 5 false true ∧ (Y).linked 5 false true := by
  have retryAt (s : Nat) (hs : s ≤ 3) : Attempt (Y) s (due 3 s) false true := by
    have ch : (Y).toTrace.ChannelAt 3 s false true := ⟨0,by omega,by omega,.inl ⟨rfl,rfl,rfl⟩⟩
    have kn : (true,()) ∈ (Y).mem (s+1) false := by
      rw [(active (Y) (t:=s) (u:=false) trivial).1]
      exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨_,((Y).external _ _ _ _).mpr ⟨ch,rfl⟩,List.mem_singleton_self _⟩))))
    obtain ⟨i,d,c,f,_⟩ := ready (Y) kn (fun _ _ _ => Bool.false_ne_true)
    have e := (doneAt (Block.plan 3) agent ω false s i d f).1
    exact ⟨i,c,e.symm ▸ f⟩
  have two : Attempt (Y) 2 5 false true := retryAt 2 (by decide)
  refine ⟨scope agent ω 3 3 (by decide) _,⟨installed (Y) (retryAt 1 (by decide)),trivial,trivial,
    rfl,Bool.false_ne_true⟩,empty agent ω 3 _ _,?_,two,installed (Y) two⟩
  have no (u : Bool) (s i : Nat) (h : (Y).finish u s i = some 4) : False := by
    have e := (doneAt (Block.plan 3) agent ω u s i 4 h).1
    unfold due at e; split at e <;> omega
  intro h
  obtain ⟨_,_,_,_,z⟩ := ((Y).next 3 false true).mp h
  rcases z with ⟨a,_⟩|⟨s,i,_,⟨_,f⟩|⟨_,f⟩⟩
  · exact empty agent ω 3 _ _ a
  · exact no false s i f
  · exact no true s i f
end Mesh.Channel.Batch
