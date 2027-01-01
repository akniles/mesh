import MeshProtocol.ChannelFlood

namespace Mesh.Channel.Block
open Sync

/-- The strict bound on mixed groups already excludes n₀ ≤ 1 even offline. -/
theorem threshold {I M : Type} {P : Machine I Unit M} {Δ T n : Nat}
    (F : Run P Δ T) (x : I) (j : F.JoinWindow n) : 1 < n := by
  obtain ⟨k,b,h⟩ := j.1 0 x
  have a : 1 ≤ k := h [x] (by simp) (by intro y hy; cases List.mem_singleton.mp hy; exact .here _)
  omega

theorem expiry (ω : Tape Bool) (q : Nat → Nat) :
    let F := Sync.run (plan 2) Flood.agent ω
    F.Admissible 2 3 1 0 100 q ∧ F.Near 1 false (.broken true) ∧
    F.toTrace.ChannelAt 2 2 false true ∧ F.bond 2 false true ∧ ¬ F.bond 1 false true ∧
    Path (F.linked 2) false true := by
  obtain ⟨l,b,_,e⟩ := Flood.genuine ω 0
  have g := onset Flood.agent ω 2
  exact ⟨scope _ _ _ _ (by decide) _,⟨l,trivial,trivial,b⟩,
    ⟨0,by decide,by decide,.inl ⟨rfl,rfl,rfl⟩⟩,g.1,g.2.resolve_left (by decide),
    .next (.here false) e⟩

theorem maturity (ω : Tape Bool) (m : Nat) :
    let F := Sync.run (plan (m+1)) Flood.agent ω
    F.bond (m+1) false true ∧ F.linked (m+1) false true := by
  exact ⟨(onset _ ω _).1,(Flood.one (Sync.run (plan (m+1)) Flood.agent ω) rfl
    ⟨0,Nat.zero_le m,by omega,.inl ⟨rfl,rfl,rfl⟩⟩ (fun _ _ _ => Bool.false_ne_true)).2⟩
end Mesh.Channel.Block
