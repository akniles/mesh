import MeshProtocol.BlindOrigins

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ T n₀ d : Nat}
  {E : Execution (proto Id q) Δ}

/-- Parent: blindSplit. Avoid both anchors' possible settlement changes
by choosing a common slot. The two components may coincide. -/
theorem settlementSlot (join : E.JoinWindow T n₀) (x y : Id) (start width : Nat)
    (lo : d-T ≤ start) (fit : start + (2*n₀)*width ≤ d) :
    ∃ e, start ≤ e ∧ e + width ≤ start + (2*n₀)*width ∧
      ∀ u, (Path (E.MixedEdge T (d-T)) x u ∨ Path (E.MixedEdge T (d-T)) y u) →
        E.Settled T (e+width) u → E.Settled T e u := by
  classical
  let P := fun u => Path (E.MixedEdge T (d-T)) x u
  let Q := fun u => Path (E.MixedEdge T (d-T)) y u
  obtain ⟨m,hm,cm⟩ := join.1 (d-T) x
  obtain ⟨n,hn,cn⟩ := join.1 (d-T) y
  by_contra no
  have grow (i : Nat) (le : i ≤ 2*n₀) : ∃ L : List Id, L.Nodup ∧ i = L.length ∧
      ∀ u ∈ L, (P u ∨ Q u) ∧ ∃ t, start ≤ t ∧ t ≤ start+i*width ∧ E.Settled T t u := by
    induction i with
    | zero => exact ⟨[],by simp⟩
    | succ i ih =>
      obtain ⟨L,nd,len,all⟩ := ih (by omega)
      have top := Nat.mul_le_mul_right width le
      rw [Nat.succ_mul] at top
      have bad : ¬ ∀ u, (P u ∨ Q u) → E.Settled T (start+i*width+width) u →
          E.Settled T (start+i*width) u := fun h => no ⟨_,by omega,by omega,h⟩
      push Not at bad
      obtain ⟨u,mem,st,ns⟩ := bad
      have fresh : u ∉ L := by
        intro h
        obtain ⟨t,a,b,s⟩ := (all u h).2
        apply ns
        intro j l g
        rcases Nat.le_total j t with z|z
        · exact s j z (by omega)
        exact st j (by omega) (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc]
      refine ⟨u::L,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [len],?_⟩
      intro v h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨mem,_,by omega,le_rfl,st⟩
      obtain ⟨a,t,b,c,s⟩ := all v h
      exact ⟨a,t,b,by omega,s⟩
  obtain ⟨L,nd,len,all⟩ := grow (2*n₀) le_rfl
  have a := cm (L.filter fun u => decide (P u)) (nd.filter _) (by
    intro u h; exact of_decide_eq_true (List.mem_filter.mp h).2)
  have b := cn (L.filter fun u => !decide (P u)) (nd.filter _) (by
    intro u h
    obtain ⟨l,g⟩ := List.mem_filter.mp h
    exact (all u l).1.resolve_left (by simpa using g))
  have split := filter_split (fun u => decide (P u)) L
  omega

end Mesh.Replay
