import MeshProtocol.AnchorLoss

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d r e : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: contraction at first blindness. Fix representatives before varying
origins. If no contributor exists, both placeholders are unused. -/
theorem originCover (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ r)
    (size : 400*(h+k) < n₀) (time : r+400*(h+k)*Δ+400*Δ ≤ e)
    (ed : e < d) (lt : d < H) (win : d ≤ r+T) (quiet : ∀ n, d < r + W n)
    (cap : ∀ t, r ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    (x : Id) :
    let E := env.run b
    ∃ u v, ∀ j w, E.Contributor T r d x w → Layer env b j r w →
      (E.Contributor T r d x u ∧ Layer env b j e u) ∨
      (E.Contributor T r d x v ∧ Layer env b j e v) := by
  classical
  let E := env.run b
  let C := E.Contributor T r d x
  have move {u w j} (cu : C u) (cw : C w) (kn : Layer env b j r w)
      (p : E.Bonded T r u w) : C u ∧ Layer env b j e u := by
    exact ⟨cu,oldPair ok adm pctOk positive delay age size time (by omega) (by omega)
      (fun t l g => cap t l (by omega)) (fun t l => prior t (by omega)) p.symm
      (fun t l g => cw.2.1 t l (by omega)) (fun t l g => cu.2.1 t l (by omega)) kn⟩
  by_cases seed : ∃ u, C u
  · obtain ⟨u,cu⟩ := seed
    by_cases second : ∃ v, C v ∧ ¬ E.Bonded T r u v
    · obtain ⟨v,cv,sep⟩ := second
      have ex : ∃ n, E.AtMostNodes T n d := by
        refine ⟨Fintype.card Id,?_⟩
        intro t _ z L nd _
        simpa [List.toFinset_card_of_nodup nd] using (Finset.card_le_univ L.toFinset)
      have sz : E.SizeAt T d (Nat.find ex) := ⟨Nat.find_spec ex,fun _ m => Nat.find_min' ex m⟩
      refine ⟨u,v,?_⟩
      intro j w cw kn
      exact (two_origin_cover (adm b).2.2.2.2.2.2.2 (show r ≤ d by omega) (quiet _) sz cu cv sep w cw).imp
        (move cu cw kn) (move cv cw kn)
    refine ⟨u,u,?_⟩
    intro j w cw kn
    exact .inl (move cu cw kn (Classical.byContradiction fun z => second ⟨w,cw,z⟩))
  exact ⟨x,x,fun _ w cw => (seed ⟨w,cw⟩).elim⟩

end Mesh.Replay
