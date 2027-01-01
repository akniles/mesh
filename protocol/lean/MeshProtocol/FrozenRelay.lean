import MeshProtocol.CohortFlood

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d r : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: exclude a first blind pair with common large surviving history. -/
theorem frozenRelay (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ r)
    (time : r+400*Δ ≤ d) (lt : d < H) (win : d ≤ r+T)
    (cap : ∀ x, AtMost h (BlindRow (env.run b) T r x))
    {u : Id} {L : List Id} (nd : L.Nodup) (cls : ∀ x, x ∈ L ↔ (env.run b).network T r u x)
    (big : 400*(h+k) < L.length) {x y j : Id} (mx : x ∈ L) (my : y ∈ L)
    (sx : Stays (env.run b) r d x) (sy : Stays (env.run b) r d y)
    (kn : Layer env b j r x) : Layer env b j d y := by
  let E := env.run b
  let F := Layer env b j
  have keep {s t : Nat} {v : Id} (le : s ≤ t) (m : F s v) : F t v :=
    m.imp_right (fun a => retainID env a le)
  have send {s : Nat} {v w : Id} (lo : r ≤ s) (hi : s+Δ ≤ d) (m : F s v)
      (links : ∀ t, r ≤ t → t ≤ d → E.linked t v w) : F (s+Δ) w := by
    right
    rcases m with eq | mem
    · subst v; exact (stored E (reverseLink E (links _ (by omega) hi))).2
    exact relayID env mem (fun t l g => links t (lo.trans l) (g.trans hi))
  have maj := frozenMajority ok adm pctOk positive delay age (show r ≤ d by omega)
    lt win cap nd cls big
  let t := fun s : Nat => r+s*Δ
  have nextT (s) : t (s+1) = t s + Δ := by simp [t,Nat.succ_mul,Nat.add_assoc]
  have span (s : Nat) (hs : s ≤ 400) : r ≤ t s ∧ t s ≤ d := by
    have bound := Nat.mul_le_mul_right Δ hs
    unfold t; omega
  obtain ⟨A,na,ma,largeA⟩ := maj (fun s v => Stays E r d v ∧ F (t s) v)
    ⟨x,mx,sx,by simpa [t,F] using kn⟩ (fun _ _ m => m.1)
    (by intro s v _ m; exact ⟨m.1,keep (by rw [nextT]; omega) m.2⟩)
    (by
      intro s v w hs m sw links
      rw [nextT]
      exact ⟨sw,send (span s (by omega)).1 (by rw [← nextT]; exact (span _ (by omega)).2) m.2 links⟩)
  by_contra miss
  have rev (s : Nat) (hs : s < 200) : t (400-s) = t (400-(s+1)) + Δ := by
    rw [← nextT,show 400-(s+1)+1 = 400-s by omega]
  obtain ⟨B,nb,mb,largeB⟩ := maj (fun s v => Stays E r d v ∧ ¬ F (t (400-s)) v)
    ⟨y,my,sy,fun m => miss (keep (span 400 le_rfl).2 m)⟩ (fun _ _ m => m.1)
    (by
      intro s v hs m
      exact ⟨m.1,fun a => m.2 (keep (by rw [rev s hs]; omega) a)⟩)
    (by
      intro s v w hs m sw links
      refine ⟨sw,fun a => m.2 ?_⟩
      rw [rev s hs]
      exact send (span _ (by omega)).1 (by rw [← rev s hs]; exact (span _ (by omega)).2)
        a (fun z l g => reverseLink E (links z l g)))
  have uniq : (A ++ B).Nodup := List.nodup_append.mpr ⟨na,nb,by
    rintro v a w c rfl
    exact (mb _ c).2.2 (ma _ a).2.2⟩
  have total : (A ++ B).length ≤ L.length := by
    apply uniq.length_le_of_subset
    intro v m
    exact (List.mem_append.mp m).elim (fun a => (ma v a).1) (fun c => (mb v c).1)
  rw [List.length_append] at total
  omega

end Mesh.Replay
