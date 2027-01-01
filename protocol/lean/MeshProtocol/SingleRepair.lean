import MeshProtocol.SingleReturn

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)
  {k T n₀ a f pct s : Nat} {W : Nat → Nat} {b : Randomness Id} {x y : Id}

/-- Parent: exclude a surviving, replayable crossing in wakeLoss. -/
theorem singleReturnRepair (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (time : 2*n₀*Δ ≤ T) (pctOk : pct ≤ 100) (threshold : 200*k < pct*n₀)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) x z → ¬ (env.run b).online s z)
    (bond : (env.run b).Bonded T (s+1+T) x y)
    (edge : WakeEdge env b (s+1) T x y)
    (ox : (env.run b).online (s+1+T+1) x) (oy : (env.run b).online (s+1+T+1) y)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (replay : (env.run (select fun i j => i = x ∧ j = y)).Bonded T (s+1+T) x y)
    (large : ¬ ∃ n < n₀, AtMost n ((env.run (select fun i j => i = x ∧ j = y)).network T (s+1+T) y))
    (C : Id → Prop) (closed : ∀ i j, (env.run b).linked (s+1+T+1) i j → (C i ↔ C j)) :
    C x ↔ C y := by
  classical
  let E := env.run b
  let R := fun i j => i = x ∧ j = y
  let N := (env.run (select R)).network T (s+1+T) y
  let U := fun z => E.Bonded T (s+1+T) x z ∧ E.online (s+1+T+1) z
  have ux : U x := ⟨.self bond.onlineLeft,ox⟩
  have uy : U y := ⟨bond,oy⟩
  have online : ∀ z, N z → E.online (s+1+T+1) z := by
    intro z hz
    suffices U z from this.2
    refine (resetCut env (ω := b) U R (fun i h => off i h.1) ?_ ?_ hz (by omega) le_rfl).mp uy
    · intro i j c
      have ij := StableContacts.bond E (adm b).2.2.2.2.2.2.1 c
      have both (m : E.Bonded T (s+1+T) x i) := by
        have av := ((E.link_next _ _ _).mp (wakeContact env adm pos off m c (bits i j) delay)).1
        exact And.intro (E.allowed_online av).1 (E.allowed_online (E.allowed_symm av)).1
      exact ⟨fun h => ⟨h.1.trans ij,(both h.1).2⟩,fun h =>
        ⟨h.1.trans ij.symm,(both (h.1.trans ij.symm)).1⟩⟩
    · rintro _ _ ⟨rfl,rfl⟩; exact iff_of_true ux uy
  have cut (P : Id → Prop) (cl : ∀ i j, E.linked (s+1+T+1) i j → (P i ↔ P j))
      (u v : Id) (hu : N u) (hv : N v) (pu : P u) (pv : ¬ P v) : False := by
    let L := (Finset.univ : Finset Id).toList
    let A := L.filter fun i => decide (N i ∧ P i)
    let B := L.filter fun i => decide (N i ∧ ¬ P i)
    have ma (i) : i ∈ A ↔ N i ∧ P i := by simp [A,L]
    have mb (i) : i ∈ B ↔ N i ∧ ¬ P i := by simp [B,L]
    have na : A.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
    have nb : B.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
    have cover : ∀ i, N i ↔ i ∈ A ∨ i ∈ B := by intro i; rw [ma,mb]; tauto
    have big : n₀ ≤ A.length+B.length := by
      by_contra! h
      apply large
      refine ⟨_,h,?_⟩
      intro l nd all
      rw [← List.length_append]
      exact nd.length_le_of_subset (fun i m => List.mem_append.mpr ((cover i).mp (all i m)))
    have cross (F G : List Id) (nf : F.Nodup) (ng : G.Nodup) (d : ∀ i ∈ F, i ∉ G)
        (co : ∀ i, N i ↔ i ∈ F ∨ i ∈ G) (ne : 0 < F.length) (w : n₀ ≤ G.length+G.length) :
        ∃ i ∈ F, ∃ j ∈ G, E.linked (s+1+T+1) i j := by
      have le := Nat.mul_le_mul_left pct w
      rw [Nat.mul_add] at le
      refine mixedReplayRepair env adm pos delay pctOk (select R) y F G nf ng d co ne (by omega)
        (fun i m => online i ((co i).mpr (.inl m))) bits last ?_
      intro i mi j mj _
      obtain ⟨n,lt,r⟩ := singleRoutes env adm pos off bond edge ((co j).mpr (.inr mj)) ((co i).mpr (.inl mi))
      exact ⟨n,by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right Δ lt).trans time,r⟩
    have dis : ∀ i ∈ A, i ∉ B := fun i h g => ((mb i).mp g).2 ((ma i).mp h).2
    by_cases small : A.length ≤ B.length
    · obtain ⟨i,hi,j,hj,l⟩ := cross A B na nb dis cover
        (List.length_pos_of_mem ((ma u).mpr ⟨hu,pu⟩)) (by omega)
      exact ((mb j).mp hj).2 ((cl i j l).mp ((ma i).mp hi).2)
    obtain ⟨i,hi,j,hj,l⟩ := cross B A nb na (fun i h g => dis i g h)
      (fun i => (cover i).trans or_comm) (List.length_pos_of_mem ((mb v).mpr ⟨hv,pv⟩)) (by omega)
    exact ((mb i).mp hi).2 ((cl i j l).mpr ((ma j).mp hj).2)
  have nx : N x := replay.symm
  have ny : N y := replay.symm.trans replay
  exact ⟨fun h => Classical.byContradiction (cut C closed x y nx ny h),
    fun h => Classical.byContradiction (cut C closed y x ny nx h)⟩
end Mesh.Replay
