import MeshProtocol.FrozenRelay

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d r : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: localize first blindness to recent mergers. While a target is
missed every early class is small, so no learner can leave it. -/
theorem oldPair (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ r)
    (size : 400*(h+k) < n₀) (time : r+400*(h+k)*Δ+400*Δ ≤ d) (lt : d < H)
    (win : d ≤ r+T)
    (cap : ∀ t, r ≤ t → t ≤ d → ∀ v, AtMost h (BlindRow (env.run b) T t v))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    {x y j : Id} (bond : (env.run b).Bonded T r x y)
    (sx : Stays (env.run b) r d x) (sy : Stays (env.run b) r d y)
    (kn : Layer env b j r x) : Layer env b j d y := by
  classical
  let E := env.run b
  let N := 400*(h+k)
  let F := Layer env b j
  have keep {s t : Nat} {v : Id} (le : s ≤ t) (m : F s v) : F t v :=
    m.imp_right (fun a => retainID env a le)
  have xy (t) (l : r ≤ t) (g : t ≤ d) : E.Bonded T t x y := by
    induction t, l using Nat.le_induction with
    | base => exact bond
    | succ t l ih => exact (ih (by omega)).keep (sx _ (by omega) g) (sy _ (by omega) g)
  by_contra miss
  have small (t) (l : r ≤ t) (g : t+400*Δ ≤ d) : AtMost N (E.network T t x) := by
    let L := (Finset.univ : Finset Id).toList.filter fun v => decide (E.network T t x v)
    have nd : L.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
    have cls (v) : v ∈ L ↔ E.network T t x v := by simp [L]
    have pair := xy t l (by omega)
    by_cases big : N < L.length
    · exact (miss (frozenRelay ok adm pctOk positive delay (age.trans l) g lt (by omega)
        (cap t l (by omega)) nd cls big ((cls x).mpr (pair.trans pair.symm)) ((cls y).mpr pair)
        (fun z a => sx z (l.trans a)) (fun z a => sy z (l.trans a)) (keep l kn))).elim
    intro D dup all
    exact (dup.length_le_of_subset (fun {v} m => (cls v).mpr (all v m))).trans (by omega)
  have carry {s t : Nat} (l : r ≤ s) (st : s ≤ t) (g : t+400*Δ ≤ d) {v : Id}
      (a : E.Bonded T s x v) : E.Bonded T t x v := by
    induction t, st using Nat.le_induction with
    | base => exact a
    | succ t st ih =>
      have p := ih (by omega)
      by_cases eq : v = x
      · subst v; have z := xy (t+1) (by omega) (by omega); exact z.trans z.symm
      have av := (adm b).2.2.2.2.1 t v x p.symm eq ⟨N,size,small t (by omega) (by omega)⟩
      exact p.keep (sx _ (by omega) (by omega)) (E.allowed_online av).1
  let t := fun s : Nat => r+s*Δ
  have span (s) (a : s ≤ N) : r ≤ t s ∧ t s + 400*Δ ≤ d := by
    have bound := Nat.mul_le_mul_right Δ a
    change r+N*Δ+400*Δ ≤ d at time
    unfold t; omega
  have grow (s) (a : s ≤ N) : ∃ L : List Id, L.Nodup ∧ s < L.length ∧
      ∀ v ∈ L, E.Bonded T (t s) x v ∧ F (t s) v := by
    induction s with
    | zero =>
      refine ⟨[x],by simp,by simp,?_⟩
      simp only [List.mem_singleton,t,Nat.zero_mul,Nat.add_zero]
      rintro v rfl; exact ⟨bond.trans bond.symm,kn⟩
    | succ s ih =>
      obtain ⟨L,nd,len,all⟩ := ih (by omega)
      obtain ⟨l,g⟩ := span (s+1) a
      have eq : t (s+1) = t s + Δ := by simp [t,Nat.succ_mul,Nat.add_assoc]
      have old (v) (m : v ∈ L) := carry (span s (by omega)).1 (show t s ≤ t (s+1) by omega) g (all v m).1
      suffices ∃ v, v ∉ L ∧ E.Bonded T (t (s+1)) x v ∧ F (t (s+1)) v by
        obtain ⟨v,out,hv⟩ := this
        refine ⟨v::L,List.nodup_cons.mpr ⟨out,nd⟩,by simp; omega,?_⟩
        intro w m
        rcases List.mem_cons.mp m with rfl | m
        · exact hv
        exact ⟨old w m,keep (by omega) (all w m).2⟩
      by_contra no
      let P := fun v => E.Bonded T (t (s+1)) x v ∧ F (t s) v
      have step : ∀ {u v}, Aged E T (t (s+1)) u v → P u → P v := by
        intro u v e pu
        have bv := pu.1.trans e.1
        refine ⟨bv,?_⟩
        by_cases m : v ∈ L
        · exact (all v m).2
        apply False.elim; apply no
        refine ⟨v,m,bv,.inr ?_⟩
        rcases pu.2 with z | mem
        · subst u; exact (stored E (reverseLink E (e.2 _ (by omega) le_rfl))).2
        rw [eq]
        exact relayID env mem (fun z a b => e.2 z (by omega) (by omega))
      have p := xy _ l (by omega)
      exact miss (keep (by omega) (Path.keeps (P := P) step (prior _ (by omega) x y p)
        ⟨p.trans p.symm,keep (span s (by omega)).1 kn⟩).2)
  obtain ⟨L,nd,len,all⟩ := grow N le_rfl
  exact Nat.not_le_of_lt len (small _ (span N le_rfl).1 (span N le_rfl).2 L nd (fun v m => (all v m).1))

end Mesh.Replay
