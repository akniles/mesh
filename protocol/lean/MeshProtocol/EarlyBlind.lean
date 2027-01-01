import MeshProtocol.BlindFront
import MeshProtocol.ReplayCost
import MeshProtocol.Cone

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct d : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: earlyLearn. Project even indirect returns to the introductions
at least T ticks old, not to all contacts at the observation tick. -/
theorem contactProject (P : Id → Prop)
    (step : ∀ s u v, s+T ≤ d → (env.run b).contact s u v → (P u ↔ P v))
    {x y : Id} (bond : (env.run b).Bonded T d x y) : P x ↔ P y := by
  let E := env.run b
  have cone {t : Nat} {u v : Id} (le : t+T ≤ d) (m : v ∈ E.cone t u) : P u ↔ P v := by
    classical
    induction t generalizing u v with
    | zero => simp [Execution.cone] at m; subst v; rfl
    | succ t ih =>
      rw [Execution.cone,List.mem_append,List.mem_flatMap] at m
      rcases m with c|⟨z,l,r⟩
      · have near : E.Near (t+1) u (.contact v) := of_decide_eq_true (List.mem_filter.mp c).2
        exact near.elim (step _ _ _ le) (fun h => (step _ _ _ le h).symm)
      exact (ih (by omega) l).trans (ih (by omega) r)
  suffices ∀ t ≤ d, ∀ u v, E.Bonded T t u v → (P u ↔ P v) from this d le_rfl x y bond
  intro t le u v h
  induction h with
  | self => rfl
  | contact c _ => exact step _ _ _ le c
  | back l _ _ _ _ => exact cone (by omega) ((E.coneSafety (noGuess E) _).1 _ _ l)
  | keep _ _ _ ih => exact ih (by omega)
  | symm _ ih => exact (ih le).symm
  | trans _ _ i j => exact (i le).trans (j le)

theorem earlySmall (adm : env.Admissible k T n₀ a f pct W) (early : d ≤ 2*T) (x : Id) :
    ∃ n < n₀, AtMost n ((env.run b).network T d x) := by
  let E := env.run b
  obtain ⟨n,lt,cap⟩ := (adm b).2.2.2.2.2.1 T x
  refine ⟨n,lt,fun L nd all => cap L nd ?_⟩
  intro y m
  refine (contactProject (E.FreshGroup T T x) ?_ (all y m)).mp .here
  intro s u v le c
  have pos : 0 < s := Nat.pos_of_ne_zero fun eq => E.nobody u (eq ▸
    (E.allowed_online ((adm b).2.2.2.2.2.2.1 s u v c s le_rfl (by omega))).1)
  have fresh (w : Id) : ¬ E.Settled T s w := fun st => E.nobody w (st 0 (by omega) (by omega))
  exact ⟨fun g => .next g ⟨s,by omega,by omega,.inl c,fresh _,fresh _⟩,
    fun g => .next g ⟨s,by omega,by omega,.inr c,fresh _,fresh _⟩⟩

/-- Parent earlyLearn. Matured introductions persist even beyond their
own deadlines in the first two rounds. -/
theorem earlyEdge (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (early : d ≤ 2*T) (lt : d < H) {s : Nat} {u v : Id} (le : s+T ≤ d)
    (c : (env.run b).contact s u v) :
    (env.run b).Bonded T d u v ∧ ∀ t, d-T+Δ ≤ t → t ≤ d → (env.run b).linked t u v := by
  let E := env.run b
  have st := (adm b).2.2.2.2.2.2.1
  have ne := (E.allowed_online (st s u v c s le_rfl (by omega))).2
  have carry (i) (l : s+T ≤ i) (g : i ≤ d) : E.Bonded T i u v ∧ ∀ t, s ≤ t → t ≤ i → E.allowed t u v := by
    induction i,l using Nat.le_induction with
    | base => exact ⟨st.bond E c,st s u v c⟩
    | succ i _ ih =>
      obtain ⟨p,h⟩ := ih (by omega)
      have av := (adm b).2.2.2.2.1 i u v p ne (earlySmall adm (by omega) v)
      refine ⟨p.keep (E.allowed_online av).1 (E.allowed_online (E.allowed_symm av)).1,?_⟩
      intro t l z
      by_cases a : t ≤ i
      · exact h t l a
      rwa [show t = i+1 by omega]
  obtain ⟨p,h⟩ := carry d le le_rfl
  refine ⟨p,fun t l g => ?_⟩
  have z := ok.matures (T := t-s) (by omega) s (by omega) u v (.inl c) (fun i a b => h i a (by omega))
  rwa [show s+(t-s) = t by omega] at z

/-- The first two rounds need neither a prior row cap nor an assumed
aged path. Each relay delay adds a distinct final class member. -/
theorem earlyLearn (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (early : d ≤ 2*T) (lt : d < H) (age : T ≤ d) (time : Δ+n₀*Δ+Δ+Δ ≤ T)
    {x y : Id} (bond : (env.run b).Bonded T d x y) : Layer env b x (d-Δ-Δ) y := by
  let E := env.run b
  let t := fun i : Nat => d-T+Δ+i*Δ
  have span (i) (l : i ≤ n₀) : d-T+Δ ≤ t i ∧ t i + Δ + Δ ≤ d := by
    have := Nat.mul_le_mul_right Δ l
    unfold t; omega
  by_contra miss
  have grow (i) (l : i ≤ n₀) : ∃ L : List Id, L.Nodup ∧ i < L.length ∧
      ∀ u ∈ L, E.Bonded T d x u ∧ Layer env b x (t i) u := by
    induction i with
    | zero =>
      refine ⟨[x],by simp,by simp,?_⟩
      simp only [List.mem_singleton]
      rintro u rfl; exact ⟨bond.trans bond.symm,.inl rfl⟩
    | succ i ih =>
      obtain ⟨L,nd,len,all⟩ := ih (by omega)
      have eq : t (i+1) = t i + Δ := by simp [t,Nat.succ_mul,Nat.add_assoc]
      suffices ∃ v, v ∉ L ∧ E.Bonded T d x v ∧ Layer env b x (t (i+1)) v by
        obtain ⟨v,out,hv⟩ := this
        refine ⟨v::L,List.nodup_cons.mpr ⟨out,nd⟩,by simp; omega,?_⟩
        intro w m
        rcases List.mem_cons.mp m with rfl | m
        · exact hv
        exact ⟨(all w m).1,(all w m).2.imp_right fun h => retainID env h (by omega)⟩
      by_contra no
      let P := fun u => E.Bonded T d x u ∧ Layer env b x (t i) u
      have lo := (span i (by omega)).1
      have hi := (span (i+1) l).2
      have go (u v) (p : E.Bonded T d u v)
          (edge : ∀ r, d-T+Δ ≤ r → r ≤ d → E.linked r u v) (pu : P u) : P v := by
        have bv := pu.1.trans p
        by_cases m : v ∈ L
        · exact all v m
        apply False.elim; apply no
        refine ⟨v,m,bv,.inr ?_⟩
        rcases pu.2 with z|mem
        · subst u; exact (stored E (reverseLink E (edge (t (i+1)) (by omega) (by omega)))).2
        rw [eq]; exact relayID env mem (fun r a b => edge r (by omega) (by omega))
      have py : P y := by
        refine (contactProject P ?_ bond).mp ⟨bond.trans bond.symm,.inl rfl⟩
        intro s u v le c
        obtain ⟨p,h⟩ := earlyEdge ok adm early lt le c
        exact ⟨go u v p h,go v u p.symm (fun r a b => reverseLink E (h r a b))⟩
      exact miss (py.2.imp_right fun m => retainID env m (by omega))
  obtain ⟨L,nd,len,all⟩ := grow n₀ le_rfl
  obtain ⟨n,l,cap⟩ := earlySmall (b := b) adm early x
  have := cap L nd (fun u m => (all u m).1)
  omega

end Mesh.Replay
