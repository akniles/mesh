import MeshProtocol.BlindOrigins

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d r : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: two-origin contraction. Only small historical classes can lack
an informed contributor at the frozen tick. -/
theorem holderLoss (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ r)
    (rd : r < d) (lt : d < H) (win : d ≤ r+T)
    (cap : ∀ t, r ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {x u : Id} (st : (env.run b).Settled T r u) (kn : Layer env b x (r-Δ) u)
    (pu : Past (env.run b) T d x r u) :
    let E := env.run b
    (∃ v, E.Contributor T r d x v ∧ Layer env b x r v) ∨
    (¬ Stays E r d u ∧ AtMost (200*(k+h+h+200*(k+h)/pct)) (E.network T r u)) := by
  let E := env.run b
  by_cases live : Stays E r d u
  · exact .inl ⟨u,⟨st,live,pu.liftBond (.self (live r le_rfl rd.le)) live⟩,
      kn.imp_right fun z => retainID env z (by omega)⟩
  apply or_iff_not_imp_left.mpr
  intro no
  refine ⟨live,?_⟩
  have deny (v) (edge : E.Bonded T r u v) (sv : Stays E r d v) : ¬ Layer env b x r v := by
    intro m
    have settled : E.Settled T r v := by
      rcases bondSettled edge with eq|z
      · exact eq ▸ st
      exact z.2
    exact no ⟨v,⟨settled,sv,pu.liftBond edge sv⟩,m⟩
  intro L nd all
  by_contra! long
  have big : L.length ≤ pct*L.length := by simpa using Nat.mul_le_mul_right L.length positive
  have nn := Nat.zero_le (200*(k+h)/pct)
  have nh := Nat.zero_le h
  have nk := Nat.zero_le k
  obtain ⟨v,edge,sv⟩ := cohortAnchor ok adm pctOk delay age rd.le lt win cap pu nd all (by omega)
  apply wholeProgress (n := 0) ok adm pctOk positive delay age rd lt win cap pu kn edge
    (deny _ edge sv) nd all (by omega)
  intro M _ mem
  cases M with
  | nil => exact le_rfl
  | cons w M =>
    obtain ⟨e,s,_,_,m⟩ := mem w (by simp)
    exact (deny w e s (.inr m)).elim

theorem anchorLoss (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ r)
    (rd : r < d) (lt : d < H) (win : d ≤ r+T)
    (time : d-T+Δ+n₀*Δ+Δ ≤ r)
    (cap : ∀ t, r ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {x y : Id} (pair : (env.run b).Bonded T d x y) (stay : Stays (env.run b) (r-Δ) d x)
    (miss : ¬ Layer env b x r y) :
    let E := env.run b
    (∃ v, E.Contributor T r d x v ∧ Layer env b x r v) ∨
    ∃ u, E.Settled T r u ∧ Layer env b x (r-Δ) u ∧ Past E T d x r u ∧
      ¬ Stays E r d u ∧ AtMost (200*(k+h+h+200*(k+h)/pct)) (E.network T r u) := by
  obtain ⟨u,st,kn,pu⟩ := blindAnchor (e := r-Δ) ok join lt rd.le (by omega) (by omega) pair
    (fun j a b => stay j (by omega) b) miss
  exact (holderLoss ok adm pctOk positive delay age rd lt win cap st kn pu).imp_right
    fun m => ⟨u,st,kn,pu,m⟩

/-- Parent: align the two origins. A departing holder hands off by its
last online tick, but the new contributor need not have settled at r. -/
theorem anchorHandoff (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ r)
    (rd : r < d) (lt : d < H) (win : d ≤ r+T)
    (time : d-T+Δ+n₀*Δ+Δ ≤ r) (size : 200*(k+h+h+200*(k+h)/pct) < n₀)
    (cap : ∀ t, r ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {x y : Id} (pair : (env.run b).Bonded T d x y) (stay : Stays (env.run b) (r-Δ) d x)
    (miss : ¬ Layer env b x r y) :
    let E := env.run b
    ∃ t, r ≤ t ∧ t < d ∧ (∃ v, E.Contributor T t d x v ∧ Layer env b x t v) ∧
      (t = r ∨ ∃ u, E.Settled T r u ∧ Layer env b x (r-Δ) u ∧ Stays E r t u ∧
        Past E T d x t u ∧ ¬ E.online (t+1) u ∧ ¬ ∃ n < n₀, AtMost n (E.network T t u)) := by
  let E := env.run b
  rcases anchorLoss ok adm join pctOk positive delay age rd lt win time cap pair stay miss with
    found | ⟨u,st,kn,pu,gone,_⟩
  · exact ⟨r,le_rfl,rd,found,.inl rfl⟩
  obtain ⟨t,l,g,on,off,big,v,edge,next,p⟩ := pu.depart adm (.self (st r le_rfl (by omega))) rd.le gone
  have pt := (p.prev next edge.onlineLeft).peer edge
  have settled : E.Settled T t u := by
    intro j a b
    rcases Nat.le_total r j with z|z
    · exact on j z a
    exact st j z (by omega)
  refine ⟨t,l,g,?_,.inr ⟨u,st,kn,on,pt,off,big⟩⟩
  exact (holderLoss ok adm pctOk positive delay (age.trans l) g lt (by omega)
    (fun j a => cap j (l.trans a)) settled (kn.imp_right fun z => retainID env z (by omega)) pt).resolve_right
      fun z => big ⟨_,size,z.2⟩

end Mesh.Replay
