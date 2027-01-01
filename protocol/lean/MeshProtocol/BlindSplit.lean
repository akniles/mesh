import MeshProtocol.AnchorLoss
import MeshProtocol.BlindCohort

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d r e : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: lateBlind. Contract at e, not at the later settlement tick r.
Even departing anchors are separated at e. Only surviving old ones cover. -/
theorem blindSplitCert (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ e)
    (size : 400*(h+k) < n₀) (early : d-T+Δ+n₀*Δ ≤ e)
    (time : e+400*(h+k)*Δ+400*Δ+n₀*Δ ≤ r)
    (rd : r < d) (lt : d < H) (safe : r ≤ d-Δ-Δ) (quiet : ∀ n, d < e + W n)
    (cap : ∀ t, e ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    {x y : Id} (blind : BlindRow (env.run b) T d x y) :
    let E := env.run b
    ∃ u v, E.Settled T r u ∧ E.Settled T r v ∧ Past E T d x r u ∧ Past E T d y r v ∧
      Layer env b x e u ∧ Layer env b y e v ∧
      (∀ j, Layer env b j (r-n₀*Δ) u → Layer env b j r x) ∧
      (∀ j, Layer env b j (r-n₀*Δ) v → Layer env b j r y) ∧
      ¬ E.Bonded T e u v ∧
      (E.Settled T e u ∨ Path (E.MixedEdge T (d-T)) x u) ∧
      (E.Settled T e v ∨ Path (E.MixedEdge T (d-T)) y v) ∧
      (E.Settled T e u → E.Settled T e v → Stays E r d u → Stays E r d v →
        ∀ w, E.Contributor T e d x w → E.Bonded T e u w ∨ E.Bonded T e v w) := by
  classical
  let E := env.run b
  have ne := (E.allowed_online (blind.2.1 d (by omega) le_rfl)).2
  have mx : ¬ Layer env b x r y := fun z =>
    blind.2.2.1 (retainID env (z.resolve_left ne) safe)
  have my : ¬ Layer env b y r x := fun z =>
    blind.2.2.2 (retainID env (z.resolve_left (Ne.symm ne)) safe)
  obtain ⟨u,su,gu,ku,pu,bu⟩ := blindRoundTripGap ok join lt rd.le early (by omega) blind.1
    (fun j l g => (E.allowed_online (blind.2.1 j (by omega) g)).1) mx
  obtain ⟨v,sv,gv,kv,pv,bv⟩ := blindRoundTripGap ok join lt rd.le early (by omega) blind.1.symm
    (fun j l g => (E.allowed_online (E.allowed_symm (blind.2.1 j (by omega) g))).1) my
  have sep : ¬ E.Bonded T e u v := by
    intro p
    apply mx; apply bv
    exact oldPair ok adm pctOk positive delay age size (by omega) (by omega) (by omega)
      (fun t l g => cap t l (by omega)) (fun t l => prior t (by omega)) p
      (fun j l g => su j (by omega) (by omega)) (fun j l g => sv j (by omega) (by omega)) ku
  refine ⟨u,v,su,sv,pu,pv,ku,kv,bu,bv,sep,gu,gv,?_⟩
  intro eu ev au av
  have cu : E.Contributor T e d x u := by
    refine ⟨eu,?_,pu.liftBond (.self (su r le_rfl (by omega))) au⟩
    intro j l g
    rcases Nat.le_total j r with z|z
    · exact su j z (by omega)
    exact au j z g
  have cv : E.Contributor T e d x v := by
    refine ⟨ev,?_,blind.1.trans (pv.liftBond (.self (sv r le_rfl (by omega))) av)⟩
    intro j l g
    rcases Nat.le_total j r with z|z
    · exact sv j z (by omega)
    exact av j z g
  have ex : ∃ n, E.AtMostNodes T n d := by
    refine ⟨Fintype.card Id,?_⟩
    intro t _ z L nd _
    simpa [List.toFinset_card_of_nodup nd] using (Finset.card_le_univ L.toFinset)
  have sz : E.SizeAt T d (Nat.find ex) := ⟨Nat.find_spec ex,fun _ m => Nat.find_min' ex m⟩
  exact two_origin_cover (adm b).2.2.2.2.2.2.2 (by omega : e ≤ d) (quiet _) sz cu cv sep

theorem blindSplit (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ e)
    (size : 400*(h+k) < n₀) (early : d-T+Δ+n₀*Δ ≤ e)
    (time : e+400*(h+k)*Δ+400*Δ+n₀*Δ ≤ r)
    (rd : r < d) (lt : d < H) (safe : r ≤ d-Δ-Δ) (quiet : ∀ n, d < e + W n)
    (cap : ∀ t, e ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    {x y : Id} (blind : BlindRow (env.run b) T d x y) :
    let E := env.run b
    ∃ u v, E.Settled T r u ∧ E.Settled T r v ∧ Past E T d x r u ∧ Past E T d y r v ∧
      Layer env b x e u ∧ Layer env b y e v ∧
      (∀ j, Layer env b j (r-n₀*Δ) u → Layer env b j r x) ∧
      (∀ j, Layer env b j (r-n₀*Δ) v → Layer env b j r y) ∧
      ¬ E.Bonded T e u v ∧
      (E.Settled T e u → E.Settled T e v → Stays E r d u → Stays E r d v →
        ∀ w, E.Contributor T e d x w → E.Bonded T e u w ∨ E.Bonded T e v w) := by
  obtain ⟨u,v,s,t,p,q',i,j,l,m,n,_,_,c⟩ := blindSplitCert ok adm join pctOk positive delay age
    size early time rd lt safe quiet cap prior blind
  exact ⟨u,v,s,t,p,q',i,j,l,m,n,c⟩

/-- Parent: lateBlind. Pay for at most 2*n₀ slots, not a population-sized wait. -/
theorem blindSettledSplit (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ e)
    (size : 400*(h+k) < n₀) (early : d-T+Δ+n₀*Δ ≤ e)
    {width : Nat} (time : 400*(h+k)*Δ+400*Δ+n₀*Δ ≤ width)
    (fit : e+2*n₀*width+Δ+Δ ≤ d) (pos : 0 < Δ) (lt : d < H) (quiet : ∀ n, d < e + W n)
    (cap : ∀ t, e ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    {x y : Id} (blind : BlindRow (env.run b) T d x y) :
    let E := env.run b
    ∃ s u v, e ≤ s ∧ s+width ≤ e+2*n₀*width ∧
      E.Settled T s u ∧ E.Settled T s v ∧ E.Settled T (s+width) u ∧ E.Settled T (s+width) v ∧
      Past E T d x (s+width) u ∧ Past E T d y (s+width) v ∧
      Layer env b x s u ∧ Layer env b y s v ∧
      (∀ j, Layer env b j (s+width-n₀*Δ) u → Layer env b j (s+width) x) ∧
      (∀ j, Layer env b j (s+width-n₀*Δ) v → Layer env b j (s+width) y) ∧
      ¬ E.Bonded T s u v ∧
      (Stays E (s+width) d u → Stays E (s+width) d v →
        ∀ w, E.Contributor T s d x w → E.Bonded T s u w ∨ E.Bonded T s v w) := by
  obtain ⟨s,a',z,gap⟩ := settlementSlot (d := d) (join b) x y e width (by omega) (by omega)
  obtain ⟨u,v,su,sv,pu,pv,ku,kv,bu,bv,sep,gu,gv,c⟩ :=
    blindSplitCert (e := s) (r := s+width) ok adm join pctOk positive delay (by omega)
      size (by omega) (by omega) (by omega) lt (by omega) (fun n => (quiet n).trans_le (by omega))
      (fun t l => cap t (by omega)) prior blind
  have eu := gu.elim id (fun m => gap u (.inl m) su)
  have ev := gv.elim id (fun m => gap v (.inr m) sv)
  exact ⟨s,u,v,a',z,eu,ev,su,sv,pu,pv,ku,kv,bu,bv,sep,c eu ev⟩

end Mesh.Replay
