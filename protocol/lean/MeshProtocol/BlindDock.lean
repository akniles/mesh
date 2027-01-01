import MeshProtocol.BlindPorts
import MeshProtocol.BlindSplit

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d e : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: blindDock. A holder may disappear even immediately after the
bond. At its last tick transfer to a carrier surviving the second contraction. -/
theorem departingPair (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ e)
    (size : 400*(h+k) < n₀) (wide : 200*(h+200*(k+h)/pct) < n₀)
    {C : Nat} (cost : C = 400*(h+k)*Δ+400*Δ)
    (time : e+C+C ≤ d) (lt : d < H) (win : d ≤ e+T)
    (cap : ∀ t, e ≤ t → t ≤ d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    {x w v : Id} (edge : (env.run b).Bonded T e w v) (live : Stays (env.run b) e d v)
    (know : Layer env b x (e-Δ) w) : Layer env b x d v := by
  let E := env.run b
  have send {r : Nat} {u : Id} (l : e ≤ r) (g : r ≤ e+C) (uv : E.Bonded T r u v)
      (su : Stays E r (r+C) u) (ku : Layer env b x r u) : Layer env b x d v := by
    have got := oldPair ok adm pctOk positive delay (r := r) (d := r+C) (by omega) size
      (by omega) (by omega) (by omega) (fun i a c => cap i (by omega) (by omega))
      (fun i a => prior i (by omega)) uv su (fun i a c => live i (by omega) (by omega)) ku
    exact got.imp_right fun m => retainID env m (by omega)
  by_cases stays : Stays E e (e+C) w
  · exact send le_rfl (by omega) edge stays (know.imp_right fun m => retainID env m (by omega))
  have atEnd : Past E T (e+C) v (e+C) v := .root
  obtain ⟨r,l,g,on,_,big,_⟩ := (atEnd.rewind (r := e) (by omega)
    (fun i a c => live i a (by omega))).depart adm edge.symm (by omega) stays
  have endp : Past E T r v r v := .root
  have wv := ((endp.rewind l (fun i a c => live i a (by omega))).liftBond edge.symm on).symm
  have p : Past E T d v d v := .root
  have pw := (p.rewind (r := r) (by omega) (fun i a => live i (by omega))).peer wv.symm
  by_contra miss
  have deny : ¬ Layer env b x r v := fun z => miss (z.imp_right fun m => retainID env m (by omega))
  apply big
  refine ⟨_,wide,?_⟩
  intro M nd all
  by_contra! long
  have mul : M.length ≤ pct*M.length := by simpa using Nat.mul_le_mul_right M.length positive
  apply wholeProgress (n := 0) ok adm pctOk positive delay (age.trans l) (by omega) lt
    (by omega) (fun i a c => cap i (by omega) c.le) pw
    (know.imp_right fun m => retainID env m (by omega)) wv deny nd all (by simp only [Nat.add_zero]; omega)
  intro L _ mem
  cases L with
  | nil => exact le_rfl
  | cons u L =>
    obtain ⟨wu,su,_,_,m⟩ := mem u (by simp)
    exact (miss (send l g.le (wu.symm.trans wv) (fun i a c => su i a (by omega)) (.inr m))).elim

/-- Parent: lateBlind. An informed port cannot enter the opposite anchor's
class and remain there for a contraction delay before the reverse relay. -/
theorem blindDock (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ e)
    (size : 400*(h+k) < n₀) (early : d-T+Δ+n₀*Δ ≤ e)
    {width C : Nat} (cost : C = 400*(h+k)*Δ+400*Δ)
    (time : n₀*(C+Δ)+C+C+n₀*Δ ≤ width)
    (fit : e+2*n₀*width+Δ+Δ ≤ d) (pos : 0 < Δ) (lt : d < H) (quiet : ∀ n, d < e + W n)
    (cap : ∀ t, e ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    {x y : Id} (blind : BlindRow (env.run b) T d x y) :
    let E := env.run b
    ∃ s u v t w, e ≤ s ∧ s+width ≤ d-Δ-Δ ∧ s ≤ t ∧ t+C+n₀*Δ ≤ s+width ∧
      E.Settled T s u ∧ E.Settled T s v ∧ ¬ E.Bonded T s u v ∧
      Past E T d x t w ∧ Stays E s t w ∧ Layer env b x t w ∧ ¬ Layer env b y s w ∧
      (E.Contributor T t d x w ∨ ¬ E.Bonded T t u w) ∧
      (∀ j, t ≤ j → j+C+n₀*Δ ≤ s+width → Stays E j (j+C) w → ¬ E.Bonded T j v w) ∧
      t ≤ s+n₀*(C+Δ)+C ∧
      (200*(h+200*(k+h)/pct) < n₀ → ∀ j, t+Δ ≤ j → j+C+C+n₀*Δ ≤ s+width →
        ¬ E.Bonded T j v w) := by
  let E := env.run b
  obtain ⟨s,u,v,lo,hi,su,sv,lu,lv,pu,_,ku,_,bu,bv,sep,_⟩ :=
    blindSettledSplit (width := width) ok adm join pctOk positive delay age size early
      (by omega) fit pos lt quiet cap prior blind
  let r := s+n₀*(C+Δ)
  have win : r+C+C+n₀*Δ ≤ s+width := by unfold r; omega
  have live : Stays E s (s+width) u := fun j _ g => lu j g (by omega)
  have mid : E.Settled T (r+C) u := by
    intro j a c
    exact (Nat.le_total j s).elim (fun l => su j l (by omega)) (fun l => live j l (by omega))
  have on := E.allowed_online (blind.2.1 d (by omega) le_rfl)
  obtain ⟨t,w,l,g,pw,sw,alt,fw,bw⟩ := reserveExchange (s := s) (r := r) ok adm pctOk positive
    delay (by omega) size lt (by omega) (fun j a => cap j (by omega)) prior on.1 cost
    (by omega) su mid (pu.rewind (by omega) (fun j a c => live j (by unfold r at a; omega) c)) le_rfl
  have know := fw x ku
  refine ⟨s,u,v,t,w,lo,by omega,l,by omega,su,sv,sep,pw,sw,know,?_,alt,?_,g,?_⟩
  · intro got
    have hit := bu y ((bw y got).imp_right fun m => retainID env m (by omega))
    exact blind.2.2.2 (retainID env (hit.resolve_left (Ne.symm on.2)) (by omega))
  swap
  · intro wide j a c edge
    have got := departingPair ok adm pctOk positive delay (e := j) (d := j+C+C)
      (by omega) size wide cost le_rfl (by omega) (by omega)
      (fun i a g => cap i (by omega) (by omega)) (fun i g => prior i (by omega))
      edge.symm (fun i _ gi => lv i (by omega) (by omega))
      (know.imp_right fun m => retainID env m (by omega))
    have hit := bv x (got.imp_right fun m => retainID env m (by omega))
    exact blind.2.2.1 (retainID env (hit.resolve_left on.2) (by omega))
  intro j a c stays edge
  have got := oldPair ok adm pctOk positive delay (r := j) (d := j+C) (by omega) size (by omega)
    (by omega) (by omega) (fun i l g => cap i (by omega) (by omega))
    (fun i l => prior i (by omega)) edge.symm
    stays
    (fun i _ gi => lv i (by omega) (by omega))
    (know.imp_right fun m => retainID env m (by omega))
  have hit := bv x (got.imp_right fun m => retainID env m (by omega))
  exact blind.2.2.1 (retainID env (hit.resolve_left on.2) (by omega))

end Mesh.Replay
