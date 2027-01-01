import MeshProtocol.BlindDock

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d e : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: lateBlind. Recount origins at every possible contraction start.
Either an anchor lacks a surviving representative, or every settled holder
outside the sending class is small and must change representative. -/
theorem blindThird (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ e)
    (size : 400*(h+k) < n₀) (wide : 200*(h+200*(k+h)/pct) < n₀)
    (early : d-T+Δ+n₀*Δ ≤ e)
    {width C : Nat} (cost : C = 400*(h+k)*Δ+400*Δ)
    (time : Δ+C+C+n₀*Δ ≤ width)
    (fit : e+2*n₀*width+Δ+Δ ≤ d) (pos : 0 < Δ) (lt : d < H) (quiet : ∀ n, d < e + W n)
    (cap : ∀ t, e ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    {x y : Id} (blind : BlindRow (env.run b) T d x y) :
    let E := env.run b
    ∃ s u v, e ≤ s ∧ s+width ≤ d-Δ-Δ ∧
      ∀ j, s+Δ ≤ j → j+C+C+n₀*Δ ≤ s+width →
      let loss := fun (z : Id) (r : Nat) => AtMost (200*(k+h)) (E.network T j z) ∧
        ∃ t, r ≤ t ∧ t < d ∧ Stays E j t z ∧ ¬ E.online (t+1) z ∧
          ∃ w, E.Bonded T t z w ∧ E.Contributor T t d x w ∧ Stays E j d w ∧ ¬ E.Bonded T j z w
      E.Settled T j u ∧ E.Settled T j v ∧ ¬ E.Bonded T j u v ∧
      (∀ w, Layer env b x (j-Δ) w → ¬ E.Bonded T j v w) ∧
      ((∃ z, (z = u ∨ z = v) ∧ (∀ t, s ≤ t → t ≤ j → ∀ i, E.Bonded T t z i → ¬ Stays E t d i) ∧
        ∀ L, s+n₀*L ≤ j → ∃ m a c, s ≤ m ∧ m+L ≤ j ∧ E.Bonded T m z a ∧
          ¬ E.Bonded T (m+L) z c ∧ Past E T d x (m+L) c ∧ Stays E s (m+L) a ∧
          (∀ t, s ≤ t → t ≤ m+L → E.linked t a c) ∧
          ∃ p, p+Δ ≤ s ∧ m+L < p+T ∧ p+T < d ∧ E.JoinStart T p a c ∧
            E.Bonded T (p+T) a c ∧ (∀ t, s ≤ t → t ≤ p+T → E.linked t a c) ∧
            (p+T ≤ j → ¬ Stays E (p+T) d c) ∧
            (∀ t, p ≤ t → t ≤ p+T → E.allowed t a c) ∧
            (E.MixedEdge T (d-T) a c ∨ E.Settled T p a ∨ E.Settled T p c)) ∨
       ((∀ z, z = u ∨ z = v → ∃ i, E.Bonded T j z i ∧ E.Contributor T j d x i) ∧
        ∀ w, Past E T d x j w → E.online j w → Layer env b x (j-Δ) w →
        ∀ r, j ≤ r → r+C+C+n₀*Δ ≤ s+width →
          Stays E j r w ∨ ∃ t, j ≤ t ∧ t < r ∧ Stays E j t w ∧ ¬ E.online (t+1) w ∧
            E.Bonded T t u w)) ∧
      ((∃ z, (z = u ∨ z = v) ∧ loss z (s+width)) ∨
        ((∀ w, E.Contributor T j d x w → E.Bonded T j u w ∨ E.Bonded T j v w) ∧
         ∀ w, Past E T d x j w → E.Settled T j w → Layer env b x (j-Δ) w →
           ¬ E.Bonded T j u w → loss w j)) := by
  let E := env.run b
  obtain ⟨s,u,v,lo,hi,su,sv,lu,lv,pu,pv,ku,_,_,bv,_,_⟩ :=
    blindSettledSplit (width := width) ok adm join pctOk positive delay age size early
      (by omega) fit pos lt quiet cap prior blind
  refine ⟨s,u,v,lo,by omega,?_⟩
  intro j l g
  have st {z : Id} (a : E.Settled T s z) (c : E.Settled T (s+width) z) : E.Settled T j z :=
    fun i m n => (Nat.le_total i s).elim (fun p => a i p (by omega)) (fun _ => c i (by omega) (by omega))
  have ju := st su lu
  have jv := st sv lv
  have block (w) (kn : Layer env b x (j-Δ) w) (edge : E.Bonded T j v w) : False := by
    have got := departingPair ok adm pctOk positive delay (e := j) (d := j+C+C)
      (by omega) size wide cost le_rfl (by omega) (by omega)
      (fun i a c => cap i (by omega) (by omega)) (fun i c => prior i (by omega))
      edge.symm (fun i _ _ => lv i (by omega) (by omega)) kn
    have hit := bv x (got.imp_right fun m => retainID env m (by omega))
    have ne := (E.allowed_online (blind.2.1 d (by omega) le_rfl)).2
    exact blind.2.2.1 (retainID env (hit.resolve_left ne) (by omega))
  have sep : ¬ E.Bonded T j u v := fun p => block u
    (ku.imp_right fun m => retainID env m (by omega)) p.symm
  refine ⟨ju,jv,sep,block,?_,?_⟩
  · by_cases both : ∀ z, z = u ∨ z = v → ∃ i, E.Bonded T j z i ∧ E.Contributor T j d x i
    swap
    · obtain ⟨z,side,missing⟩ := not_forall.mp both |>.imp fun _ h => not_imp.mp h
      have facts : E.Settled T s z ∧ E.Settled T (s+width) z ∧ Past E T d x (s+width) z := by
        rcases side with rfl|rfl
        · exact ⟨su,lu,pu⟩
        have endX : Past E T d x d x := .root
        exact ⟨sv,lv,(endX.peer blind.1).splice pv⟩
      obtain ⟨zs,zr,pz⟩ := facts
      have gone (t) (l' : s ≤ t) (g' : t ≤ j) (i) (zi : E.Bonded T t z i)
          (live : Stays E t d i) : False := by
        have tip : Past E T j z j z := .root
        have edge := (tip.rewind g' (fun a _ _ => zr a (by omega) (by omega))).liftBond zi
          (fun a h _ => live a h (by omega))
        have rest : Stays E j d i := fun a h => live a (g'.trans h)
        apply missing
        refine ⟨i,edge,?_,rest,(pz.rewind (by omega) (fun a _ h => zr a h (by omega))).liftBond edge rest⟩
        rcases bondSettled edge with eq | pair
        · exact eq ▸ st zs zr
        exact pair.2
      left
      refine ⟨z,side,gone,?_⟩
      intro L budget
      rcases reservePort ok adm pctOk positive delay (age.trans lo) size (by omega : j ≤ d) lt
          (by omega) (fun i a => cap i (by omega)) blind.1.onlineLeft zs (st zs zr)
          (pz.rewind (by omega) (fun i _ h => zr i h (by omega))) budget with
          ⟨t,tlo,thi,w,zw,cw⟩ | port
      · exact (gone t tlo thi w zw cw.2.1).elim
      obtain ⟨m,a,c,sm,mj,za,out,pc,sa,links,p,ps,mp,pd,start,av,kind⟩ := port
      have strict : p+T < d := by
        by_contra! h'
        exact gone m sm (by omega) a za (fun t _ _ => (E.allowed_online (av t (by omega) (by omega))).1)
      have edge : E.Bonded T (p+T) a c := by
        rcases start with (hit|hit)|⟨⟨r,old,rp,off,gap⟩,_⟩|⟨⟨r,old,rp,off,gap⟩,rev⟩
        · exact .contact hit av
        · exact .symm (.contact hit (fun t l g => E.allowed_symm (av t l g)))
        · exact .back old rp gap off av
        exact .symm (.back old rp gap off rev)
      refine ⟨m,a,c,sm,mj,za,out,pc,sa,links,p,ps,mp,strict,start,edge,?_,?_,av,kind⟩
      · intro t st' tp
        have eq : p+(t-p) = t := by omega
        have dial (u v : Id) (hit : E.contact p u v ∨ ∃ r ≤ p, E.linked r u v)
            (allow : ∀ i, p ≤ i → i ≤ p+T → E.allowed i u v) : E.linked t u v := by
          have link := ok.matures (T := t-p) (by omega) p (by omega) u v hit
            (fun i l g => allow i l (by omega))
          rwa [eq] at link
        rcases start with (hit|hit)|⟨⟨r,old,rp,_⟩,_⟩|⟨⟨r,old,rp,_⟩,rev⟩
        · exact dial a c (.inl hit) av
        · exact reverseLink E (dial c a (.inl hit) (fun i l g => E.allowed_symm (av i l g)))
        · exact dial a c (.inr ⟨r,rp.le,old⟩) av
        exact reverseLink E (dial c a (.inr ⟨r,rp.le,old⟩) rev)
      intro due
      have tip : Past E T (p+T) z (p+T) z := .root
      have carried := (tip.rewind (by omega : m ≤ p+T) (fun i _ _ => zr i (by omega) (by omega))).liftBond za
        (fun i _ g => (E.allowed_online (av i (by omega) g)).1)
      exact gone _ (by omega) due c (carried.trans edge)
    obtain ⟨i,ui,ci⟩ := both u (.inl rfl)
    obtain ⟨z,vz,cz⟩ := both v (.inr rfl)
    refine Or.inr ⟨both,?_⟩
    intro w pw on kn r jr rg
    by_cases stay : Stays E j r w
    · exact .inl stay
    obtain ⟨t,jt,td,live,off,big,p,ew,next,pp⟩ := pw.depart adm (.self on) (by omega)
      (fun full => stay (fun a l g => full a l (by omega)))
    have tr : t < r := by
      by_contra! h'
      exact stay (fun a l g => live a l (g.trans h'))
    refine .inr ⟨t,jt,tr,live,off,?_⟩
    have deny {a : Id} (ka : Layer env b x (j-Δ) a) (va : E.Bonded T t v a) : False := by
      have got := departingPair ok adm pctOk positive delay (e := t) (d := t+C+C)
        (by omega) size wide cost le_rfl (by omega) (by omega)
        (fun i a c => cap i (by omega) (by omega)) (fun i c => prior i (by omega))
        va.symm (fun i _ _ => lv i (by omega) (by omega)) (ka.imp_right fun m => retainID env m (by omega))
      have hit := bv x (got.imp_right fun m => retainID env m (by omega))
      have ne := (E.allowed_online (blind.2.1 d (by omega) le_rfl)).2
      exact blind.2.2.1 (retainID env (hit.resolve_left ne) (by omega))
    have carry {a c : Id} (last : E.Settled T (s+width) a) (ac : E.Bonded T j a c)
        (cc : E.Contributor T j d x c) : E.Bonded T t a c ∧ E.Contributor T t d x c := by
      have tip : Past E T t a t a := .root
      refine ⟨(tip.rewind jt (fun b _ _ => last b (by omega) (by omega))).liftBond ac
        (fun b l g => cc.2.1 b l (by omega)),?_,fun b l => cc.2.1 b (by omega),cc.2.2⟩
      intro b l g
      exact (Nat.le_total b j).elim (fun h => cc.1 b h (by omega)) (fun h => cc.2.1 b h (by omega))
    obtain ⟨ti,ic⟩ := carry lu ui ci
    obtain ⟨tz,zc⟩ := carry lv vz cz
    have pt := (pp.prev next ew.onlineLeft).peer ew
    by_contra out
    apply big
    refine ⟨200*(k+h),by omega,?_⟩
    intro L nd all
    by_contra! long
    have mul := Nat.mul_le_mul_right L.length positive
    obtain ⟨a,wa,sa⟩ := cohortAnchor ok adm pctOk delay (by omega) td.le lt (by omega)
      (fun j a => cap j (by omega)) pt nd all (by omega)
    have ca : E.Contributor T t d x a := by
      refine ⟨?_,sa,pt.liftBond wa sa⟩
      rcases bondSettled wa with eq|both
      · exact (off (eq.symm ▸ sa _ (by omega) td)).elim
      exact both.2
    classical
    have ex : ∃ n, E.AtMostNodes T n d := by
      refine ⟨Fintype.card Id,?_⟩
      intro t _ z L nd _
      simpa [List.toFinset_card_of_nodup nd] using (Finset.card_le_univ L.toFinset)
    have sz : E.SizeAt T d (Nat.find ex) := ⟨Nat.find_spec ex,fun _ m => Nat.find_min' ex m⟩
    have diff : ¬ E.Bonded T t i z := fun iz => deny
      (ku.imp_right fun m => retainID env m (by omega)) (tz.trans (iz.symm.trans ti.symm))
    exact (two_origin_cover (adm b).2.2.2.2.2.2.2 td.le ((quiet (Nat.find ex)).trans_le (by omega)) sz ic zc diff a ca).elim
      (fun ia => out (ti.trans (ia.trans wa.symm))) (fun za => deny kn (tz.trans (za.trans wa.symm)))
  rcases reserveCover ok adm pctOk positive delay (by omega : T ≤ j) size (by omega) (by omega)
    lt (by omega) (fun n => (quiet n).trans_le (by omega)) (fun i a => cap i (by omega))
    blind.1 ju jv lu lv pu pv sep with cover | loss
  · right
    refine ⟨cover,?_⟩
    intro w pw sw kw out
    rcases reserveOrigin ok adm pctOk positive delay (by omega : T ≤ j) size le_rfl (by omega) lt
      (by omega) (fun i a => cap i (by omega)) (.self blind.1.onlineLeft) sw sw pw with ⟨z,wz,cz⟩ | loss
    · exact ((cover z cz).elim (fun p => out (p.trans wz.symm))
        (fun p => block w kw (p.trans wz.symm))).elim
    exact loss
  exact .inl loss

end Mesh.Replay
