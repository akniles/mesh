import MeshProtocol.BlindSplit

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d s r : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: reserveCover. A class without an old contributor is small at s,
but has a surviving representative at the first departure of the anchor. -/
theorem reserveOrigin (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ s)
    (size : 400*(h+k) < n₀) (sr : s ≤ r) (rd : r ≤ d) (lt : d < H) (win : d ≤ s+T)
    (cap : ∀ t, s ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {i x u : Id} (same : (env.run b).Bonded T d x i)
    (settled : (env.run b).Settled T s u) (last : (env.run b).Settled T r u)
    (p : Past (env.run b) T d i r u) :
    let E := env.run b
    (∃ w, E.Bonded T s u w ∧ E.Contributor T s d x w) ∨
    (AtMost (200*(k+h)) (E.network T s u) ∧
      ∃ t, r ≤ t ∧ t < d ∧ Stays E s t u ∧ ¬ E.online (t+1) u ∧
        ∃ w, E.Bonded T t u w ∧ E.Contributor T t d x w ∧ Stays E s d w ∧ ¬ E.Bonded T s u w) := by
  classical
  let E := env.run b
  have live : Stays E s r u := fun j l g => last j g (by omega)
  have ps := p.rewind sr live
  have promote {t : Nat} {w : Id} (pt : Past E T d i t u) (st : E.Settled T t u)
      (edge : E.Bonded T t u w) (sw : Stays E t d w) : E.Contributor T t d x w := by
    refine ⟨?_,sw,same.trans (pt.liftBond edge sw)⟩
    rcases bondSettled edge with eq | both
    · exact eq ▸ st
    exact both.2
  by_cases found : ∃ w, E.Bonded T s u w ∧ E.Contributor T s d x w
  · exact .inl found
  right
  have small : AtMost (200*(k+h)) (E.network T s u) := by
    intro L nd all
    by_contra! wide
    have big := Nat.mul_le_mul_right L.length positive
    obtain ⟨w,edge,sw⟩ := cohortAnchor ok adm pctOk delay age (sr.trans rd) lt win cap ps nd all (by omega)
    exact found ⟨w,edge,promote ps settled edge sw⟩
  have gone : ¬ Stays E r d u := by
    intro stay
    have self := Bonded.self (E := E) (T := T) (live s le_rfl sr)
    refine found ⟨u,self,promote ps settled self ?_⟩
    intro j l g
    exact (Nat.le_total j r).elim (live j l) (fun z => stay j z g)
  obtain ⟨t,l,g,on,off,big,v,edge,next,pv⟩ := p.depart adm (.self (last r le_rfl (by omega))) rd gone
  have pt := (pv.prev next edge.onlineLeft).peer edge
  have through : Stays E s t u := fun j a c =>
    (Nat.le_total j r).elim (live j a) (fun z => on j z c)
  have st : E.Settled T t u := fun j a c =>
    (Nat.le_total j s).elim (fun z => settled j z (by omega)) (fun z => through j z a)
  refine ⟨small,t,l,g,through,off,?_⟩
  by_contra no
  apply big
  refine ⟨200*(k+h),by omega,?_⟩
  intro L nd all
  by_contra! wide
  have mul := Nat.mul_le_mul_right L.length positive
  obtain ⟨w,uw,sw⟩ := cohortAnchor ok adm pctOk delay (by omega) g.le lt (by omega)
    (fun j a => cap j (by omega)) pt nd all (by omega)
  have cw := promote pt st uw sw
  have full : Stays E s d w := fun j a c =>
    (Nat.le_total j t).elim (fun z => cw.1 j z (by omega)) (fun z => sw j z c)
  exact no ⟨w,uw,cw,full,fun old => found ⟨w,old,promote ps settled old full⟩⟩

/-- Parent: blindSettledSplit's cover, now without either survival premise.
The alternative records the precise change of representative. -/
theorem reserveCover (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ s)
    (size : 400*(h+k) < n₀) (sr : s ≤ r) (rd : r ≤ d) (lt : d < H) (win : d ≤ s+T)
    (quiet : ∀ n, d < s + W n)
    (cap : ∀ t, s ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {x y u v : Id} (same : (env.run b).Bonded T d x y)
    (su : (env.run b).Settled T s u) (sv : (env.run b).Settled T s v)
    (ru : (env.run b).Settled T r u) (rv : (env.run b).Settled T r v)
    (pu : Past (env.run b) T d x r u) (pv : Past (env.run b) T d y r v)
    (sep : ¬ (env.run b).Bonded T s u v) :
    let E := env.run b
    (∀ w, E.Contributor T s d x w → E.Bonded T s u w ∨ E.Bonded T s v w) ∨
    ∃ z, (z = u ∨ z = v) ∧ AtMost (200*(k+h)) (E.network T s z) ∧
      ∃ t, r ≤ t ∧ t < d ∧ Stays E s t z ∧ ¬ E.online (t+1) z ∧
        ∃ w, E.Bonded T t z w ∧ E.Contributor T t d x w ∧ Stays E s d w ∧ ¬ E.Bonded T s z w := by
  classical
  let E := env.run b
  rcases reserveOrigin ok adm pctOk positive delay age size sr rd lt win cap
    (.self same.onlineLeft) su ru pu with ⟨i,ui,ci⟩ | loss
  · rcases reserveOrigin ok adm pctOk positive delay age size sr rd lt win cap same sv rv pv with
      ⟨j,vj,cj⟩ | loss
    · have ex : ∃ n, E.AtMostNodes T n d := by
        refine ⟨Fintype.card Id,?_⟩
        intro t _ z L nd _
        simpa [List.toFinset_card_of_nodup nd] using (Finset.card_le_univ L.toFinset)
      have sz : E.SizeAt T d (Nat.find ex) := ⟨Nat.find_spec ex,fun _ m => Nat.find_min' ex m⟩
      have diff : ¬ E.Bonded T s i j := fun ij => sep (ui.trans (ij.trans vj.symm))
      left
      intro w cw
      exact (two_origin_cover (adm b).2.2.2.2.2.2.2 (sr.trans rd) (quiet _) sz ci cj diff w cw).imp
        (fun p => ui.trans p) (fun p => vj.trans p)
    exact .inr ⟨v,.inr rfl,loss⟩
  exact .inr ⟨u,.inl rfl,loss⟩

end Mesh.Replay
