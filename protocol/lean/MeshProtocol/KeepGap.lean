import MeshProtocol.LargeRepair
import MeshProtocol.GateCost

namespace Mesh.Replay
open Execution MeasureTheory
open scoped ENNReal
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

def Inside (E : Execution (proto Id q) Δ) (T d : Nat) (i j : Id) :=
  E.Bonded T d i j ∧ E.linked d i j

/-- Parent: gapBudget. Retain the actual failed transition, not just a remote star. -/
def KeepGap (E : Execution (proto Id q) Δ) (T H h : Nat) :=
  ∃ d u v, T ≤ d ∧ d+1 < H ∧ E.Bonded T d u v ∧ E.online (d+1) u ∧ E.online (d+1) v ∧
    Path (Inside E T d) u v ∧ ¬ Path (Inside E T (d+1)) u v ∧
    ∃ i, E.network T d u i ∧ E.online (d+1) i ∧
      ¬ AtMost h (fun j => E.network T d u j ∧ i ≠ j ∧
        (∀ t, d-T ≤ t → t ≤ d → E.allowed t i j) ∧
        j ∉ E.memory (d-Δ+1) i ∧ i ∉ E.memory (d-Δ+1) j ∧
        (E.online (d+1) j → ¬ (Path (Inside E T (d+1)) u i ↔ Path (Inside E T (d+1)) u j)) ∧
        Path (Inside E T d) i j ∧
        ∃ x y, Path (Inside E T (d+1)) i x ∧ Inside E T d x y ∧
          E.online (d+1) x ∧ ¬ E.allowed (d+1) x y ∧ ¬ Path (Inside E T (d+1)) i y ∧
          Path (Inside E T d) y j ∧
          ∀ s, s+Δ+Δ ≤ d → (∀ t, s ≤ t → t ≤ s+Δ → E.linked t x y) →
            (x = i → j ∉ E.memory (s+1) y) ∧ (y = j → i ∉ E.memory (s+1) x))

private theorem firstLoss {d : Nat} {i j : Id} (on : (env.run b).online (d+1) i)
    (p : Path (Inside (env.run b) T d) i j)
    (bad : ¬ Path (Inside (env.run b) T (d+1)) i j) :
    ∃ x y, Path (Inside (env.run b) T (d+1)) i x ∧ Inside (env.run b) T d x y ∧
      (env.run b).online (d+1) x ∧ ¬ (env.run b).allowed (d+1) x y ∧
      ¬ Path (Inside (env.run b) T (d+1)) i y ∧ Path (Inside (env.run b) T d) y j := by
  let E := env.run b
  induction p with
  | here => exact (bad (.here _)).elim
  | @next x y p e ih =>
    by_cases px : Path (Inside E T (d+1)) i x
    · have ox := Path.keeps (P := E.online (d+1)) (Step := Inside E T (d+1))
        (fun a _ => a.1.symm.onlineLeft) px on
      refine ⟨x,y,px,e,ox,?_,bad,.here _⟩
      intro av
      exact bad (px.next ⟨e.1.keep ox (E.allowed_online (E.allowed_symm av)).1,
        (E.link_next _ _ _).mpr ⟨av,.inl e.2,noClose env _ _ _ _,noClose env _ _ _ _⟩⟩)
    obtain ⟨a,c,l,g,o,n,z,r⟩ := ih px
    exact ⟨a,c,l,g,o,n,z,r.next e⟩

private theorem ageOrSelf {d : Nat} {u v : Id} (bond : (env.run b).Bonded T d u v) : u = v ∨ T ≤ d := by
  induction bond with
  | self _ => exact .inl rfl
  | contact | back => right; omega
  | keep _ _ _ ih => exact ih.imp_right (by omega)
  | symm _ ih => exact ih.imp_left Eq.symm
  | trans _ _ i j => exact i.elim (fun h => j.imp_left h.trans) Or.inr

private theorem growInside {d : Nat} {u v : Id} (grow : (env.run b).SmallNetworksGrow T n₀)
    (small : ∃ n < n₀, AtMost n ((env.run b).network T d u)) (on : (env.run b).online d u)
    (p : Path (Inside (env.run b) T d) u v) : Path (Inside (env.run b) T (d+1)) u v := by
  let E := env.run b
  induction p with
  | here => exact .here _
  | @next y z p edge ih =>
    have xy : E.Bonded T d u y := Path.keeps (P := E.Bonded T d u) (Step := Inside E T d)
      (fun e b => b.trans e.1) p (.self on)
    by_cases eq : y = z
    · subst z; exact ih
    obtain ⟨n,l,h⟩ := small
    have av := grow _ _ _ edge.1 eq ⟨n,l,h.mono (fun _ m => (xy.trans edge.1).trans m)⟩
    exact ih.next ⟨edge.1.keep (E.allowed_online av).1 (E.allowed_online (E.allowed_symm av)).1,
      (E.link_next _ _ _).mpr ⟨av,.inl edge.2,noClose env _ _ _ _,noClose env _ _ _ _⟩⟩

theorem Ready.keepGap (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < T) (delay : Δ ≤ T) (pctOk : pct ≤ 100) (size : 200*(k+h) < pct*n₀)
    (fail : ¬ (env.run b).KeepsBonds T H) : KeepGap (env.run b) T H h := by
  let E := env.run b
  by_contra no
  apply fail
  intro t u v lt bond
  suffices Path (Inside E T t) u v by
    clear bond lt
    induction this with
    | here => exact .here _
    | next _ e ih => exact ih.next e.2
  induction t using Nat.strong_induction_on generalizing u v with
  | ind t earlier =>
  induction bond with
  | self _ => exact .here _
  | contact c av => exact .single ⟨.contact c av,ok.matures delay _ lt _ _ (.inl c) av⟩
  | back l rs off out av => exact .single ⟨.back l rs off out av,ok.matures delay _ lt _ _ (.inr ⟨_,rs.le,l⟩) av⟩
  | symm _ ih => exact Path.symm (fun e => ⟨e.1.symm,reverseLink E e.2⟩) (ih earlier lt)
  | trans _ _ i j => exact (i earlier lt).trans (j earlier lt)
  | @keep d u v old ou ov ih =>
    rcases ageOrSelf old with rfl | age
    · exact .here _
    have all := earlier d (by omega)
    have p := all u v (by omega) old
    by_cases sm : ∃ n < n₀, AtMost n (E.network T d u)
    · exact growInside (adm b).2.2.2.2.1 sm old.onlineLeft p
    by_contra bad
    apply no
    refine ⟨d,u,v,age,lt,old,ou,ov,p,bad,?_⟩
    have cl : ∀ i j, E.network T d u i → E.network T d u j → E.linked (d+1) i j → Inside E T (d+1) i j := by
      intro i j ni nj l
      exact ⟨(ni.symm.trans nj).keep (E.allowed_online ((E.link_next _ _ _).mp l).1).1
        (E.allowed_online ((E.link_next _ _ _).mp (reverseLink E l)).1).1,l⟩
    obtain ⟨i,ni,oi,many⟩ := confinedObstruction env (b := b) adm pos delay pctOk age b u v old sm size ou ov
      (ok _ (by omega)) (Inside E T (d+1)) cl bad
    refine ⟨i,ni,oi,fun few => many (few.mono ?_)⟩
    rintro j ⟨nj,ne,av,m,n,cut⟩
    have ij := all i j (by omega) (ni.symm.trans nj)
    have lost : ¬ Path (Inside E T (d+1)) i j := by
      intro r
      have oj := Path.keeps (P := E.online (d+1)) (Step := Inside E T (d+1))
        (fun a _ => a.1.symm.onlineLeft) r oi
      exact cut oj ⟨fun l => l.trans r,fun l => l.trans (Path.symm (fun e => ⟨e.1.symm,reverseLink E e.2⟩) r)⟩
    obtain ⟨x,y,px,e,ox,denied,out,suffixPath⟩ := firstLoss oi ij lost
    refine ⟨nj,ne,av,m,n,cut,ij,x,y,px,e,ox,denied,out,suffixPath,?_⟩
    intro s time links
    constructor
    · rintro rfl known
      exact m (retainID env (relayID env known (fun t l r => reverseLink E (links t l r))) (by omega))
    · rintro rfl known
      exact n (retainID env (relayID env known links) (by omega))

theorem gapBudget (Id : Type) [Fintype Id] [DecidableEq Id] (H Δ : Nat)
    {ε : ℝ≥0∞} (pos : 0 < ε) (time : 0 < T) (delay : Δ ≤ T) (pctOk : pct ≤ 100)
    (size : 200*(k+h) < pct*n₀) (quiet settle distance : Nat → Nat) :
    ∃ q, ∀ env : Environment (proto Id q) Δ, env.Admissible k T n₀ a f pct quiet →
    (∀ b, (env.run b).NoGuessing ∧ (env.run b).WithinLimits (wordBits Id H) T H
      (price k H T quiet settle distance)) ∧
    randomBits Id {b | ¬ ((env.run b).KeepsBonds T H ∨ KeepGap (env.run b) T H h)} ≤ ε := by
  obtain ⟨q,r⟩ := chooseBlock Id H Δ pos
  refine ⟨q,fun env adm => ⟨fun b => limits (env.run b) (adm b).1 time H quiet settle distance,?_⟩⟩
  apply le_trans _ (r env)
  exact measure_mono (fun b bad ok => bad (.inr (Ready.keepGap ok adm time delay pctOk size
    (fun good => bad (.inl good)))))

end Mesh.Replay
