import MeshProtocol.KeepGap

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- The gap is a single lost edge or a run of departed vertices between survivors. -/
def Boundary (E : Execution (proto Id q) Δ) (T d : Nat) (x y z : Id) :=
  E.online (d+1) x ∧ E.online (d+1) z ∧ ¬ Path (Inside E T (d+1)) x z ∧
  Inside E T d x y ∧ ¬ E.allowed (d+1) x y ∧
  Path (fun i j => ¬ E.online (d+1) i ∧ Inside E T d i j) y z

private theorem extractBoundary {u v : Id} (ou : (env.run b).online (d+1) u)
    (ov : (env.run b).online (d+1) v) (p : Path (Inside (env.run b) T d) u v)
    (bad : ¬ Path (Inside (env.run b) T (d+1)) u v) :
    ∃ x y z, Boundary (env.run b) T d x y z := by
  let E := env.run b
  let O := E.online (d+1)
  let L := Inside E T d
  let R := Inside E T (d+1)
  let D := fun i j => ¬ O i ∧ L i j
  by_contra no
  have walk : ∀ j, Path L u j → Path R u j ∨
      (¬ O j ∧ ∃ x y, Path R u x ∧ O x ∧ L x y ∧ ¬ E.allowed (d+1) x y ∧ Path D y j) := by
    intro j path
    induction path with
    | here => exact .inl (.here _)
    | @next i j _ edge ih =>
      by_cases good : Path R u j
      · exact .inl good
      have tail : ∃ x y, Path R u x ∧ O x ∧ L x y ∧ ¬ E.allowed (d+1) x y ∧ Path D y j := by
        rcases ih with r | ⟨off,x,y,r,o,l,n,t⟩
        · have oi := Path.keeps (P := O) (Step := R) (fun e _ => e.1.symm.onlineLeft) r ou
          refine ⟨i,j,r,oi,edge,?_,.here _⟩
          intro av
          exact good (r.next ⟨edge.1.keep oi (E.allowed_online (E.allowed_symm av)).1,
            (E.link_next _ _ _).mpr ⟨av,.inl edge.2,noClose env _ _ _ _,noClose env _ _ _ _⟩⟩)
        exact ⟨x,y,r,o,l,n,t.next ⟨off,edge⟩⟩
      refine .inr ⟨?_,tail⟩
      intro on
      obtain ⟨x,y,r,o,l,n,t⟩ := tail
      exact no ⟨x,y,j,o,on,fun a => good (r.trans a),l,n,t⟩
  exact (walk v p).elim bad (fun a => a.1 ov)

/-- Joint replay is required only on the two distinguished bonds. -/
def BoundaryGap (env : Environment (proto Id q) Δ) (b : Randomness Id) (T H h : Nat) :=
  ∃ d x y z, T ≤ d ∧ d+1 < H ∧ Boundary (env.run b) T d x y z ∧
    (env.run b).Bonded T d x z ∧
    ∀ w, (env.run w).Bonded T d x y → (env.run w).Bonded T d x z →
      (∀ i, (env.run w).network T d x i → (env.run b).network T d x i) →
      ∃ i, (env.run w).network T d x i ∧ (env.run b).online (d+1) i ∧
        ¬ AtMost h (fun j => (env.run w).network T d x j ∧ i ≠ j ∧
          (∀ t, d-T ≤ t → t ≤ d → (env.run b).allowed t i j) ∧
          j ∉ (env.run b).memory (d-Δ+1) i ∧ i ∉ (env.run b).memory (d-Δ+1) j ∧
          ((env.run b).online (d+1) j → ¬ (Path (Inside (env.run b) T (d+1)) x i ↔
            Path (Inside (env.run b) T (d+1)) x j)))

theorem Ready.boundaryGap (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < T) (delay : Δ ≤ T) (pctOk : pct ≤ 100) (size : 200*(k+h) < pct*n₀)
    (fail : ¬ (env.run b).KeepsBonds T H) : BoundaryGap env b T H h := by
  obtain ⟨d,u,v,age,lt,_,ou,ov,p,bad,_⟩ := ok.keepGap adm pos delay pctOk size fail
  obtain ⟨x,y,z,bd⟩ := extractBoundary ou ov p bad
  let E := env.run b
  obtain ⟨ox,oz,out,e,denied,t⟩ := bd
  have xz := Path.keeps (P := E.Bonded T d x) (Step := fun i j => ¬ E.online (d+1) i ∧ Inside E T d i j)
    (fun l a => a.trans l.2.1) t e.1
  refine ⟨d,x,y,z,age,lt,⟨ox,oz,out,e,denied,t⟩,xz,?_⟩
  intro w xy wz sub
  have ne : x ≠ y := by
    cases d with
    | zero => omega
    | succ r => exact (E.allowed_online ((E.link_next r x y).mp e.2).1).2
  have big : ¬ ∃ n < n₀, AtMost n ((env.run w).network T d x) := by
    intro small
    exact denied (E.allowed_symm ((env.allowed_is_fixed w b _ _ _).mp
      ((adm w).2.2.2.2.1 _ _ _ xy.symm ne.symm small)))
  refine confinedObstruction env adm pos delay pctOk age w x z wz big size ox oz
    (ok _ (by omega)) (Inside E T (d+1)) ?_ out
  intro i j ni nj l
  exact ⟨((sub i ni).symm.trans (sub j nj)).keep (E.allowed_online ((E.link_next _ _ _).mp l).1).1
    (E.allowed_online ((E.link_next _ _ _).mp (reverseLink E l)).1).1,l⟩

/-- Only possible return windows need checking, not the replay class. -/
def SafeReturns (E : Execution (proto Id q) Δ) (T d : Nat) (R : Id → Id → Prop) :=
  ∀ r s i j, r < s → s+T ≤ d → R i j ∨ R j i → E.allowed r i j →
    (∀ t, r < t → t < s → ¬ E.online t j) → ¬ E.online (r+1) j →
    (∀ t, s ≤ t → t ≤ s+T → E.allowed t i j) → E.Bonded T (s+T) i j

theorem safeSubset {R : Id → Id → Prop} (safe : SafeReturns (env.run b) T d R)
    {t : Nat} {i j : Id} (bond : (env.run (select R)).Bonded T t i j) (le : t ≤ d) :
    (env.run b).Bonded T t i j := by
  induction bond with
  | self o => exact .self ((env.online_is_fixed _ b _ _).mp o)
  | contact c av =>
    exact .contact ((env.contact_is_fixed _ b _ _ _).mp c)
      (fun r l h => (env.allowed_is_fixed _ b _ _ _).mp (av r l h))
  | keep _ u v ih =>
    exact (ih (by omega)).keep ((env.online_is_fixed _ b _ _).mp u)
      ((env.online_is_fixed _ b _ _).mp v)
  | symm _ ih => exact (ih le).symm
  | trans _ _ l r => exact (l le).trans (r le)
  | @back r u v s link lt off out av =>
    refine safe _ _ _ _ lt le (onlySelected env _ link) ?_
      (fun t l h o => off t l h ((env.online_is_fixed _ b _ _).mpr o))
      (fun o => out ((env.online_is_fixed _ b _ _).mpr o))
      (fun t l h => (env.allowed_is_fixed _ b _ _ _).mp (av t l h))
    apply (env.allowed_is_fixed (select R) b _ _ _).mp
    cases r with
    | zero => exact ((env.run (select R)).no_links _ _ link).elim
    | succ p => exact (((env.run (select R)).link_next _ _ _).mp link).1

/-- A safe joint selection must contain a blind pair even if it omits most of the actual class. -/
theorem BoundaryGap.safeBlind (gap : BoundaryGap env b T H h) :
    ∃ d x y z, T ≤ d ∧ d+1 < H ∧ Boundary (env.run b) T d x y z ∧
      ∀ R, SafeReturns (env.run b) T d R → (env.run (select R)).Bonded T d x y →
        (env.run (select R)).Bonded T d x z →
        ∃ i j, (env.run (select R)).network T d x i ∧ (env.run (select R)).network T d x j ∧
          (env.run b).online (d+1) i ∧ i ≠ j ∧
          (∀ t, d-T ≤ t → t ≤ d → (env.run b).allowed t i j) ∧
          j ∉ (env.run b).memory (d-Δ+1) i ∧ i ∉ (env.run b).memory (d-Δ+1) j := by
  obtain ⟨d,x,y,z,age,lt,bd,_,all⟩ := gap
  refine ⟨d,x,y,z,age,lt,bd,?_⟩
  intro R safe xy xz
  obtain ⟨i,ni,on,many⟩ := all (select R) xy xz (fun _ m => safeSubset safe m le_rfl)
  by_contra no
  apply many
  intro l nd mem
  cases l with
  | nil => simp
  | cons j js =>
    obtain ⟨nj,ne,av,m,n,_⟩ := mem j (by simp)
    exact (no ⟨i,j,ni,nj,on,ne,av,m,n⟩).elim

end Mesh.Replay
