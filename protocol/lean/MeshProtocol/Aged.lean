import MeshProtocol.LayerHistory

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T d p : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id}

def Aged (E : Execution (proto Id q) Δ) (T t : Nat) (x y : Id) :=
  E.Bonded T t x y ∧ ∀ r, t-Δ ≤ r → r ≤ t → E.linked r x y

/-- Parent agedGap. No loss alternative in the learning phase. -/
theorem agedProgress (ok : Ready env H b) (lt : d < H) (lo : d-T+Δ ≤ p)
    (hi : p+Δ+Δ ≤ d) (pos : 0 < Δ) {i j : Id}
    (bond : (env.run b).Bonded T d i j) (ne : i ≠ j)
    (blind : i ∉ (env.run b).memory (p+1) j)
    (prior : ∀ u v, (env.run b).Bonded T (p+Δ) u v → Path (Aged (env.run b) T (p+Δ)) u v) :
    ∃ t ≤ d, p+Δ ≤ t ∧ ∃ v, Past (env.run b) T d i t v ∧
      ¬ Layer env b i p v ∧ i ∈ (env.run b).memory (p+Δ+1) v := by
  by_contra no
  rcases layerHistory ok lt lo hi pos bond ne blind with h | ⟨u,v,a,h,onU,onV,c,n⟩
  · exact no h
  have pair : (env.run b).Bonded T (p+Δ) u v := by
    have eq : p+Δ-1+1 = p+Δ := by omega
    exact eq ▸ h.keep (eq.symm ▸ onU) (eq.symm ▸ onV)
  apply n
  let P := fun x => Past (env.run b) T d i (p+Δ) x ∧ Layer env b i p x
  have step : ∀ {x y}, Aged (env.run b) T (p+Δ) x y → P x → P y := by
    intro x y e gx
    have ay := Past.peer gx.1 e.1
    refine ⟨ay,?_⟩
    by_contra miss
    apply no
    refine ⟨p+Δ,by omega,le_rfl,y,ay,miss,?_⟩
    rcases gx.2 with eq | m
    · subst x; exact (stored _ (reverseLink _ (e.2 _ (by omega) le_rfl))).2
    exact relayID env m (fun t l r => e.2 t (by omega) r)
  exact (Path.keeps (P := P) step (prior u v pair) ⟨a,c⟩).2

variable {k n₀ a f pct : Nat} {W : Nat → Nat}

private theorem advance {x y : Id} (e : Aged (env.run b) T d x y)
    (av : (env.run b).allowed (d+1) x y) : Aged (env.run b) T (d+1) x y := by
  let E := env.run b
  refine ⟨e.1.keep (E.allowed_online av).1 (E.allowed_online (E.allowed_symm av)).1,?_⟩
  intro t l r
  by_cases le : t ≤ d
  · exact e.2 t (by omega) le
  have eq : t = d+1 := by omega
  subst t
  exact (E.link_next _ _ _).mpr ⟨av,.inl (e.2 d (by omega) le_rfl),noClose env _ _ _ _,noClose env _ _ _ _⟩

/-- Parent agedGap. Even a failed *ordinary* guarantee has a first aged cut. -/
theorem firstAged (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (delay : Δ+Δ ≤ T) (fail : ¬ (env.run b).KeepsBonds T H) :
    ∃ d u v, T ≤ d ∧ d+1 < H ∧ (env.run b).Bonded T d u v ∧
      (env.run b).online (d+1) u ∧ (env.run b).online (d+1) v ∧
      (¬ ∃ n < n₀, AtMost n ((env.run b).network T d u)) ∧
      (¬ Path (Aged (env.run b) T (d+1)) u v) ∧
      ∀ t ≤ d, ∀ x y, (env.run b).Bonded T t x y → Path (Aged (env.run b) T t) x y := by
  let E := env.run b
  by_contra no
  apply fail
  intro t u v lt bond
  suffices Path (Aged E T t) u v by
    clear bond lt
    induction this with
    | here => exact .here _
    | next _ e ih => exact ih.next (e.2 _ (by omega) le_rfl)
  induction t using Nat.strong_induction_on generalizing u v with
  | ind t earlier =>
  induction bond with
  | self _ => exact .here _
  | @contact s x y c av =>
    refine .single ⟨.contact c av,?_⟩
    intro r l g
    exact enabled env (remembered env c (E.allowed_online (av s le_rfl (by omega))).1 le_rfl)
      (ok s (by omega) x y) (by omega) (fun t a b => av t a (b.trans g))
  | back e rs off out av =>
    refine .single ⟨.back e rs off out av,?_⟩
    intro t l g
    exact enabled env (retainID env (stored E e).2 rs.le) (ok _ (by omega) _ _)
      (by omega) (fun t a b => av t a (b.trans g))
  | symm _ ih => exact Path.symm (fun e => ⟨e.1.symm,fun t l r => reverseLink E (e.2 t l r)⟩) (ih earlier lt)
  | trans _ _ i j => exact (i earlier lt).trans (j earlier lt)
  | @keep d u v old ou ov recOld =>
    clear recOld
    have all := earlier d (by omega)
    have path := all u v (by omega) old
    by_contra bad
    have lost : ∃ x y, E.Bonded T d u x ∧ Aged E T d x y ∧ x ≠ y ∧ ¬ E.allowed (d+1) x y := by
      by_contra none
      apply bad
      have on := old.onlineLeft
      clear old ov bad
      induction path with
      | here => exact .here _
      | @next x y p e ih =>
        have ux := Path.keeps (P := E.Bonded T d u) (Step := Aged E T d)
          (fun a b => b.trans a.1) p (.self on)
        by_cases eq : x = y
        · exact eq ▸ ih
        exact ih.next (advance e (Classical.byContradiction fun n => none ⟨x,y,ux,e,eq,n⟩))
    obtain ⟨x,y,ux,e,ne,n⟩ := lost
    apply no
    refine ⟨d,u,v,?_,lt,old,ou,ov,?_,bad,fun t l x y h => earlier t (by omega) x y (by omega) h⟩
    · have age : ∀ {t i j}, E.Bonded T t i j → i = j ∨ T ≤ t := by
        intro t i j h
        induction h with
        | self _ => exact .inl rfl
        | contact | back => right; omega
        | keep _ _ _ ih => exact ih.imp_right (by omega)
        | symm _ ih => exact ih.imp_left Eq.symm
        | trans _ _ i j => exact i.elim (fun h => j.imp_left h.trans) Or.inr
      exact (age e.1).resolve_left ne
    rintro ⟨m,l,sm⟩
    exact n ((adm b).2.2.2.2.1 _ _ _ e.1 ne ⟨m,l,sm.mono (fun _ z => (ux.trans e.1).trans z)⟩)

def Growing (E : Execution (proto Id q) Δ) (T d : Nat) (i : Id) :=
  ∀ p, d-T+Δ ≤ p → p+Δ+Δ ≤ d → ∃ t ≤ d, p+Δ ≤ t ∧ ∃ v,
    Past E T d i t v ∧ v ≠ i ∧ i ∉ E.memory (p+1) v ∧ i ∈ E.memory (p+Δ+1) v

/-- Parent agedDensity. At the first cut, for every survivor in either
orientation, all but k stable opposite peers force progress of both IDs. -/
theorem agedGap (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < Δ) (delay : Δ+Δ ≤ T) (fail : ¬ (env.run b).KeepsBonds T H) :
    ∃ d u v, T ≤ d ∧ d+1 < H ∧ (env.run b).Bonded T d u v ∧
      (env.run b).online (d+1) u ∧ (env.run b).online (d+1) v ∧
      (¬ ∃ n < n₀, AtMost n ((env.run b).network T d u)) ∧
      let C := Path (Aged (env.run b) T (d+1)) u
      (∀ t ≤ d, ∀ x y, (env.run b).Bonded T t x y → Path (Aged (env.run b) T t) x y) ∧
      ¬ C v ∧ ∀ i, (env.run b).network T d u i → (env.run b).online (d+1) i →
        AtMost k (fun j => (env.run b).network T d u j ∧
          ((env.run b).online (d+1) j → ¬ (C i ↔ C j)) ∧
          (∀ t, d-T ≤ t → t ≤ d → (env.run b).allowed t i j) ∧
          ¬ (Growing (env.run b) T d i ∧ Growing (env.run b) T d j ∧
            i ∉ (env.run b).memory (d-Δ-Δ+1) j ∧ j ∉ (env.run b).memory (d-Δ-Δ+1) i)) := by
  obtain ⟨d,u,v,age,lt,bond,ou,ov,big,bad,prior⟩ := firstAged ok adm delay fail
  let E := env.run b
  refine ⟨d,u,v,age,lt,bond,ou,ov,big,prior,bad,?_⟩
  intro i ni oi
  apply (losses env (adm b).1 (by omega) oi).mono
  rintro j ⟨nj,cut,av,quiet⟩
  have ij := ni.symm.trans nj
  have ne := (E.allowed_online (av d (by omega) le_rfl)).2
  have push {x y : Id} (xy : E.Bonded T d x y) (diff : x ≠ y)
      (miss : x ∉ E.memory (d-Δ-Δ+1) y) : Growing E T d x := by
    intro p lo hi
    obtain ⟨t,r,l,z,past,n,m⟩ := agedProgress ok (by omega) lo hi pos xy diff
      (fun a => miss (retainID env a (by omega))) (prior _ (by omega))
    exact ⟨t,r,l,z,past,fun e => n (.inl e.symm),fun a => n (.inr a),m⟩
  have win : Aged E T d i j := by
    refine ⟨ij,?_⟩
    intro t l r
    by_cases m : j ∈ E.memory (d-Δ-Δ+1) i
    · exact enabled env m (ok _ (by omega) i j) (by omega) (fun s a b => av s (by omega) (by omega))
    by_cases n : i ∈ E.memory (d-Δ-Δ+1) j
    · exact reverseLink E (enabled env n (ok _ (by omega) j i) (by omega)
        (fun s a b => E.allowed_symm (av s (by omega) (by omega))))
    exact (quiet ⟨push ij ne n,push ij.symm ne.symm m,n,m⟩).elim
  refine ⟨win.2 d (by omega) le_rfl,?_⟩
  intro live
  have edge := advance win ((E.link_next _ _ _).mp live).1
  exact cut edge.1.symm.onlineLeft ⟨fun p => p.next edge,
    fun p => p.next ⟨edge.1.symm,fun t l r => reverseLink E (edge.2 t l r)⟩⟩

/-- Parent agedRemote. One fixed survivor facing many mutually blind peers. -/
theorem agedDensity {h : Nat} (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < Δ) (delay : Δ+Δ ≤ T) (pctOk : pct ≤ 100) (size : 200*(k+h) < pct*n₀)
    (fail : ¬ (env.run b).KeepsBonds T H) :
    ∃ d i, T ≤ d ∧ d+1 < H ∧ (env.run b).online (d+1) i ∧
      (∀ t ≤ d, ∀ x y, (env.run b).Bonded T t x y → Path (Aged (env.run b) T t) x y) ∧
      ¬ AtMost h (fun j => (env.run b).Bonded T d i j ∧
        (∀ t, d-T ≤ t → t ≤ d → (env.run b).allowed t i j) ∧
        Growing (env.run b) T d i ∧ Growing (env.run b) T d j ∧
        i ∉ (env.run b).memory (d-Δ-Δ+1) j ∧ j ∉ (env.run b).memory (d-Δ-Δ+1) i) := by
  classical
  obtain ⟨d,u,v,age,lt,bond,ou,ov,big,prior,failCut,gap⟩ := agedGap ok adm pos delay fail
  let E := env.run b
  let N := E.network T d u
  let O := E.online (d+1)
  let C := Path (Aged E T (d+1)) u
  let L := (Finset.univ : Finset Id).toList
  let B := fun P : Id → Prop => L.filter fun i => decide (N i ∧ ¬ (O i ∧ P i))
  have mb (P : Id → Prop) (i) : i ∈ B P ↔ N i ∧ ¬ (O i ∧ P i) := by simp [B,L]; tauto
  by_contra no
  have narrow (P : Id → Prop) (same : ∀ i j, (C i ↔ C j) → P i → P j)
      (x : Id) (nx : N x) (ox : O x) (px : P x) : pct*(B P).length ≤ 100*(k+h) := by
    by_contra! wide
    let A := L.filter fun i => decide (N i ∧ O i ∧ P i)
    have ma (i) : i ∈ A ↔ N i ∧ O i ∧ P i := by simp [A,L]
    have dis : ∀ i ∈ A, i ∉ B P := fun i m g => ((mb P i).mp g).2 ((ma i).mp m).2
    have na : A.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
    have nb : (B P).Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
    have cover : ∀ i, N i ↔ i ∈ A ∨ i ∈ B P := by intro i; rw [ma,mb]; tauto
    obtain ⟨i,mi,row⟩ := heavyStableRow env adm pctOk b u A (B P) na nb dis cover
      (List.length_pos_of_mem ((ma x).mpr ⟨nx,ox,px⟩)) wide
    obtain ⟨ni,oi,pi⟩ := (ma i).mp mi
    apply no
    refine ⟨d,i,age,lt,oi,prior,?_⟩
    intro small
    apply row
    intro M nd all
    by_contra! long
    obtain ⟨j,m,g,n⟩ := (gap i ni oi).exists_neither small nd long
    obtain ⟨mj,av⟩ := all j m
    obtain ⟨nj,out⟩ := (mb P j).mp mj
    exact g ⟨nj,fun oj eq => out ⟨oj,same i j eq pi⟩,av,fun pair => n ⟨ni.symm.trans nj,av,pair⟩⟩
  let D := fun i => ¬ C i
  have l := narrow C (fun _ _ e => e.mp) u (.self bond.onlineLeft) ou (.here _)
  have r := narrow D (fun _ _ e => mt e.mpr) v bond ov failCut
  have le : n₀ ≤ (B C).length + (B D).length := by
    by_contra! lt
    apply big
    refine ⟨_,lt,?_⟩
    intro M nd all
    rw [← List.length_append]
    apply nd.length_le_of_subset
    intro i m
    rw [List.mem_append,mb,mb]
    have ni : N i := all i m
    unfold D
    tauto
  have bound := Nat.mul_le_mul_left pct le
  rw [Nat.mul_add] at bound
  omega

/-- A common set of early holders is separated from the entire remote star.
The holder need not survive the deadline. -/
theorem agedRemote {h : Nat} (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < Δ) (delay : Δ+Δ ≤ T) (pctOk : pct ≤ 100) (size : 200*(k+h) < pct*n₀)
    (fail : ¬ (env.run b).KeepsBonds T H) :
    let E := env.run b
    ∃ d i, T ≤ d ∧ d+1 < H ∧ E.online (d+1) i ∧ Growing E T d i ∧
      (∀ t ≤ d, ∀ x y, E.Bonded T t x y → Path (Aged E T t) x y) ∧
      ∃ L : List Id, L.Nodup ∧ h < L.length ∧
        (∀ j ∈ L, E.Bonded T d i j ∧ (∀ t, d-T ≤ t → t ≤ d → E.allowed t i j) ∧
          Growing E T d j ∧ i ∉ E.memory (d-Δ-Δ+1) j ∧ j ∉ E.memory (d-Δ-Δ+1) i) ∧
        ∀ s, s+Δ+Δ+Δ+Δ ≤ d → ∀ v, i ∈ E.memory (s+Δ+1) v → v ∉ L ∧
          ∀ j ∈ L, (∀ t, s ≤ t → t ≤ s+Δ+Δ → E.allowed t v j) →
            j ∉ E.memory (s+1) v ∧ v ∉ E.memory (s+1) j := by
  obtain ⟨d,i,age,lt,on,prior,many⟩ := agedDensity ok adm pos delay pctOk size fail
  unfold AtMost at many
  push Not at many
  obtain ⟨L,nd,all,long⟩ := many
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
  refine ⟨d,i,age,lt,on,(all x hx).2.2.1,prior,L,nd,long,?_,?_⟩
  · intro j m
    exact ⟨(all j m).1,(all j m).2.1,(all j m).2.2.2⟩
  intro s hi v mem
  have miss := fun j m => (all j m).2.2.2.2.1
  refine ⟨fun m => miss v m (retainID env mem (by omega)),?_⟩
  intro j m av
  have block : ¬ (∀ t, s+Δ ≤ t → t ≤ s+Δ+Δ → (env.run b).linked t v j) := by
    intro links
    exact miss j m (retainID env (relayID env mem links) (by omega))
  constructor
  · intro a
    exact block (fun t l r => enabled env a (ok s (by omega) v j) l (fun z g e => av z g (e.trans r)))
  intro a
  exact block (fun t l r => reverseLink _ (enabled env a (ok s (by omega) j v) l
    (fun z g e => (env.run b).allowed_symm (av z g (e.trans r)))))

/-- Parent agedBranch. Carry a fixed representative forward even when
other representatives used in the backward trace subsequently depart. -/
theorem Past.liftBond {E : Execution (proto Id q) Δ} {i u v : Id} {t : Nat}
    (past : Past E T d i t u) (edge : E.Bonded T t u v)
    (stay : ∀ r, t ≤ r → r ≤ d → E.online r v) : E.Bonded T d i v := by
  induction past with
  | root => exact edge
  | peer _ xy ih => exact ih (xy.trans edge) stay
  | @prev s x old onX _ ih =>
    have le : s+1 ≤ d := by
      suffices ∀ {r y}, Past E T d i r y → r ≤ d from this old
      intro r y a
      induction a with
      | root => exact le_rfl
      | peer _ _ h => exact h
      | prev _ _ _ h => omega
    exact ih (edge.keep onX (stay _ (by omega) le)) (fun r l => stay r (by omega))

/-- Parent agedBranch. A new holder either departs during the remaining
trace or itself forces earlier growth against any still-blind bonded peer. -/
theorem agedRecurse (ok : Ready env H b) (lt : d < H) (pos : 0 < Δ)
    (prior : ∀ t ≤ d, ∀ x y, (env.run b).Bonded T t x y → Path (Aged (env.run b) T t) x y)
    {i v j : Id} {t s : Nat} (past : Past (env.run b) T d i t v)
    (stay : ∀ r, t ≤ r → r ≤ d → (env.run b).online r v) (td : t ≤ d)
    (ij : (env.run b).Bonded T d i j) (ne : v ≠ j)
    (miss : v ∉ (env.run b).memory (s+1) j)
    (lo : d-T+Δ ≤ p) (ps : p ≤ s) (hi : p+Δ+Δ ≤ d) :
    ∃ r ≤ d, p+Δ ≤ r ∧ ∃ w, Past (env.run b) T d v r w ∧
      ¬ Layer env b v p w ∧ v ∈ (env.run b).memory (p+Δ+1) w := by
  have iv := past.liftBond (.self (stay t le_rfl td)) stay
  exact agedProgress ok lt lo hi pos (iv.symm.trans ij) ne
    (fun m => miss (retainID env m ps)) (prior _ (by omega))

/-- Parent agedBranch. Follow v to the first failed keep, not just the
last tick of the cone. The other representative survives the loss. -/
theorem Past.depart (adm : env.Admissible k T n₀ a f pct W)
    {i u v : Id} {t : Nat} (past : Past (env.run b) T d i t u)
    (edge : (env.run b).Bonded T t u v) (td : t ≤ d)
    (gone : ¬ ∀ r, t ≤ r → r ≤ d → (env.run b).online r v) :
    let E := env.run b
    ∃ r, t ≤ r ∧ r < d ∧ (∀ z, t ≤ z → z ≤ r → E.online z v) ∧
      ¬ E.online (r+1) v ∧ (¬ ∃ n < n₀, AtMost n (E.network T r v)) ∧
      ∃ x, E.Bonded T r x v ∧ E.online (r+1) x ∧ Past E T d i (r+1) x := by
  let E := env.run b
  induction past with
  | root => exact (gone (fun r l g => (Nat.le_antisymm l g) ▸ edge.symm.onlineLeft)).elim
  | peer _ xy ih => exact ih (xy.trans edge) td gone
  | @prev s x old ox _ ih =>
    have le : s+1 ≤ d := by
      by_contra! h
      exact gone fun r l g => (show s = r by omega) ▸ edge.symm.onlineLeft
    by_cases stay : E.online (s+1) v
    · have later : ¬ ∀ r, s+1 ≤ r → r ≤ d → E.online r v := by
        intro h
        apply gone
        intro r l g
        rcases l.eq_or_lt with eq | lt
        · exact eq ▸ edge.symm.onlineLeft
        exact h r lt g
      obtain ⟨r,l,g,all,rest⟩ := ih (edge.keep ox stay) le later
      refine ⟨r,by omega,g,?_,rest⟩
      intro z a c
      rcases a.eq_or_lt with eq | lt
      · exact eq ▸ edge.symm.onlineLeft
      exact all z lt c
    refine ⟨s,le_rfl,le,fun z a c => (Nat.le_antisymm a c) ▸ edge.symm.onlineLeft,
      stay,?_,x,edge,ox,old⟩
    intro small
    have ne : x ≠ v := fun eq => stay (eq ▸ ox)
    have av := (adm b).2.2.2.2.1 s x v edge ne small
    exact stay (E.allowed_online (E.allowed_symm av)).1

/-- Failure forces a fixed remote list. Every window produces a holder
which either disappears from a large class or branches at every earlier
start unless the whole remote list is unavailable to that holder. -/
theorem agedBranch {h : Nat} (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < Δ) (delay : Δ+Δ ≤ T) (pctOk : pct ≤ 100) (size : 200*(k+h) < pct*n₀)
    (fail : ¬ (env.run b).KeepsBonds T H) :
    let E := env.run b
    ∃ d i, ∃ L : List Id, T ≤ d ∧ d+1 < H ∧ E.online (d+1) i ∧ L.Nodup ∧ h < L.length ∧
      (∀ j ∈ L, E.Bonded T d i j ∧ (∀ r, d-T ≤ r → r ≤ d → E.allowed r i j)) ∧
      ∀ s, d-T+Δ ≤ s → s+Δ+Δ+Δ+Δ ≤ d → ∃ v, v ∉ L ∧ v ≠ i ∧
        i ∉ E.memory (s+1) v ∧ i ∈ E.memory (s+Δ+1) v ∧
        ((∃ r, s+Δ ≤ r ∧ r < d ∧ ¬ E.online (r+1) v ∧
          (¬ ∃ n < n₀, AtMost n (E.network T r v)) ∧
          ∃ x, E.Bonded T r x v ∧ E.online (r+1) x ∧ Past E T d i (r+1) x) ∨
        (E.Bonded T d i v ∧ ((∀ j ∈ L, ¬ ∀ z, s ≤ z → z ≤ s+Δ+Δ → E.allowed z v j) ∨
          ∀ p, d-T+Δ ≤ p → p ≤ s → ∃ r ≤ d, p+Δ ≤ r ∧ ∃ w, Past E T d v r w ∧
            ¬ Layer env b v p w ∧ v ∈ E.memory (p+Δ+1) w))) := by
  classical
  let E := env.run b
  obtain ⟨d,i,age,lt,on,grow,prior,L,nd,long,all,remote⟩ := agedRemote ok adm pos delay pctOk size fail
  refine ⟨d,i,L,age,lt,on,nd,long,fun j m => ⟨(all j m).1,(all j m).2.1⟩,?_⟩
  intro s lo hi
  obtain ⟨t,td,st,v,past,ne,miss,mem⟩ := grow s lo (by omega)
  obtain ⟨out,block⟩ := remote s hi v mem
  refine ⟨v,out,ne,miss,mem,?_⟩
  by_cases stay : ∀ r, t ≤ r → r ≤ d → E.online r v
  · right
    refine ⟨past.liftBond (.self (stay t le_rfl td)) stay,?_⟩
    by_cases av : ∃ j ∈ L, ∀ z, s ≤ z → z ≤ s+Δ+Δ → E.allowed z v j
    · obtain ⟨j,m,a⟩ := av
      right
      intro p l g
      exact agedRecurse ok (by omega) pos prior past stay td (all j m).1
        (fun eq => out (eq.symm ▸ m)) (block j m a).2 l g (by omega)
    exact .inl fun j m a => av ⟨j,m,a⟩
  left
  obtain ⟨j,m⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
  have online : E.online t v := by
    suffices ∀ {z x}, Past E T d i z x → E.online z x from this past
    intro z x a
    induction a with
    | root => exact (all j m).1.onlineLeft
    | peer _ xy _ => exact xy.symm.onlineLeft
    | prev _ _ ox _ => exact ox
  obtain ⟨r,l,g,_,rest⟩ := Past.depart adm past (.self online) td stay
  exact ⟨r,st.trans l,g,rest⟩

end Mesh.Replay
