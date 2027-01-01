import MeshProtocol.Essential

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T d p : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id}

/-- Backward cone of the target class; one may switch representatives only
inside a class, and move back in time only on a continuing online node. -/
inductive Past (E : Execution (proto Id q) Δ) (T d : Nat) (i : Id) : Nat → Id → Prop
  | root : Past E T d i d i
  | peer {t u v} : Past E T d i t u → E.Bonded T t u v → Past E T d i t v
  | prev {t u} : Past E T d i (t+1) u → E.online (t+1) u → E.online t u → Past E T d i t u

/-- Parent stalledLayer. A stalled layer forces a crossing *already* bonded
before the relay completes, with both endpoints surviving completion. -/
theorem layerHistory (ok : Ready env H b) (lt : d < H) (lo : d-T+Δ ≤ p)
    (hi : p+Δ+Δ ≤ d) (pos : 0 < Δ) {i j : Id}
    (bond : (env.run b).Bonded T d i j) (ne : i ≠ j)
    (blind : i ∉ (env.run b).memory (p+1) j) :
    (∃ t ≤ d, p+Δ ≤ t ∧ ∃ v, Past (env.run b) T d i t v ∧
      ¬ Layer env b i p v ∧ i ∈ (env.run b).memory (p+Δ+1) v) ∨
    ∃ u v, Past (env.run b) T d i (p+Δ) u ∧
      (env.run b).Bonded T (p+Δ-1) u v ∧ (env.run b).online (p+Δ) u ∧
      (env.run b).online (p+Δ) v ∧ Layer env b i p u ∧ ¬ Layer env b i p v := by
  by_contra no
  let E := env.run b
  let C := Layer env b i p
  have fresh {t s x y} (l : p+Δ ≤ t) (r : t ≤ d) (eq : t = s+T) (m : y ∈ E.memory (s+1) x)
        (av : ∀ n, s ≤ n → n ≤ s+T → E.allowed n x y)
        (ax : Past E T d i t x) (ay : Past E T d i t y) : C x ↔ C y := by
      have win : ∀ n, p ≤ n → n ≤ p+Δ → E.linked n x y := by
        intro n l' r'
        exact enabled env m (ok s (by omega) x y) (by omega) (fun w g k => av w g (by omega))
      have pass {u v} (a' : Past E T d i t v) (e : ∀ n, p ≤ n → n ≤ p+Δ → E.linked n u v)
          (c : C u) : C v := by
        by_contra miss
        apply no
        refine .inl ⟨t,r,l,v,a',miss,?_⟩
        rcases c with eq' | mem
        · subst u; exact (stored E (reverseLink E (e _ (by omega) le_rfl))).2
        exact relayID env mem e
      exact ⟨pass ay win,pass ax (fun n g k => reverseLink E (win n g k))⟩
  have flat {t u v} (h : E.Bonded T t u v) (l : p+Δ ≤ t) (r : t ≤ d)
      (a : Past E T d i t u) : C u ↔ C v := by
    induction h with
    | self _ => exact Iff.rfl
    | contact c av =>
      exact fresh l r rfl (remembered env c (E.allowed_online (av _ le_rfl (by omega))).1 le_rfl)
        av a (.peer a (.contact c av))
    | back link gap off out av =>
      exact fresh l r rfl (retainID env (stored E link).2 gap.le) av a (.peer a (.back link gap off out av))
    | symm h ih =>
      exact (ih l r (.peer a h.symm)).symm
    | trans h _ ih jh =>
      exact (ih l r a).trans (jh l r (.peer a h))
    | @keep t u v old onU onV ih =>
      by_cases g : p+Δ ≤ t
      · exact ih g (by omega) (.prev a onU old.onlineLeft)
      have eq : p+Δ = t+1 := by omega
      have deny := fun z => no (Or.inr z)
      rw [eq, Nat.add_sub_cancel] at deny
      exact ⟨fun h => Classical.byContradiction fun k => deny ⟨u,v,a,old,onU,onV,h,k⟩,
        fun h => Classical.byContradiction fun k => deny
          ⟨v,u,.peer a (old.keep onU onV),old.symm,onV,onU,h,k⟩⟩
  exact ((flat bond (by omega) le_rfl .root).mp (.inl rfl)).elim ne
    blind

/-- Parent gapBudget refinement. Two delays without growth force failure
of a particular actual internal link in the target history. -/
theorem stalledLayer (ok : Ready env H b) (lt : d < H) (lo : d-T+Δ ≤ p)
    (hi : p+Δ+Δ ≤ d) (pos : 0 < Δ) {i j : Id}
    (bond : (env.run b).Bonded T d i j) (ne : i ≠ j)
    (blind : i ∉ (env.run b).memory (p+1) j)
    (prior : ∀ u v, (env.run b).Bonded T (p+Δ) u v → Path (Inside (env.run b) T (p+Δ)) u v)
    (stall : ∀ t ≤ d, p+Δ ≤ t → ∀ v, Past (env.run b) T d i t v →
      i ∈ (env.run b).memory (p+Δ+Δ+1) v → Layer env b i p v) :
    ∃ x y, Past (env.run b) T d i (p+Δ) x ∧ Inside (env.run b) T (p+Δ) x y ∧
      Layer env b i p x ∧ ¬ Layer env b i p y ∧
      ∃ t, p+Δ ≤ t ∧ t ≤ p+Δ+Δ ∧ ¬ (env.run b).linked t x y := by
  rcases layerHistory ok lt lo hi pos bond ne blind with ⟨t,r,l,v,a,n,m⟩ | ⟨u,v,a,h,onU,onV,c,n⟩
  · exact (n (stall t r l v a (retainID env m (by omega)))).elim
  have pair : (env.run b).Bonded T (p+Δ) u v := by
    have eq : p+Δ-1+1 = p+Δ := by omega
    exact eq ▸ h.keep (eq.symm ▸ onU) (eq.symm ▸ onV)
  by_contra no
  apply n
  let P := fun x => Past (env.run b) T d i (p+Δ) x ∧ Layer env b i p x
  have step : ∀ {x y}, Inside (env.run b) T (p+Δ) x y → P x → P y := by
    intro x y e gx
    have ay := Past.peer gx.1 e.1
    refine ⟨ay,?_⟩
    by_contra miss
    have win : ∀ t, p+Δ ≤ t → t ≤ p+Δ+Δ → (env.run b).linked t x y := by
      intro t l r
      exact Classical.byContradiction fun k => no ⟨x,y,gx.1,e,gx.2,miss,t,l,r,k⟩
    apply miss
    apply stall _ (by omega) le_rfl _ ay
    rcases gx.2 with eq | m
    · subst x; exact (stored _ (reverseLink _ (win _ (by omega) le_rfl))).2
    exact relayID env (retainID env m (show p ≤ p+Δ by omega)) win
  exact (Path.keeps (P := P) step (prior u v pair) ⟨a,c⟩).2

/-- Parent stalledCut. A backward history has a continuing representative
at each step, not necessarily either endpoint of the crossing. -/
private theorem continues {E : Execution (proto Id q) Δ} {i x : Id} {t : Nat}
    (a : Past E T d i t x) (lt : t < d) (on : E.online (t+1) x) : Past E T d i (t+1) x := by
  have rep {s u} (h : Past E T d i s u) (l : s < d) :
      ∃ v, E.Bonded T s u v ∧ E.online (s+1) v ∧ Past E T d i (s+1) v := by
    induction h with
    | root => omega
    | peer _ e ih =>
      obtain ⟨v,g,o,r⟩ := ih l
      exact ⟨v,e.symm.trans g,o,r⟩
    | prev r o g => exact ⟨_,.self g,o,r⟩
  obtain ⟨v,g,o,r⟩ := rep a lt
  exact .peer r (g.symm.keep o on)

variable {k n₀ a f pct : Nat} {W : Nat → Nat}

/-- Parent stalledCut. Follow the actual edge until its first denial. -/
private theorem deniedInside (adm : env.Admissible k T n₀ a f pct W)
    {i x y : Id} {s t : Nat} (past : Past (env.run b) T d i s x)
    (e : Inside (env.run b) T s x y) (ne : x ≠ y) (le : s ≤ t) (endBy : t ≤ d)
    (gone : ¬ (env.run b).linked t x y) :
    ∃ r, s ≤ r ∧ r < t ∧ Past (env.run b) T d i r x ∧ Inside (env.run b) T r x y ∧
      ¬ (env.run b).allowed (r+1) x y ∧ (∃ c, (env.run b).Near r x c) ∧
      ¬ ∃ n < n₀, AtMost n ((env.run b).network T r x) := by
  let E := env.run b
  classical
  have ex : ∃ u, s ≤ u ∧ ¬ E.linked u x y := ⟨t,le,gone⟩
  let m := Nat.find ex
  have spec : s ≤ m ∧ ¬ E.linked m x y := Nat.find_spec ex
  have mt : m ≤ t := Nat.find_min' ex ⟨le,gone⟩
  have sm : s < m := lt_of_le_of_ne spec.1 (fun eq => spec.2 (eq ▸ e.2))
  have live {u} (l : s ≤ u) (h : u < m) : Past E T d i u x ∧ Inside E T u x y := by
    induction u, l using Nat.le_induction with
    | base => exact ⟨past,e⟩
    | succ u l ih =>
      obtain ⟨p',g⟩ := ih (by omega)
      have link : E.linked (u+1) x y := Classical.byContradiction fun n =>
        Nat.find_min ex h ⟨by omega,n⟩
      have av := ((E.link_next _ _ _).mp link).1
      have ox := (E.allowed_online av).1
      exact ⟨continues p' (by omega) ox,g.1.keep ox (E.allowed_online (E.allowed_symm av)).1,link⟩
  obtain ⟨p',g⟩ := live (u := m-1) (by omega) (by omega)
  have no : ¬ E.allowed (m-1+1) x y := by
    intro av
    have l := (E.link_next _ _ _).mpr ⟨av,.inl g.2,noClose env _ _ _ _,noClose env _ _ _ _⟩
    exact spec.2 (show m-1+1 = m by omega ▸ l)
  refine ⟨m-1,by omega,by omega,p',g,no,?_,fun small =>
    no (E.allowed_symm ((adm b).2.2.2.2.1 _ _ _ g.1.symm ne.symm small))⟩
  by_cases ox : E.online (m-1+1) x
  · by_cases oy : E.online (m-1+1) y
    · exact ⟨.broken y,g.2,ox,oy,no⟩
    exact ⟨.off y,g.1.symm.onlineLeft,oy,.inr g.2⟩
  exact ⟨.off x,g.1.onlineLeft,ox,.inl rfl⟩

/-- Parent gapBudget. Count pairs with *either* direction known, in the
large historical class itself. No survival condition on either side. -/
theorem stalledCut (adm : env.Admissible k T n₀ a f pct W)
    (ok : Ready env H b) (lt : d < H) (lo : d-T+Δ ≤ p)
    (hi : p+Δ+Δ+Δ ≤ d) (pos : 0 < Δ) {i j : Id}
    (bond : (env.run b).Bonded T d i j) (ne : i ≠ j)
    (blind : i ∉ (env.run b).memory (d-Δ+1) j)
    (prior : ∀ u v, (env.run b).Bonded T (p+Δ+Δ) u v → Path (Inside (env.run b) T (p+Δ+Δ)) u v)
    (stall : ∀ t ≤ d, p+Δ+Δ ≤ t → ∀ v, Past (env.run b) T d i t v →
      i ∈ (env.run b).memory (p+Δ+Δ+Δ+1) v → Layer env b i p v) :
    ∃ r x y, p+Δ+Δ ≤ r ∧ r < p+Δ+Δ+Δ ∧ Past (env.run b) T d i r x ∧
      Inside (env.run b) T r x y ∧ Layer env b i p x ∧ ¬ Layer env b i p y ∧
      ¬ (env.run b).allowed (r+1) x y ∧ (∃ c, (env.run b).Near r x c) ∧
      (¬ ∃ n < n₀, AtMost n ((env.run b).network T r x)) ∧
      ∀ A B : List Id, A.Nodup → B.Nodup →
        (∀ u, u ∈ A ↔ (env.run b).network T r x u ∧ Layer env b i p u) →
        (∀ u, u ∈ B ↔ (env.run b).network T r x u ∧ ¬ Layer env b i p u) →
        AtMost ((100-pct)*(A.length*B.length)/100) (fun z : Id × Id =>
          z.1 ∈ A ∧ z.2 ∈ B ∧ (z.2 ∈ (env.run b).memory (p+1) z.1 ∨
            z.1 ∈ (env.run b).memory (p+1) z.2)) := by
  let E := env.run b
  have lift {v} : Layer env b i p v → Layer env b i (p+Δ) v :=
    fun g => g.imp_right (fun m => retainID env m (by omega))
  obtain ⟨x,y,h,e,c,n,t,l,u,z⟩ := stalledLayer (p := p+Δ) ok lt (by omega) hi pos bond ne
    (fun m => blind (retainID env m (by omega))) prior
    (fun s a' g v w m => lift (stall s a' g v w m))
  have cx : Layer env b i p x := c.elim (fun eq => .inl eq) (fun m =>
    stall _ (by omega) le_rfl _ h (retainID env m (by omega)))
  obtain ⟨r,l',u',a',g,no,cost,big⟩ := deniedInside adm h e (fun eq => n (eq ▸ c)) l (by omega) z
  refine ⟨r,x,y,l',by omega,a',g,cx,fun m => n (lift m),no,cost,big,?_⟩
  intro A B na nb ma mb
  have dis : ∀ v ∈ A, v ∉ B := fun v m w => ((mb v).mp w).2 ((ma v).mp m).2
  have cover : ∀ v, E.network T r x v ↔ v ∈ A ∨ v ∈ B := by
    intro v
    rw [ma,mb]; tauto
  apply AtMost.mono ((adm b).2.2.2.1 r x A B na nb dis cover)
  rintro ⟨v,w⟩ ⟨mv,mw,dial⟩
  refine ⟨mv,mw,?_⟩
  intro av
  have win : ∀ s, p+Δ ≤ s → s ≤ p+Δ+Δ → E.linked s v w := by
    intro s L R
    rcases dial with m|m
    · exact enabled env m (ok p (by omega) v w) L (fun q' L' R' => av q' (by omega) (by omega))
    exact reverseLink E (enabled env m (ok p (by omega) w v) L
      (fun q' L' R' => E.allowed_symm (av q' (by omega) (by omega))))
  obtain ⟨nw,miss⟩ := (mb w).mp mw
  apply miss
  apply stall r (by omega) l' w (.peer a' nw)
  apply retainID env (s := p+Δ+Δ) _ (by omega)
  rcases ((ma v).mp mv).2 with eq|m
  · subst v; exact (stored E (reverseLink E (win _ (by omega) le_rfl))).2
  exact relayID env (retainID env m (show p ≤ p+Δ by omega)) win

/-- One origin's progress in a fixed historical class: a new recipient or
an actual charged loss on the informed side. Neither depends on the target peer. -/
def Pulse (env : Environment (proto Id q) Δ) (b : Randomness Id) (T r s : Nat) (u : Id) :=
  (∃ t ≤ r, s+Δ ≤ t ∧ ∃ v, Past (env.run b) T r u t v ∧ ¬ Layer env b u s v ∧
    u ∈ (env.run b).memory (s+Δ+Δ+1) v) ∨
  ∃ t, s+Δ ≤ t ∧ t < s+Δ+Δ ∧ ∃ v, Past (env.run b) T r u t v ∧
    Layer env b u s v ∧ ∃ c, (env.run b).Near t v c

/-- Parent parallelPulse. Silence implies the *whole* historical class
already had this origin, even when the class was not yet bonded at s. -/
theorem silentOrigin (adm : env.Admissible k T n₀ a f pct W)
    (ok : Ready env H b) (lt : d < H) (lo : d-T+Δ ≤ p)
    (hi : p+Δ+Δ ≤ d) (pos : 0 < Δ) {i j : Id}
    (bond : (env.run b).Bonded T d i j) (ne : i ≠ j)
    (prior : ∀ u v, (env.run b).Bonded T (p+Δ) u v → Path (Inside (env.run b) T (p+Δ)) u v)
    (quiet : ¬ Pulse env b T d p i) : i ∈ (env.run b).memory (p+1) j := by
  by_contra blind
  obtain ⟨x,y,h,e,c,n,t,l,u,z⟩ := stalledLayer ok lt lo hi pos bond ne blind prior
    (fun s a' g v w m => Classical.byContradiction fun miss => quiet (.inl ⟨s,a',g,v,w,miss,m⟩))
  obtain ⟨r,l',u',a',_,_,cost,_⟩ := deniedInside adm h e (fun eq => n (eq ▸ c)) l (by omega) z
  exact quiet (.inr ⟨r,l',u'.trans_le u,x,a',c,cost⟩)

/-- Parent gapBudget. Same loss, same split, all preceding two-delay
windows simultaneously. Both origins of every pair outside the budget
must progress; no injectivity of losses across origins is assumed. -/
theorem parallelPulse (adm : env.Admissible k T n₀ a f pct W)
    (ok : Ready env H b) (lt : d < H) (lo : d-T+Δ ≤ p)
    (hi : p+Δ+Δ+Δ ≤ d) (pos : 0 < Δ) {i j : Id}
    (bond : (env.run b).Bonded T d i j) (ne : i ≠ j)
    (blind : i ∉ (env.run b).memory (d-Δ+1) j)
    (prior : ∀ t < d, ∀ u v, (env.run b).Bonded T t u v → Path (Inside (env.run b) T t) u v)
    (stall : ∀ t ≤ d, p+Δ+Δ ≤ t → ∀ v, Past (env.run b) T d i t v →
      i ∈ (env.run b).memory (p+Δ+Δ+Δ+1) v → Layer env b i p v) :
    ∃ r x y, p+Δ+Δ ≤ r ∧ r < p+Δ+Δ+Δ ∧ Past (env.run b) T d i r x ∧
      Inside (env.run b) T r x y ∧ Layer env b i p x ∧ ¬ Layer env b i p y ∧
      (∃ c, (env.run b).Near r x c) ∧ (¬ ∃ n < n₀, AtMost n ((env.run b).network T r x)) ∧
      ∀ A B : List Id, A.Nodup → B.Nodup →
        (∀ u, u ∈ A ↔ (env.run b).network T r x u ∧ Layer env b i p u) →
        (∀ u, u ∈ B ↔ (env.run b).network T r x u ∧ ¬ Layer env b i p u) →
        AtMost ((100-pct)*(A.length*B.length)/100) (fun z : Id × Id =>
          z.1 ∈ A ∧ z.2 ∈ B ∧ ∃ s, r-T+Δ ≤ s ∧ s ≤ p ∧
            (¬ Pulse env b T r s z.1 ∨ ¬ Pulse env b T r s z.2)) := by
  obtain ⟨r,x,y,L,R,h,e,c,n,_,cost,big,lim⟩ := stalledCut adm ok lt lo hi pos bond ne blind
    (prior _ (by omega)) stall
  refine ⟨r,x,y,L,R,h,e,c,n,cost,big,?_⟩
  intro A B na nb ma mb
  apply AtMost.mono (lim A B na nb ma mb)
  rintro ⟨u,v⟩ ⟨mu,mv,s,l,g,q'⟩
  obtain ⟨bu,cu⟩ := (ma u).mp mu
  obtain ⟨bv,cv⟩ := (mb v).mp mv
  have uv := Bonded.trans (Bonded.symm bu) bv
  have diff : u ≠ v := fun eq => cv (eq ▸ cu)
  refine ⟨mu,mv,?_⟩
  rcases q' with qu|qv
  · exact .inr (retainID env (silentOrigin adm ok (by omega) l (by omega) pos uv diff
      (prior _ (by omega)) qu) g)
  exact .inl (retainID env (silentOrigin adm ok (by omega) l (by omega) pos uv.symm diff.symm
    (prior _ (by omega)) qv) g)

end Mesh.Replay
