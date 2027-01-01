import MeshProtocol.Aged

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d r : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

def Stays (E : Execution (proto Id q) Δ) (r d : Nat) (x : Id) :=
  ∀ t, r ≤ t → t ≤ d → E.online t x

def BlindRow (E : Execution (proto Id q) Δ) (T r : Nat) (x y : Id) :=
  E.Bonded T r x y ∧ (∀ t, r-T ≤ t → t ≤ r → E.allowed t x y) ∧
  x ∉ E.memory (r-Δ-Δ+1) y ∧ y ∉ E.memory (r-Δ-Δ+1) x

/-- Parent: cohortBound. Charge the first denial, even if the peer
returns before the end of the observation interval. -/
theorem cohortLoss (few : (env.run b).FewChanges k T) (win : d ≤ r+T)
    {x : Id} (live : Stays (env.run b) r d x) :
    let E := env.run b
    AtMost k (fun y => E.online r y ∧ E.linked r x y ∧ ¬ Stays E r d y) := by
  classical
  let E := env.run b
  let P := fun y => E.online r y ∧ E.linked r x y ∧ ¬ Stays E r d y
  have event (y : Id) : ∃ t, P y → r ≤ t ∧ t < d ∧ E.linked t x y ∧ ¬ E.allowed (t+1) x y := by
    by_cases m : P y
    · suffices ∃ t, r ≤ t ∧ t < d ∧ E.linked t x y ∧ ¬ E.allowed (t+1) x y by
        obtain ⟨t,z⟩ := this; exact ⟨t,fun _ => z⟩
      by_contra no
      apply m.2.2
      intro t l g
      suffices E.online t y ∧ E.linked t x y from this.1
      induction t, l using Nat.le_induction with
      | base => exact ⟨m.1,m.2.1⟩
      | succ t l ih =>
        have old := (ih (by omega)).2
        have av : E.allowed (t+1) x y := by_contra fun n => no ⟨t,l,g,old,n⟩
        exact ⟨(E.allowed_online (E.allowed_symm av)).1,(E.link_next _ _ _).mpr
          ⟨av,.inl old,noClose env _ _ _ _,noClose env _ _ _ _⟩⟩
    exact ⟨r,fun a => (m a).elim⟩
  choose t ht using event
  refine (few r x).of_injective (fun y => (t y,if E.online (t y+1) y then Change.broken y else .off y)) ?_ ?_
  · intro y z eq
    split_ifs at eq <;> simp at eq <;> tauto
  intro y m
  obtain ⟨l,g,e,n⟩ := ht y m
  refine ⟨l,by dsimp; omega,?_⟩
  split_ifs with o
  · exact ⟨e,live _ (by omega) g,o,n⟩
  refine ⟨?_,o,.inr e⟩
  have rev := reverseLink E e
  generalize t y = s at rev ⊢
  cases s with
  | zero => exact (E.no_links _ _ rev).elim
  | succ s => exact (E.allowed_online ((E.link_next _ _ _).mp rev).1).1

/-- Parent: firstBlind. Count all departures of a fixed historical class
across the entire interval, rather than adding per-tick budgets. -/
theorem cohortBound (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (delay : Δ+Δ ≤ T) (age : T ≤ r) (lt : r < H)
    (win : d ≤ r+T) (cap : ∀ x, AtMost h (BlindRow (env.run b) T r x))
    {u : Id} (on : (env.run b).online r u) (live : Stays (env.run b) r d u) :
    let E := env.run b
    ∀ M : List Id, M.Nodup → (∀ y ∈ M, E.Bonded T r u y ∧ ¬ Stays E r d y) →
      pct*M.length ≤ 100*(k+h) := by
  classical
  let E := env.run b
  let N := E.network T r u
  let S := Stays E r d
  let L := (Finset.univ : Finset Id).toList
  let A := L.filter fun x => decide (N x ∧ S x)
  let B := L.filter fun x => decide (N x ∧ ¬ S x)
  have ma (x) : x ∈ A ↔ N x ∧ S x := by simp [A,L]
  have mb (x) : x ∈ B ↔ N x ∧ ¬ S x := by simp [B,L]
  intro _ M nd all
  have sub : M.length ≤ B.length := nd.length_le_of_subset (fun y m => (mb y).mpr (all y m))
  apply (Nat.mul_le_mul_left pct sub).trans
  by_contra! wide
  obtain ⟨x,mx,row⟩ := heavyStableRow env adm pctOk b u A B
    (List.Nodup.filter _ (Finset.nodup_toList _)) (List.Nodup.filter _ (Finset.nodup_toList _))
    (fun x m n => ((mb x).mp n).2 ((ma x).mp m).2)
    (by intro x; rw [ma,mb]; tauto) (List.length_pos_of_mem ((ma u).mpr ⟨.self on,live⟩)) wide
  obtain ⟨nx,sx⟩ := (ma x).mp mx
  apply row
  intro D dup pairs
  by_contra! long
  obtain ⟨y,m,n,g⟩ := (cohortLoss (adm b).1 win sx).exists_neither (cap x) dup long
  obtain ⟨my,av⟩ := pairs y m
  obtain ⟨ny,off⟩ := (mb y).mp my
  apply n
  refine ⟨ny.symm.onlineLeft,?_,off⟩
  by_cases a : y ∈ E.memory (r-Δ-Δ+1) x
  · exact enabled env a (ok _ (by omega) x y) (by omega) (fun z l s => av z (by omega) s)
  by_cases c : x ∈ E.memory (r-Δ-Δ+1) y
  · exact reverseLink E (enabled env c (ok _ (by omega) y x) (by omega)
      (fun z l s => E.allowed_symm (av z (by omega) s)))
  exact (g ⟨nx.symm.trans ny,av,c,a⟩).elim

/-- Failure implies a first excessive blind row. All earlier cohorts with
one continuous survivor lose only a bounded number of distinct members. -/
theorem firstBlind (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < Δ) (delay : Δ+Δ ≤ T) (pctOk : pct ≤ 100) (size : 200*(k+h) < pct*n₀)
    (fail : ¬ (env.run b).KeepsBonds T H) :
    let E := env.run b
    ∃ d i, T ≤ d ∧ d+1 < H ∧ ¬ AtMost h (BlindRow E T d i) ∧
      (∀ t ≤ d, ∀ x y, E.Bonded T t x y → Path (Aged E T t) x y) ∧
      (∀ r, T ≤ r → r < d → ∀ x, AtMost h (BlindRow E T r x)) ∧
      ∀ r, T ≤ r → r < d → d ≤ r+T → ∀ u, Stays E r d u →
        ∀ M : List Id, M.Nodup → (∀ y ∈ M, E.Bonded T r u y ∧ ¬ Stays E r d y) →
          pct*M.length ≤ 100*(k+h) := by
  classical
  let E := env.run b
  obtain ⟨z,x,age,lt,_,prior,bad⟩ := agedDensity ok adm pos delay pctOk size fail
  let P := fun t => T ≤ t ∧ ∃ i, ¬ AtMost h (BlindRow E T t i)
  have ez : P z := ⟨age,x,fun cap => bad (cap.mono (fun _ m => ⟨m.1,m.2.1,m.2.2.2.2⟩))⟩
  have ex : ∃ t, P t := ⟨z,ez⟩
  have le := Nat.find_min' ex ez
  obtain ⟨l,i,n⟩ := Nat.find_spec ex
  have caps : ∀ r, T ≤ r → r < Nat.find ex → ∀ y, AtMost h (BlindRow E T r y) := by
    intro r a g y
    by_contra miss
    exact Nat.find_min ex g ⟨a,y,miss⟩
  refine ⟨Nat.find ex,i,l,by omega,n,fun t m => prior t (m.trans le),caps,?_⟩
  intro r a g w u s
  exact cohortBound ok adm pctOk delay a (by omega) w (caps r a g) (s r le_rfl g.le) s

/-- Parent: coneAttrition. The last uninterrupted members cannot all
leave together: charge that batch to the continuing cone representative. -/
theorem cohortAnchor (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (delay : Δ+Δ ≤ T) (age : T ≤ r) (rd : r ≤ d) (lt : d < H)
    (win : d ≤ r+T) (cap : ∀ t, r ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {i u : Id} (past : Past (env.run b) T d i r u)
    {L : List Id} (nd : L.Nodup) (all : ∀ y ∈ L, (env.run b).Bonded T r u y)
    (wide : 200*(k+h) < pct*L.length) :
    ∃ x, (env.run b).Bonded T r u x ∧ Stays (env.run b) r d x := by
  classical
  let E := env.run b
  suffices ∀ t, r ≤ t → t ≤ d → ∃ x, E.Bonded T r u x ∧ Stays E r t x from this d rd le_rfl
  intro t l
  induction t, l using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil L (show L ≠ [] by intro e; simp [e] at wide)
    exact ⟨y,all y m,fun z a c => (Nat.le_antisymm a c) ▸ (all y m).symm.onlineLeft⟩
  | succ t l ih =>
    intro g
    obtain ⟨x,bx,sx⟩ := ih (by omega)
    by_contra no
    have gone (y) (byy : E.Bonded T r u y) (sy : Stays E r t y) : ¬ E.online (t+1) y := by
      intro o
      refine no ⟨y,byy,?_⟩
      intro z a c
      rcases c.eq_or_lt with e | e
      · exact e.symm ▸ o
      exact sy z a (by omega)
    obtain ⟨s,_,_,live,off,_,z,zx,oz,_⟩ := Past.depart adm past bx rd
      (fun stay => gone x bx sx (stay _ (by omega) g))
    have eq : s = t := by
      by_cases e : s < t
      · exact (off (sx _ (by omega) e)).elim
      by_contra n
      exact gone x bx sx (live _ (by omega) (by omega))
    subst s
    let p := fun y => decide (Stays E r t y)
    have early := cohortBound ok adm pctOk delay age (by omega) (show t ≤ r+T by omega)
      (cap r le_rfl (by omega)) bx.symm.onlineLeft sx (L.filter (!p ·)) (nd.filter _) (by
        intro y m
        simp [p] at m
        exact ⟨bx.symm.trans (all y m.1),m.2⟩)
    have sz : Stays E t (t+1) z := by
      intro j a c
      rcases a.eq_or_lt with e | e
      · exact e ▸ zx.onlineLeft
      exact (show t+1 = j by omega) ▸ oz
    have late := cohortBound ok adm pctOk delay (age.trans l) (by omega)
      (show t+1 ≤ t+T by omega) (cap t l g) zx.onlineLeft sz (L.filter p) (nd.filter _) (by
        intro y m
        simp [p] at m
        have byy := all y m.1
        refine ⟨zx.trans ?_,fun stay => gone y byy m.2 (stay _ (by omega) le_rfl)⟩
        suffices ∀ j, r ≤ j → j ≤ t → E.Bonded T j x y from this t l le_rfl
        intro j a
        induction j, a using Nat.le_induction with
        | base => exact fun _ => bx.symm.trans byy
        | succ j a step => exact fun c => (step (by omega)).keep (sx _ (by omega) c) (m.2 _ (by omega) c))
    rw [filter_split p L, Nat.mul_add pct] at wide
    omega

/-- Parent: survivorProgress. In a historical class reaching the target,
even a list containing only interrupted members has a uniform bound. -/
theorem coneAttrition (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (delay : Δ+Δ ≤ T) (age : T ≤ r) (rd : r < d) (lt : d < H)
    (win : d ≤ r+T) (cap : ∀ t, r ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {i u : Id} (past : Past (env.run b) T d i r u)
    {M : List Id} (nd : M.Nodup)
    (lost : ∀ y ∈ M, (env.run b).Bonded T r u y ∧ ¬ Stays (env.run b) r d y) :
    pct*M.length ≤ 200*(k+h) := by
  by_contra! wide
  obtain ⟨x,bx,sx⟩ := cohortAnchor ok adm pctOk delay age rd.le lt win cap past nd
    (fun y m => (lost y m).1) wide
  have few := cohortBound ok adm pctOk delay age (rd.trans lt) win (cap r le_rfl rd)
    bx.symm.onlineLeft sx M nd (fun y m => ⟨bx.symm.trans (lost y m).1,(lost y m).2⟩)
  omega

/-- Parent: bounded historical flooding. Count survivors learning within
one delay, even if the source of the relay departs immediately afterwards. -/
theorem survivorProgress (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ r)
    (rd : r < d) (lt : d < H) (win : d ≤ r+T)
    (cap : ∀ t, r ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {i u j : Id} (past : Past (env.run b) T d i r u)
    (holder : Layer env b j (r-Δ) u) (on : (env.run b).online r u)
    {M : List Id} (nd : M.Nodup)
    (remote : ∀ y ∈ M, (env.run b).Bonded T r u y ∧ ¬ Layer env b j (r-Δ) y)
    {n : Nat} (wide : 100*(h+(200*(k+h)/pct+n)) < pct*M.length) :
    let E := env.run b
    ¬ AtMost n (fun y => E.Bonded T r u y ∧ Stays E r d y ∧ E.Bonded T d i y ∧
      ¬ Layer env b j (r-Δ) y ∧ j ∈ E.memory (r+1) y) := by
  classical
  let E := env.run b
  let N := E.network T r u
  let S := Layer env b j (r-Δ)
  let L := (Finset.univ : Finset Id).toList
  let A := L.filter fun x => decide (N x ∧ S x)
  let B := L.filter fun x => decide (N x ∧ ¬ S x)
  have ma (x) : x ∈ A ↔ N x ∧ S x := by simp [A,L]
  have mb (x) : x ∈ B ↔ N x ∧ ¬ S x := by simp [B,L]
  have sub : M.length ≤ B.length := nd.length_le_of_subset (fun y m => (mb y).mpr (remote y m))
  obtain ⟨x,mx,row⟩ := heavyStableRow env adm pctOk b u A B
    (List.Nodup.filter _ (Finset.nodup_toList _)) (List.Nodup.filter _ (Finset.nodup_toList _))
    (fun x m n => ((mb x).mp n).2 ((ma x).mp m).2)
    (by intro x; rw [ma,mb]; tauto) (List.length_pos_of_mem ((ma u).mpr ⟨.self on,holder⟩))
    (wide.trans_le (Nat.mul_le_mul_left pct sub))
  obtain ⟨nx,sx⟩ := (ma x).mp mx
  have lost : AtMost (200*(k+h)/pct) (fun y => N y ∧ ¬ Stays E r d y) := by
    intro D dup all
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.mul_comm]
    exact coneAttrition ok adm pctOk delay age rd lt win cap past dup all
  intro _ small
  apply row
  intro D dup pairs
  by_contra! long
  let p := fun y => decide (BlindRow E T r x y)
  have few := cap r le_rfl rd x (D.filter p) (dup.filter _) (by
    intro y m; simpa [p] using (List.mem_filter.mp m).2)
  rw [filter_split p D] at long
  have many := Nat.lt_of_add_lt_add_left (show (D.filter p).length + (200*(k+h)/pct+n) <
      (D.filter p).length + (D.filter (!p ·)).length from
    lt_of_le_of_lt (Nat.add_le_add_right few _) long)
  obtain ⟨y,m,stay,other⟩ := lost.exists_neither small (dup.filter _) many
  simp [p] at m
  obtain ⟨my,av⟩ := pairs y m.1
  obtain ⟨ny,ns⟩ := (mb y).mp my
  have sy : Stays E r d y := by_contra fun off => stay ⟨ny,off⟩
  apply other
  refine ⟨ny,sy,past.liftBond ny sy,ns,?_⟩
  have see := m.2
  clear long many wide few lost small stay other
  have links : ∀ t, r-Δ ≤ t → t ≤ r → E.linked t x y := by
    intro t l g
    by_cases a : y ∈ E.memory (r-Δ-Δ+1) x
    · exact enabled env a (ok _ (by omega) x y) (by omega) (fun z c s => av z (by omega) (s.trans g))
    by_cases c : x ∈ E.memory (r-Δ-Δ+1) y
    · exact reverseLink E (enabled env c (ok _ (by omega) y x) (by omega)
        (fun z a s => E.allowed_symm (av z (by omega) (s.trans g))))
    exact (see ⟨nx.symm.trans ny,av,c,a⟩).elim
  rcases sx with eq | mem
  · subst j; exact (stored E (reverseLink E (links r (by omega) le_rfl))).2
  have got := relayID env mem (fun t l g => links t l (by omega))
  rwa [Nat.sub_add_cancel (show Δ ≤ r by omega)] at got

end Mesh.Replay
