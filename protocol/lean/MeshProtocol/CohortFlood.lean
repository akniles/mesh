import MeshProtocol.FirstBlind

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d r : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: bounded historical flooding. Count against *any* lower bound on
class size. In the reverse cut a stable nonblind neighbour of a stalled
receiver cannot be an old holder, regardless of which endpoint dialled. -/
theorem wholeProgress (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ r)
    (rd : r < d) (lt : d < H) (win : d ≤ r+T)
    (cap : ∀ t, r ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {i u j v : Id} (past : Past (env.run b) T d i r u)
    (holder : Layer env b j (r-Δ) u) (target : (env.run b).Bonded T r u v)
    (miss : ¬ Layer env b j r v)
    {M : List Id} (nd : M.Nodup) (inside : ∀ y ∈ M, (env.run b).Bonded T r u y)
    {n : Nat} (wide : 200*(h+(200*(k+h)/pct+n)) < pct*M.length) :
    let E := env.run b
    ¬ AtMost n (fun y => E.Bonded T r u y ∧ Stays E r d y ∧ E.Bonded T d i y ∧
      ¬ Layer env b j (r-Δ) y ∧ j ∈ E.memory (r+1) y) := by
  classical
  let E := env.run b
  let N := E.network T r u
  let S := Layer env b j r
  let L := (Finset.univ : Finset Id).toList
  let A := L.filter fun x => decide (N x ∧ ¬ S x)
  let B := L.filter fun x => decide (N x ∧ S x)
  have ma (x) : x ∈ A ↔ N x ∧ ¬ S x := by simp [A,L]
  have mb (x) : x ∈ B ↔ N x ∧ S x := by simp [B,L]
  let p := fun x => decide (Layer env b j (r-Δ) x)
  let R := h+(200*(k+h)/pct+n)
  by_cases big : 100*R < pct*(M.filter (!p ·)).length
  · exact survivorProgress ok adm pctOk positive delay age rd lt win cap past holder
      target.onlineLeft (nd.filter _) (by
        intro y m; simp [p] at m; exact ⟨inside y m.1,m.2⟩) big
  have sub : (M.filter p).length ≤ B.length := by
    apply (nd.filter _).length_le_of_subset
    intro y m
    simp [p] at m
    apply (mb y).mpr
    refine ⟨inside y m.1,?_⟩
    rcases m.2 with eq | mem
    · exact .inl eq
    exact .inr (retainID env mem (Nat.sub_le r Δ))
  have high : 100*R < pct*B.length := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left pct sub)
    rw [filter_split p M,Nat.mul_add pct] at wide
    change 200*R < _ at wide
    omega
  obtain ⟨x,mx,row⟩ := heavyStableRow (d := r) env adm pctOk b u A B
    (List.Nodup.filter _ (Finset.nodup_toList _)) (List.Nodup.filter _ (Finset.nodup_toList _))
    (fun x m n => ((ma x).mp m).2 ((mb x).mp n).2)
    (by intro x; rw [ma,mb]; by_cases s : S x <;> simp [s,N,E]) (List.length_pos_of_mem ((ma v).mpr ⟨target,miss⟩)) high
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
  let blind := fun y => decide (BlindRow E T r x y)
  have few := cap r le_rfl rd x (D.filter blind) (dup.filter _) (by
    intro y m; simpa [blind] using (List.mem_filter.mp m).2)
  rw [filter_split blind D] at long
  have many := Nat.lt_of_add_lt_add_left (show (D.filter blind).length + (200*(k+h)/pct+n) <
      (D.filter blind).length + (D.filter (!blind ·)).length from
    lt_of_le_of_lt (Nat.add_le_add_right few _) long)
  obtain ⟨y,m,stay,other⟩ := lost.exists_neither small (dup.filter _) many
  simp [blind] at m
  obtain ⟨my,av⟩ := pairs y m.1
  obtain ⟨ny,sy⟩ := (mb y).mp my
  have live : Stays E r d y := by_contra fun off => stay ⟨ny,off⟩
  have see := m.2
  clear long many wide few lost small stay high big sub
  have links : ∀ t, r-Δ ≤ t → t ≤ r → E.linked t x y := by
    intro t l g
    by_cases a : y ∈ E.memory (r-Δ-Δ+1) x
    · exact enabled env a (ok _ (by omega) x y) (by omega) (fun z c s => av z (by omega) (s.trans g))
    by_cases c : x ∈ E.memory (r-Δ-Δ+1) y
    · exact reverseLink E (enabled env c (ok _ (by omega) y x) (by omega)
        (fun z a s => E.allowed_symm (av z (by omega) (s.trans g))))
    exact (see ⟨nx.symm.trans ny,av,c,a⟩).elim
  have fresh : ¬ Layer env b j (r-Δ) y := by
    intro old
    apply sx
    right
    rcases old with eq | mem
    · subst j; exact (stored E (links r (by omega) le_rfl)).2
    have got := relayID env mem (fun t l g => reverseLink E (links t l (by omega)))
    rwa [Nat.sub_add_cancel (show Δ ≤ r by omega)] at got
  exact other ⟨ny,live,past.liftBond ny live,fresh,sy.resolve_left (fun e => fresh (.inl e))⟩

/-- Parent frozenCut: count the first interruption even for peers that
remain online and reconnect before d. -/
theorem frozenLoss (few : (env.run b).FewChanges k T) (win : d ≤ r+T)
    {x : Id} (live : Stays (env.run b) r d x) :
    let E := env.run b
    AtMost k (fun y => E.linked r x y ∧ ¬ ∀ t, r ≤ t → t ≤ d → E.linked t x y) := by
  classical
  let E := env.run b
  let P := fun y => E.linked r x y ∧ ¬ ∀ t, r ≤ t → t ≤ d → E.linked t x y
  have event (y : Id) : ∃ t, P y → r ≤ t ∧ t < d ∧ E.linked t x y ∧ ¬ E.allowed (t+1) x y := by
    by_cases m : P y
    · suffices ∃ t, r ≤ t ∧ t < d ∧ E.linked t x y ∧ ¬ E.allowed (t+1) x y by
        obtain ⟨t,z⟩ := this; exact ⟨t,fun _ => z⟩
      by_contra no
      apply m.2
      intro t l g
      induction t, l using Nat.le_induction with
      | base => exact m.1
      | succ t l ih =>
        have old := ih (by omega)
        have av : E.allowed (t+1) x y := by_contra fun n => no ⟨t,l,g,old,n⟩
        exact (E.link_next _ _ _).mpr ⟨av,.inl old,noClose env _ _ _ _,noClose env _ _ _ _⟩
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

/-- Parent frozen flooding. Put every departure on the far side. A heavy
surviving row has > n uninterrupted neighbours on that side. -/
theorem frozenCut (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (delay : Δ+Δ ≤ T) (age : T ≤ r) (rd : r ≤ d) (lt : d < H)
    (win : d ≤ r+T) (cap : ∀ x, AtMost h (BlindRow (env.run b) T r x))
    (u : Id) (A B : List Id) (na : A.Nodup) (nb : B.Nodup) (dis : ∀ x ∈ A, x ∉ B)
    (cover : ∀ x, (env.run b).network T r u x ↔ x ∈ A ∨ x ∈ B)
    (live : ∀ x ∈ A, Stays (env.run b) r d x) (ne : 0 < A.length)
    {n : Nat} (wide : 100*(h+(k+n)) < pct*B.length) :
    let E := env.run b
    ∃ x ∈ A, ¬ AtMost n (fun y => y ∈ B ∧ Stays E r d y ∧ ∀ t, r ≤ t → t ≤ d → E.linked t x y) := by
  classical
  let E := env.run b
  obtain ⟨x,mx,row⟩ := heavyStableRow (d := r) env adm pctOk b u A B na nb dis cover ne wide
  refine ⟨x,mx,?_⟩
  intro small
  apply row
  intro D dup pairs
  by_contra! long
  let p := fun y => decide (BlindRow E T r x y)
  have few := cap x (D.filter p) (dup.filter _) (by
    intro y m; simpa [p] using (List.mem_filter.mp m).2)
  rw [filter_split p D] at long
  have many := Nat.lt_of_add_lt_add_left (show (D.filter p).length + (k+n) <
      (D.filter p).length + (D.filter (!p ·)).length from
    lt_of_le_of_lt (Nat.add_le_add_right few _) long)
  have lost := frozenLoss (env := env) (b := b) (adm b).1 win (live x mx)
  obtain ⟨y,m,keep,other⟩ := lost.exists_neither small (dup.filter _) many
  simp [p] at m
  obtain ⟨my,av⟩ := pairs y m.1
  have bond : E.Bonded T r x y := ((cover x).mpr (.inl mx)).symm.trans ((cover y).mpr (.inr my))
  have initial : E.linked r x y := by
    by_cases a : y ∈ E.memory (r-Δ-Δ+1) x
    · exact enabled env a (ok _ (by omega) x y) (by omega) (fun z c s => av z (by omega) s)
    by_cases c : x ∈ E.memory (r-Δ-Δ+1) y
    · exact reverseLink E (enabled env c (ok _ (by omega) y x) (by omega)
        (fun z a s => E.allowed_symm (av z (by omega) s)))
    exact (m.2 ⟨bond,av,c,a⟩).elim
  have all : ∀ t, r ≤ t → t ≤ d → E.linked t x y := by_contra fun no => keep ⟨initial,no⟩
  apply other
  refine ⟨my,?_,all⟩
  intro t l g
  have rev := reverseLink E (all t l g)
  cases t with
  | zero => exact (E.no_links _ _ rev).elim
  | succ s => exact (E.allowed_online ((E.link_next _ _ _).mp rev).1).1

/-- Parent frozenRelay. Count growth on the fixed historical denominator. -/
theorem frozenMajority (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ r)
    (rd : r ≤ d) (lt : d < H) (win : d ≤ r+T)
    (cap : ∀ x, AtMost h (BlindRow (env.run b) T r x))
    {u : Id} {L : List Id} (nd : L.Nodup) (cls : ∀ x, x ∈ L ↔ (env.run b).network T r u x)
    (big : 400*(h+k) < L.length) (P : Nat → Id → Prop)
    (seed : ∃ x ∈ L, P 0 x) (live : ∀ s x, P s x → Stays (env.run b) r d x)
    (mono : ∀ s x, s < 200 → P s x → P (s+1) x)
    (step : ∀ s x y, s < 200 → P s x → Stays (env.run b) r d y →
      (∀ t, r ≤ t → t ≤ d → (env.run b).linked t x y) → P (s+1) y) :
    ∃ A : List Id, A.Nodup ∧ (∀ x ∈ A, x ∈ L ∧ P 200 x) ∧ L.length < 2*A.length := by
  classical
  let p := fun s x => decide (P s x)
  let A := fun s => L.filter (p s)
  have ma (s x) : x ∈ A s ↔ x ∈ L ∧ P s x := by simp [A,p]
  let m := L.length / 400 + 1
  have grow (s : Nat) (hs : s ≤ 200) : L.length < 2*(A s).length ∨ s*m < (A s).length := by
    induction s with
    | zero =>
      obtain ⟨x,mx,hx⟩ := seed
      right; rw [Nat.zero_mul]; exact List.length_pos_of_mem ((ma 0 x).mpr ⟨mx,hx⟩)
    | succ s ih =>
      have prev := ih (by omega)
      have inc : (A s).length ≤ ((A (s+1)).filter (p s)).length := by
        apply (nd.filter _).length_le_of_subset
        intro x hx
        obtain ⟨mx,hx⟩ := (ma s x).mp hx
        exact List.mem_filter.mpr ⟨(ma _ _).mpr ⟨mx,mono s x hs hx⟩,by simp [p,hx]⟩
      have split := filter_split (p s) (A (s+1))
      by_cases half : L.length < 2*(A s).length
      · left; omega
      let B := L.filter (!p s ·)
      have mb (x) : x ∈ B ↔ x ∈ L ∧ ¬ P s x := by simp [B,p]
      have wide : 100*(h+(k+L.length/400)) < pct*B.length := by
        have eq : L.length = (A s).length + B.length := filter_split (p s) L
        have le := Nat.mul_le_mul_right B.length positive
        rw [Nat.one_mul] at le
        omega
      obtain ⟨x,hx,many⟩ := frozenCut ok adm pctOk delay age rd lt win cap u (A s) B
        (nd.filter _) (nd.filter _) (fun x a b => ((mb x).mp b).2 ((ma s x).mp a).2)
        (by intro x; rw [← cls,ma,mb]; tauto) (fun x a => live s x ((ma s x).mp a).2)
        (by omega) wide
      have gain : m ≤ ((A (s+1)).filter (!p s ·)).length := by
        by_contra! low
        apply many
        intro D dup all
        apply le_trans _ (Nat.le_of_lt_succ low)
        apply dup.length_le_of_subset
        intro y my
        obtain ⟨hy,stay,links⟩ := all y my
        obtain ⟨ly,no⟩ := (mb y).mp hy
        exact List.mem_filter.mpr ⟨(ma _ _).mpr ⟨ly,step s x y hs ((ma s x).mp hx).2 stay links⟩,
          by simp [p,no]⟩
      right; rw [Nat.succ_mul]; omega
  refine ⟨A 200,nd.filter _,fun x hx => (ma _ _).mp hx,?_⟩
  have endp := grow 200 le_rfl
  dsimp [m] at endp
  omega

end Mesh.Replay
