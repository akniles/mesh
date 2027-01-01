import MeshProtocol.WakeLoss

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)
  {k T n₀ a f pct d : Nat} {W : Nat → Nat} {b : Randomness Id}

theorem losses (few : (env.run b).FewChanges k T) (pos : 0 < T)
    {x : Id} (on : (env.run b).online (d+1) x) :
    AtMost k (fun y => (env.run b).linked d x y ∧ ¬ (env.run b).linked (d+1) x y) := by
  classical
  let E := env.run b
  refine (few d x).of_injective (fun y => (d, if E.online (d+1) y then Change.broken y else .off y)) ?_ ?_
  · intro y z eq
    by_cases h : E.online (d+1) y <;> by_cases i : E.online (d+1) z <;> simp [h,i] at eq <;> exact eq
  intro y h
  refine ⟨le_rfl,by dsimp; omega,?_⟩
  by_cases hy : E.online (d+1) y
  · simp only [ite_true,hy]
    exact ⟨h.1,on,hy,fun av => h.2 ((E.link_next _ _ _).mpr
      ⟨av,.inl h.1,noClose env _ _ _ _,noClose env _ _ _ _⟩)⟩
  simp only [ite_false,hy]
  have online : E.online d y := by
    have l := reverseLink E h.1
    cases d with
    | zero => exact (E.no_links _ _ l).elim
    | succ i => exact (E.allowed_online ((E.link_next _ _ _).mp l).1).1
  exact ⟨online,hy,.inr h.1⟩

omit [Fintype Id] [DecidableEq Id] in
private theorem rows (P : Id × Id → Prop) [DecidablePred P] (A B : List Id)
    (nd : B.Nodup) (bound : ∀ x ∈ A, AtMost k (fun y => y ∈ B ∧ P (x,y))) :
    ((A ×ˢ B).filter (fun z => decide (P z))).length ≤ A.length * k := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    have h := bound x (by simp) (B.filter fun y => decide (P (x,y)))
      (nd.sublist List.filter_sublist) (by intro y hy; simpa using hy)
    change ((B.map (Prod.mk x) ++ (xs ×ˢ B)).filter _).length ≤ _
    rw [List.filter_append,List.length_append,List.filter_map,List.length_map,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun z hz => bound z (by simp [hz]))) h

/-- Parent agedDensity and budgetReplayRepair: extract a heavy row before
choosing a loss or knowledge predicate. -/
theorem heavyStableRow {r : Nat} (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (w : Randomness Id) (u : Id) (A B : List Id)
    (na : A.Nodup) (nb : B.Nodup) (dis : ∀ x ∈ A, x ∉ B)
    (cover : ∀ x, (env.run w).network T d u x ↔ x ∈ A ∨ x ∈ B)
    (nonempty : 0 < A.length) (wide : 100*r < pct*B.length) :
    ∃ x ∈ A, ¬ AtMost r (fun y => y ∈ B ∧ ∀ i, d-T ≤ i → i ≤ d → (env.run w).allowed i x y) := by
  classical
  let P := fun z : Id × Id => ∀ i, d-T ≤ i → i ≤ d → (env.run w).allowed i z.1 z.2
  by_contra no
  have low := rows (k := r) P A B nb (fun x hx =>
    Classical.byContradiction fun bad => no ⟨x,hx,bad⟩)
  have missing := (adm w).2.2.2.1 d u A B na nb dis cover
    ((A ×ˢ B).filter (fun z => !decide (P z))) ((na.product nb).sublist List.filter_sublist) (by
      intro z hz
      obtain ⟨h,p⟩ := List.mem_filter.mp hz
      change z ∈ A.flatMap (fun x => B.map (Prod.mk x)) at h
      obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
      exact ⟨hx,hy,by simpa [P] using p⟩)
  have total := filter_split (fun z => decide (P z)) (A ×ˢ B)
  have len : ∀ L : List Id, (L ×ˢ B).length = L.length * B.length := by
    intro L
    induction L with
    | nil => exact (Nat.zero_mul _).symm
    | cons x xs ih =>
      change (B.map (Prod.mk x) ++ (xs ×ˢ B)).length = _
      simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [len] at total
  have lt := Nat.mul_lt_mul_of_pos_left wide nonempty
  rw [← Nat.mul_assoc,Nat.mul_comm A.length 100,Nat.mul_assoc,← Nat.mul_assoc A.length pct,
    Nat.mul_comm A.length pct,Nat.mul_assoc] at lt
  rw [Nat.sub_mul] at missing
  have cap := Nat.mul_le_mul_right (A.length * B.length) pctOk
  omega

/-- Use density on w but pay losses on b. Only A needs to survive.
Knowledge is required on stable cross pairs only. -/
theorem budgetReplayRepair {h : Nat} (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (pctOk : pct ≤ 100) (w : Randomness Id) (u : Id) (A B : List Id)
    (na : A.Nodup) (nb : B.Nodup) (dis : ∀ x ∈ A, x ∉ B)
    (cover : ∀ x, (env.run w).network T d u x ↔ x ∈ A ∨ x ∈ B)
    (nonempty : 0 < A.length) (wide : 100*(k+h) < pct*B.length)
    (on : ∀ x ∈ A, (env.run b).online (d+1) x)
    (ready : ∀ x ∈ A, AtMost h (fun y => y ∈ B ∧ (∀ i, d-T ≤ i → i ≤ d → (env.run b).allowed i x y) ∧
      ¬ ((y ∈ (env.run b).memory (d-Δ+1) x ∧ gate q ((env.run b).bits (d-Δ) x) y = true) ∨
         (x ∈ (env.run b).memory (d-Δ+1) y ∧ gate q ((env.run b).bits (d-Δ) y) x = true))))
    (age : T ≤ d) : ∃ x ∈ A, ∃ y ∈ B, (env.run b).linked (d+1) x y := by
  by_contra no
  obtain ⟨x,hx,longRow⟩ := heavyStableRow env adm pctOk w u A B na nb dis cover nonempty wide
  apply longRow
  intro L nd all
  by_contra! long
  obtain ⟨y,m,keep,ok⟩ := (losses env (adm b).1 pos (on x hx)).exists_neither (ready x hx) nd long
  obtain ⟨hy,stable⟩ := all y m
  have av : ∀ i, d-T ≤ i → i ≤ d → (env.run b).allowed i x y :=
    fun i l r => (env.allowed_is_fixed w b _ _ _).mp (stable i l r)
  have dial := Classical.byContradiction fun bad => ok ⟨hy,av,bad⟩
  apply keep
  refine ⟨?_,fun l => no ⟨x,hx,y,hy,l⟩⟩
  rcases dial with ⟨m,g⟩ | ⟨m,g⟩
  · exact enabled env m g (by omega) (fun i l r => av i (by omega) r)
  exact reverseLink (env.run b) (enabled env m g (by omega)
    (fun i l r => (env.run b).allowed_symm (av i (by omega) r)))

theorem largeReplayRepair (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (pctOk : pct ≤ 100) (w : Randomness Id) (u : Id) (A B : List Id)
    (na : A.Nodup) (nb : B.Nodup) (dis : ∀ x ∈ A, x ∉ B)
    (cover : ∀ x, (env.run w).network T d u x ↔ x ∈ A ∨ x ∈ B)
    (nonempty : 0 < A.length) (wide : 100*k < pct*B.length)
    (on : ∀ x ∈ A, (env.run b).online (d+1) x)
    (ready : ∀ x ∈ A, ∀ y ∈ B, (∀ i, d-T ≤ i → i ≤ d → (env.run b).allowed i x y) →
      y ∈ (env.run b).memory (d-Δ+1) x ∧ gate q ((env.run b).bits (d-Δ) x) y = true)
    (age : T ≤ d) : ∃ x ∈ A, ∃ y ∈ B, (env.run b).linked (d+1) x y := by
  refine budgetReplayRepair env (h := 0) adm pos delay pctOk w u A B na nb dis cover nonempty wide on ?_ age
  intro x hx L _ all
  cases L with
  | nil => exact le_rfl
  | cons y ys =>
    obtain ⟨hy,av,no⟩ := all y (by simp)
    exact (no (.inl (ready x hx y hy av))).elim

def WakeEdge (b : Randomness Id) (s T : Nat) (x y : Id) :=
  ((env.run b).contact s x y ∨ (env.run b).contact s y x ∨ ∃ r < s, (env.run b).linked r x y) ∧
    ∀ i, s ≤ i → i ≤ s+T → (env.run b).allowed i x y

theorem wakeChain {s n : Nat} {x y : Id} (p : Within (WakeEdge env b s T) n x y)
    (bits : ∀ i j : Id, gate q ((env.run b).bits s i) j = true) (time : n*Δ ≤ T) :
    x = y ∨ x ∈ (env.run b).memory (s+n*Δ+1) y := by
  let E := env.run b
  have link {u v i} (e : WakeEdge env b s T u v) (l : s+Δ ≤ i) (h : i ≤ s+T) : E.linked i u v := by
    obtain ⟨c,av⟩ := e
    have a' := av s le_rfl (by omega)
    rcases c with c | c | ⟨r,rlt,old⟩
    · exact enabled env (remembered env c (E.allowed_online a').1 le_rfl) (bits u v) l
        (fun j lo hi => av j lo (hi.trans h))
    · exact reverseLink E (enabled env (remembered env c (E.allowed_online (E.allowed_symm a')).1 le_rfl)
        (bits v u) l (fun j lo hi => E.allowed_symm (av j lo (hi.trans h))))
    exact enabled env (retainID env (stored E old).2 rlt.le) (bits u v) l
      (fun j lo hi => av j lo (hi.trans h))
  induction p with
  | here => exact .inl rfl
  | @next j x u v p e ih =>
    rw [Nat.succ_mul] at time ⊢
    right
    rcases ih (by omega) with eq | m
    · subst u
      exact (stored E (reverseLink E (link e (by omega) (by omega)))).2
    by_cases zero : j = 0
    · subst j
      cases p
      exact (stored E (reverseLink E (link e (by omega) (by omega)))).2
    have lb : Δ ≤ j*Δ := by simpa using Nat.mul_le_mul_right Δ (show 1 ≤ j by omega)
    rw [← Nat.add_assoc s]
    exact relayID env m (fun i l h => link e (by omega) (by omega))

theorem mixedReplayRepair {s : Nat} (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (pctOk : pct ≤ 100) (w : Randomness Id) (u : Id) (A B : List Id)
    (na : A.Nodup) (nb : B.Nodup) (dis : ∀ x ∈ A, x ∉ B)
    (cover : ∀ x, (env.run w).network T (s+T) u x ↔ x ∈ A ∨ x ∈ B)
    (nonempty : 0 < A.length) (wide : 100*k < pct*B.length)
    (on : ∀ x ∈ A, (env.run b).online (s+T+1) x)
    (bits : ∀ i j : Id, gate q ((env.run b).bits s i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+T-Δ) i) j = true)
    (routes : ∀ x ∈ A, ∀ y ∈ B, (∀ i, s ≤ i → i ≤ s+T → (env.run b).allowed i x y) →
      ∃ n, n*Δ+Δ ≤ T ∧ Within (WakeEdge env b s T) n y x) :
    ∃ x ∈ A, ∃ y ∈ B, (env.run b).linked (s+T+1) x y := by
  refine largeReplayRepair env adm pos delay pctOk w u A B na nb dis cover nonempty wide on ?_ (by omega)
  intro x hx y hy av
  obtain ⟨n,time,p⟩ := routes x hx y hy (fun i l h => av i (by omega) h)
  rcases wakeChain env p bits (by omega) with rfl | m
  · exact (dis _ hx hy).elim
  exact ⟨retainID env m (by omega),last x y⟩

/-- Either orientation may pay for departed members. Failure forces many
stable peers not yet in the actual retry table of a single survivor. -/
theorem confinedObstruction {h : Nat} (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < T) (delay : Δ ≤ T) (pctOk : pct ≤ 100) (age : T ≤ d)
    (w : Randomness Id) (u v : Id) (bond : (env.run w).Bonded T d u v)
    (big : ¬ ∃ n < n₀, AtMost n ((env.run w).network T d u))
    (size : 200*(k+h) < pct*n₀)
    (ou : (env.run b).online (d+1) u) (ov : (env.run b).online (d+1) v)
    (last : ∀ i j : Id, gate q ((env.run b).bits (d-Δ) i) j = true)
    (R : Id → Id → Prop)
    (inside : ∀ i j, (env.run w).network T d u i → (env.run w).network T d u j →
      (env.run b).linked (d+1) i j → R i j)
    (fail : ¬ Path R u v) :
    ∃ i, (env.run w).network T d u i ∧ (env.run b).online (d+1) i ∧
      ¬ AtMost h (fun j => (env.run w).network T d u j ∧ i ≠ j ∧
        (∀ t, d-T ≤ t → t ≤ d → (env.run b).allowed t i j) ∧
        j ∉ (env.run b).memory (d-Δ+1) i ∧ i ∉ (env.run b).memory (d-Δ+1) j ∧
        ((env.run b).online (d+1) j → ¬ (Path R u i ↔ Path R u j))) := by
  classical
  let E := env.run b
  let N := (env.run w).network T d u
  let O := E.online (d+1)
  let C := Path R u
  let L := (Finset.univ : Finset Id).toList
  let B := fun P : Id → Prop => L.filter fun i => decide (N i ∧ ¬ (O i ∧ P i))
  have mb (P : Id → Prop) (i) : i ∈ B P ↔ N i ∧ ¬ (O i ∧ P i) := by simp [B,L]; tauto
  by_contra no
  have narrow (P : Id → Prop) (same : ∀ i j, (C i ↔ C j) → P i → P j)
      (cl : ∀ i j, N i → N j → E.linked (d+1) i j → P i → P j)
      (x : Id) (nx : N x) (ox : O x) (px : P x) : pct*(B P).length ≤ 100*(k+h) := by
    by_contra! wide
    let A := L.filter fun i => decide (N i ∧ O i ∧ P i)
    have ma (i) : i ∈ A ↔ N i ∧ O i ∧ P i := by simp [A,L]
    have dis : ∀ i ∈ A, i ∉ B P := fun i m g => ((mb P i).mp g).2 ((ma i).mp m).2
    have na : A.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
    have nb : (B P).Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
    have cover : ∀ i, N i ↔ i ∈ A ∨ i ∈ B P := by intro i; rw [ma,mb]; tauto
    have cross := budgetReplayRepair env (b := b) adm pos delay pctOk w u A (B P) na nb dis cover
      (List.length_pos_of_mem ((ma x).mpr ⟨nx,ox,px⟩)) wide (fun i m => ((ma i).mp m).2.1)
    have ex : ∃ i ∈ A, ∃ j ∈ B P, E.linked (d+1) i j := by
      refine cross ?_ age
      intro i mi
      obtain ⟨ni,oi,pi⟩ := (ma i).mp mi
      apply AtMost.mono (Classical.byContradiction (fun bad => no ⟨i,ni,oi,bad⟩))
      rintro j ⟨mj,av,bad⟩
      exact ⟨((mb P j).mp mj).1,fun e => dis i mi (e.symm ▸ mj),av,
        (fun m => bad (.inl ⟨m,last i j⟩)),(fun m => bad (.inr ⟨m,last j i⟩)),
        fun oj eq => ((mb P j).mp mj).2 ⟨oj,same i j eq pi⟩⟩
    obtain ⟨i,mi,j,mj,l⟩ := ex
    exact ((mb P j).mp mj).2 ⟨(E.allowed_online ((E.link_next _ _ _).mp (reverseLink E l)).1).1,
      cl i j ((ma i).mp mi).1 ((mb P j).mp mj).1 l ((ma i).mp mi).2.2⟩
  let D := fun i => ¬ C i
  have l := narrow C (fun _ _ e => e.mp) (fun _ _ ni nj e p => p.next (inside _ _ ni nj e)) u (.self bond.onlineLeft) ou (.here _)
  have r := narrow D (fun _ _ e => mt e.mpr) (fun _ _ ni nj e p a => p (a.next (inside _ _ nj ni (reverseLink E e)))) v bond ov fail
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
theorem remoteBranchObstruction {h : Nat} (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < T) (delay : Δ ≤ T) (pctOk : pct ≤ 100) (age : T ≤ d)
    (w : Randomness Id) (u v : Id) (bond : (env.run w).Bonded T d u v)
    (big : ¬ ∃ n < n₀, AtMost n ((env.run w).network T d u))
    (size : 200*(k+h) < pct*n₀)
    (ou : (env.run b).online (d+1) u) (ov : (env.run b).online (d+1) v)
    (last : ∀ i j : Id, gate q ((env.run b).bits (d-Δ) i) j = true)
    (fail : ¬ Path ((env.run b).linked (d+1)) u v) :
    ∃ i, (env.run w).network T d u i ∧ (env.run b).online (d+1) i ∧
      ¬ AtMost h (fun j => (env.run w).network T d u j ∧ i ≠ j ∧
        (∀ t, d-T ≤ t → t ≤ d → (env.run b).allowed t i j) ∧
        j ∉ (env.run b).memory (d-Δ+1) i ∧ i ∉ (env.run b).memory (d-Δ+1) j) := by
  obtain ⟨i,ni,oi,many⟩ := confinedObstruction env (b := b) adm pos delay pctOk age w u v bond big size ou ov last
    _ (fun _ _ _ _ l => l) fail
  refine ⟨i,ni,oi,fun few => many (few.mono ?_)⟩
  rintro j ⟨nj,ne,av,m,n,_⟩
  exact ⟨nj,ne,av,m,n⟩

/-- A temporal history can mix actual early links, forced training and
later relays. No common interval for all hops is required. -/
inductive History (b : Randomness Id) (x : Id) : Nat → Id → Prop
  | old : (env.run b).linked t u x → History b x t u
  | train : Training env w R t u x →
      (∀ i, i ≤ t → ∀ v y, R v y → gate q ((env.run b).bits i v) y = true) → History b x t u
  | hop : History b x t u → t ≤ p →
      (∀ i, p ≤ i → i ≤ p+Δ → (env.run b).linked i u v) → History b x (p+Δ) v

theorem historyStored {x u : Id} {t : Nat} (p : History env b x t u) :
    x ∈ (env.run b).memory (t+1) u := by
  induction p with
  | old l => exact (stored _ l).2
  | train cert gates => exact discover env cert gates
  | hop _ le links ih => exact relayID env (retainID env ih le) links

/-- Actual reset failure forces stable but distant peers, without a replay premise. -/
theorem remoteReset {h s : Nat} {u v : Id} (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < T) (delay : Δ ≤ T) (pctOk : pct ≤ 100) (size : 200*(k+h) < pct*n₀)
    (bond : (env.run b).Bonded T (s+1+T) u v)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (ou : (env.run b).online (s+1+T+1) u) (ov : (env.run b).online (s+1+T+1) v)
    (fail : ¬ Path ((env.run b).linked (s+1+T+1)) u v) :
    ∃ i, (env.run b).network T (s+1+T) u i ∧ (env.run b).online (s+1+T+1) i ∧
      ¬ AtMost h (fun j => (env.run b).network T (s+1+T) u j ∧ i ≠ j ∧
        (∀ t, s+1 ≤ t → t ≤ s+1+T → (env.run b).allowed t i j) ∧
        (∀ t, History env b j t i ∨ History env b i t j → s+1+T < t+Δ) ∧
        ∀ n, Within (WakeEdge env b (s+1) T) n j i → T < n*Δ+Δ) := by
  obtain ⟨x,y,r,m,l,gap,sl,out,av,_,_,_,big⟩ := wakeLoss env adm pos delay bond off bits fail
  have xy : (env.run b).Bonded T (s+1+T) x y := .back l gap sl out av
  have large : ¬ ∃ n < n₀, AtMost n ((env.run b).network T (s+1+T) u) := by
    rintro ⟨n,lt,small⟩
    exact big b xy ⟨n,lt,small.mono (fun _ hz => (m.trans xy).trans hz)⟩
  obtain ⟨i,ni,oi,many⟩ := remoteBranchObstruction env adm pos delay pctOk (by omega) b u v bond large size ou ov last fail
  refine ⟨i,ni,oi,fun few => many (few.mono ?_)⟩
  rintro j ⟨nj,ne,ok,unknown,rev⟩
  refine ⟨nj,ne,fun t a c => ok t (by omega) c,?_,?_⟩
  · intro t hist
    by_contra! fast
    rcases hist with p | p
    · exact unknown (retainID env (historyStored env p) (by omega))
    exact rev (retainID env (historyStored env p) (by omega))
  intro n route
  by_contra! fast
  rcases wakeChain env route bits (by omega) with eq | mem
  · exact ne eq.symm
  exact unknown (retainID env mem (by omega))
end Mesh.Replay
