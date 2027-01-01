import MeshProtocol.LargeRepair

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)
  {k T n₀ a f pct s : Nat} {W : Nat → Nat} {b : Randomness Id} {u v : Id}

/-- Parent localResetRepair. Join two outward routes at a common centre. -/
private theorem across {R : Id → Id → Prop} (rev : ∀ i j, R i j → R j i)
    {x y z : Id} {m n : Nat} (p : Within R m z x) (h : Within R n z y) :
    Within R (m+n) x y := by
  induction h with
  | here n z =>
    rw [Nat.add_comm]
    suffices ∀ {i j l}, Within R l i j → ∀ {w d}, Within R d w j → Within R (d+l) w i from
      this p (.here n _)
    intro i j l a
    induction a with
    | here l i =>
      intro w d r
      induction r with
      | here => exact .here ..
      | next _ e ih => rw [Nat.succ_add]; exact ih.next e
    | next _ e ih =>
      intro w d r
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact ih (r.next (rev _ _ e))
  | next _ e ih => exact (ih p).next e

/-- Every ball grows by one until it covers the class, even if its centre departs. -/
private theorem growBall (N : Id → Prop) (R : Id → Id → Prop)
    (connected : ∀ i j, N i → N j → ∀ C : Id → Prop,
      (∀ x y, N x → N y → R x y → (C x ↔ C y)) → (C i ↔ C j))
    (rev : ∀ i j, R i j → R j i) (z : Id) (nz : N z) (r : Nat)
    (large : ¬ AtMost r N) : ∃ L : List Id, L.Nodup ∧ L.length = r+1 ∧
      ∀ i ∈ L, N i ∧ ∃ n ≤ r, Within R n z i := by
  suffices ∃ L : List Id, L.Nodup ∧ L.length = r+1 ∧ z ∈ L ∧
      ∀ i ∈ L, N i ∧ ∃ n ≤ r, Within R n z i by
    obtain ⟨L,h,e,_,a⟩ := this; exact ⟨L,h,e,a⟩
  induction r with
  | zero => exact ⟨[z],by simp,rfl,by simp,by simp; exact ⟨nz,.here ..⟩⟩
  | succ r ih =>
    obtain ⟨L,h,e,m,a⟩ := ih (fun sm => large (sm.weaken (by omega)))
    have ex : ∃ i ∈ L, ∃ j, N j ∧ j ∉ L ∧ R i j := by
      apply Classical.byContradiction
      intro no
      apply large
      rw [← e]
      apply (AtMost.of_list L).mono
      intro i ni
      apply (connected z i nz ni (· ∈ L) ?_).mp m
      exact fun x y nx ny edge => ⟨fun hx => Classical.byContradiction fun hy => no ⟨x,hx,y,ny,hy,edge⟩,
        fun hy => Classical.byContradiction fun hx => no ⟨y,hy,x,nx,hx,rev _ _ edge⟩⟩
    obtain ⟨i,hi,j,nj,fresh,edge⟩ := ex
    refine ⟨j::L,List.nodup_cons.mpr ⟨fresh,h⟩,by simp [e],List.mem_cons_of_mem _ m,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | g
    · obtain ⟨_,n,le,p⟩ := a i hi
      exact ⟨nj,n+1,by omega,p.next edge⟩
    obtain ⟨nx,n,le,p⟩ := a x g
    exact ⟨nx,n,by omega,p⟩

/-- Parent localResetRepair. Pass a reachable survivor along the centres,
not along the (possibly departed) vertices of the route. -/
private theorem passBall (N O C : Id → Prop) (R : Id → Id → Prop)
    (connected : ∀ i j, N i → N j → ∀ D : Id → Prop,
      (∀ x y, N x → N y → R x y → (D x ↔ D y)) → (D i ↔ D j))
    (rev : ∀ i j, R i j → R j i) (r : Nat) (large : ¬ AtMost (r+r) N)
    (few : ∀ i, N i → O i → AtMost r (fun j => N j ∧
      (∃ n ≤ (r+r)+(r+r)+1, Within R n i j) ∧ ¬ (O j ∧ (C i ↔ C j))))
    (nu : N u) (nv : N v) (ou : O u) (ov : O v) (cu : C u) : C v := by
  let D := fun z => ∃ i, N i ∧ O i ∧ C i ∧ ∃ n ≤ r+r, Within R n z i
  have step (x y : Id) (ny : N y) (e : R x y) (dx : D x) : D y := by
    obtain ⟨i,ni,oi,ci,n,le,p⟩ := dx
    obtain ⟨L,nd,len,a⟩ := growBall N R connected rev y ny _ large
    obtain ⟨j,hj,g⟩ := (few i ni oi).exists_not nd (by omega)
    obtain ⟨nj,m,lt,t⟩ := a j hj
    have ok : O j ∧ (C i ↔ C j) := by
      apply Classical.byContradiction
      exact fun no => g ⟨nj,⟨_,by omega,across rev p (across rev (Within.next (.here 0 y) (rev x y e)) t)⟩,no⟩
    exact ⟨j,nj,ok.1,ok.2.mp ci,m,lt,t⟩
  have du : D u := ⟨u,nu,ou,cu,0,Nat.zero_le _,.here ..⟩
  obtain ⟨i,ni,oi,ci,n,le,p⟩ := (connected u v nu nv D (fun x y nx ny e =>
    ⟨step x y ny e,step y x nx (rev x y e)⟩)).mp du
  obtain ⟨L,nd,len,a⟩ := growBall N R connected rev v nv _ large
  obtain ⟨j,hj,g,h⟩ := (few i ni oi).exists_neither (few v nv ov) nd (by omega)
  obtain ⟨nj,m,lt,t⟩ := a j hj
  have left : O j ∧ (C i ↔ C j) := Classical.byContradiction fun no =>
    g ⟨nj,⟨n+m,by omega,across rev p t⟩,no⟩
  have right : O j ∧ (C v ↔ C j) := Classical.byContradiction fun no =>
    h ⟨nj,⟨m,by omega,t⟩,no⟩
  exact right.2.mpr (left.2.mp ci)

/-- Failure forces many missing temporal shortcuts near a surviving vertex. -/
theorem localResetRepair {h : Nat} (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < T) (delay : Δ ≤ T) (size : 2*(k+h) < n₀)
    (time : (4*(k+h)+1)*Δ+Δ ≤ T)
    (bond : (env.run b).Bonded T (s+1+T) u v)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (ou : (env.run b).online (s+1+T+1) u) (ov : (env.run b).online (s+1+T+1) v)
    (missing : ∀ i, (env.run b).Bonded T (s+1+T) u i → (env.run b).online (s+1+T+1) i →
      AtMost h (fun j => (env.run b).Bonded T (s+1+T) u j ∧ i ≠ j ∧
        (∃ n ≤ 4*(k+h)+1, Within (WakeEdge env b (s+1) T) n i j) ∧
        ¬ ∀ t, s+1 ≤ t → t ≤ s+1+T → (env.run b).allowed t i j)) :
    Path ((env.run b).linked (s+1+T+1)) u v := by
  let E := env.run b
  let N := E.Bonded T (s+1+T) u
  let R := WakeEdge env b (s+1) T
  let C := Path (E.linked (s+1+T+1)) u
  have rev : ∀ i j, R i j → R j i := by
    rintro i j ⟨c,av⟩
    refine ⟨?_,fun t l r => E.allowed_symm (av t l r)⟩
    rcases c with c | c | ⟨r,l,p⟩
    · exact .inr (.inl c)
    · exact .inl c
    exact .inr (.inr ⟨r,l,reverseLink E p⟩)
  by_contra fail
  obtain ⟨x,y,r,m,l,gap,sl,out,av,_,_,_,big⟩ := wakeLoss env adm pos delay bond off bits fail
  have xy : E.Bonded T (s+1+T) x y := .back l gap sl out av
  apply fail
  refine passBall N (E.online (s+1+T+1)) C R ?_ rev (k+h) ?_ ?_ (.self bond.onlineLeft) bond ou ov (.here _)
  · intro i j ni nj D step
    apply wakeFold ((Bonded.symm ni).trans nj) (fun z hz => off z (Bonded.trans ni hz)) D
    · intro a' b' ma c
      have ab := StableContacts.bond E (adm b).2.2.2.2.2.2.1 c
      exact step _ _ (Bonded.trans ni ma) (Bonded.trans ni (ma.trans ab))
        ⟨.inl c,(adm b).2.2.2.2.2.2.1 _ _ _ c⟩
    intro a' b' t ma p lt sleep gone ok
    exact step _ _ (Bonded.trans ni ma) (Bonded.trans ni (ma.trans (.back p lt sleep gone ok)))
      ⟨.inr (.inr ⟨t,lt,p⟩),ok⟩
  · intro small
    exact big b xy ⟨_,by omega,small.mono (fun _ hz => (m.trans xy).trans hz)⟩
  intro i ni oi L nd all
  by_contra! long
  obtain ⟨j,hj,safe,ok⟩ := (losses env (adm b).1 pos oi).exists_neither (missing i ni oi) nd long
  obtain ⟨nj,⟨n,le,p⟩,bad⟩ := all j hj
  have ne : i ≠ j := by rintro rfl; exact bad ⟨oi,Iff.rfl⟩
  have allowed : ∀ t, s+1 ≤ t → t ≤ s+1+T → E.allowed t i j :=
    Classical.byContradiction fun no => ok ⟨nj,ne,⟨n,by omega,p⟩,no⟩
  have bound := Nat.mul_le_mul_right Δ (show n ≤ 4*(k+h)+1 by omega)
  have know := (wakeChain env p bits (by omega)).resolve_left ne
  have link := reverseLink E (enabled env (retainID env know (show s+1+n*Δ ≤ s+1+T-Δ by omega))
    (last j i) (by omega) (fun t lo hi => E.allowed_symm (allowed t (by omega) hi)))
  have live : E.linked (s+1+T+1) i j := Classical.byContradiction fun no => safe ⟨link,no⟩
  exact bad ⟨(E.allowed_online (E.allowed_symm ((E.link_next _ _ _).mp live).1)).1,
    fun p => p.next live,fun p => p.next (reverseLink E live)⟩

/-- The class size enters only through the singleton cut's missing budget.
At pct=100 this applies at every size with h=0. -/
theorem denseResetRepair {h : Nat} (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < T) (delay : Δ ≤ T) (size : 2*(k+h) < n₀)
    (time : (4*(k+h)+1)*Δ+Δ ≤ T)
    (bond : (env.run b).Bonded T (s+1+T) u v)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (ou : (env.run b).online (s+1+T+1) u) (ov : (env.run b).online (s+1+T+1) v)
    (budget : ∀ L : List Id, L.Nodup → (∀ j ∈ L, (env.run b).Bonded T (s+1+T) u j) →
      (100-pct)*(L.length-1)/100 ≤ h) : Path ((env.run b).linked (s+1+T+1)) u v := by
  classical
  apply localResetRepair env adm pos delay size time bond off bits last ou ov
  intro i ni _
  let N := (env.run b).Bonded T (s+1+T) u
  let B := (Finset.univ : Finset Id).toList.filter fun j => decide (N j ∧ i ≠ j)
  have mem (j) : j ∈ B ↔ N j ∧ i ≠ j := by simp [B]
  have nd : B.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
  have dis : i ∉ B := fun hi => ((mem i).mp hi).2 rfl
  have lim := budget (i::B) (List.nodup_cons.mpr ⟨dis,nd⟩) (by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | m
    · exact ni
    exact ((mem j).mp m).1)
  simp only [List.length_cons,Nat.add_sub_cancel] at lim
  have cut := (adm b).2.2.2.1 (s+1+T) u [i] B (by simp) nd (by simpa using dis) (by
    intro j
    rw [List.mem_singleton,mem]
    change N j ↔ _
    by_cases eq : j = i
    · subst j; exact iff_of_true ni (.inl rfl)
    exact ⟨fun n => .inr ⟨n,Ne.symm eq⟩,fun p => (p.resolve_left eq).1⟩)
  simp only [List.length_singleton,one_mul,Nat.add_sub_cancel] at cut
  refine (cut.weaken lim).of_injective (Prod.mk i) (fun _ _ e => congrArg Prod.snd e) ?_
  exact fun j p => ⟨by simp,(mem j).mpr ⟨p.1,p.2.1⟩,p.2.2.2⟩

/-- A single survivor witnesses the obstruction simultaneously on every tape.
Only the missing peers actually included on that tape count against its budget. -/
theorem replayStarObstruction {h : Nat} (adm : env.Admissible k T n₀ a f pct W)
    (pos : 0 < T) (delay : Δ ≤ T) (size : 2*(k+h) < n₀)
    (time : (4*(k+h)+1)*Δ+Δ ≤ T)
    (bond : (env.run b).Bonded T (s+1+T) u v)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (ou : (env.run b).online (s+1+T+1) u) (ov : (env.run b).online (s+1+T+1) v)
    (fail : ¬ Path ((env.run b).linked (s+1+T+1)) u v) :
    ∃ i, (env.run b).Bonded T (s+1+T) u i ∧ (env.run b).online (s+1+T+1) i ∧
      ∃ L : List Id, L.Nodup ∧ h < L.length ∧
      (∀ j ∈ L, (env.run b).Bonded T (s+1+T) u j ∧ i ≠ j ∧
        (∃ n ≤ 4*(k+h)+1, Within (WakeEdge env b (s+1) T) n i j) ∧
        ¬ ∀ t, s+1 ≤ t → t ≤ s+1+T → (env.run b).allowed t i j) ∧
      ∀ w : Randomness Id, ∀ A : List Id, A.Nodup → A ⊆ L →
        (∀ j ∈ A, (env.run w).Bonded T (s+1+T) i j) →
        ∃ B : List Id, B.Nodup ∧ (∀ j ∈ B, (env.run w).Bonded T (s+1+T) i j ∧ i ≠ j ∧ j ∉ A) ∧
          A.length ≤ (100-pct)*(A.length+B.length)/100 := by
  classical
  by_contra no
  apply fail
  apply localResetRepair env adm pos delay size time bond off bits last ou ov
  intro i ni oi L nd all
  by_contra! long
  apply no
  refine ⟨i,ni,oi,L,nd,long,all,?_⟩
  intro w A na sub incl
  let N := (env.run w).Bonded T (s+1+T) i
  let B := (Finset.univ : Finset Id).toList.filter fun j => decide (N j ∧ i ≠ j ∧ j ∉ A)
  have mb (j) : j ∈ B ↔ N j ∧ i ≠ j ∧ j ∉ A := by simp [B]
  have nb : B.Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
  refine ⟨B,nb,fun j m => (mb j).mp m,?_⟩
  have ia : i ∉ A := fun m => (all i (sub m)).2.1 rfl
  have ib : i ∉ B := fun m => ((mb i).mp m).2.1 rfl
  have uniq : (A ++ B).Nodup := List.nodup_append.mpr ⟨na,nb,by
    rintro x ha y hb rfl
    exact ((mb _).mp hb).2.2 ha⟩
  have cut := (adm w).2.2.2.1 (s+1+T) i [i] (A ++ B) (by simp) uniq
    (by simp [ia,ib]) (by
      intro j
      rw [List.mem_singleton,List.mem_append,mb]
      change N j ↔ _
      constructor
      · intro m
        by_cases e : j = i
        · exact .inl e
        by_cases a' : j ∈ A
        · exact .inr (.inl a')
        exact .inr (.inr ⟨m,Ne.symm e,a'⟩)
      rintro (rfl | m | m)
      · exact .self ((env.online_is_fixed b w _ _).mp ni.symm.onlineLeft)
      · exact incl _ m
      exact m.1)
  simp only [List.length_singleton,one_mul,List.length_append,Nat.add_sub_cancel] at cut
  refine cut.of_injective (P := fun j => j ∈ A) (Prod.mk i) (fun _ _ e => congrArg Prod.snd e) ?_ A na (fun _ m => m)
  intro j hj
  exact ⟨by simp,List.mem_append.mpr (.inl hj),fun av => (all j (sub hj)).2.2.2
    (fun t l r => (env.allowed_is_fixed b w _ _ _).mpr (av t l r))⟩
end Mesh.Replay
