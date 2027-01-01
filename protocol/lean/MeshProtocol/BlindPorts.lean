import MeshProtocol.BlindReserve

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct h d s r : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}

/-- Parent: reservePort. Without a contributor anywhere in the prefix,
find a full contraction slot in which the anchor class is unchanged. -/
theorem reserveSlot (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ s)
    (size : 400*(h+k) < n₀) (rd : r ≤ d) (lt : d < H) (win : d ≤ s+T)
    (cap : ∀ t, s ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {i z : Id} (onI : (env.run b).online d i)
    (settled : (env.run b).Settled T s z) (last : (env.run b).Settled T r z)
    (p : Past (env.run b) T d i r z) {L : Nat} (fit : s+n₀*L ≤ r)
    (none : ∀ t, s ≤ t → t ≤ r → ∀ w, (env.run b).Bonded T t z w →
      ¬ (env.run b).Contributor T t d i w) :
    ∃ m, s ≤ m ∧ m+L ≤ r ∧ ∀ w, (env.run b).Bonded T (m+L) z w →
      (env.run b).Bonded T m z w := by
  classical
  let E := env.run b
  have live : Stays E s r z := fun j a c => last j c (by omega)
  have small (t) (l : s ≤ t) (g : t ≤ r) : AtMost (200*(k+h)) (E.network T t z) := by
    have st : E.Settled T t z := fun j a c => (Nat.le_total j s).elim
      (fun e => settled j e (by omega)) (fun e => live j e (by omega))
    rcases reserveOrigin ok adm pctOk positive delay (age.trans l) size g rd lt (by omega)
      (fun j a => cap j (by omega)) (.self onI) st last p with ⟨w,zw,cw⟩ | loss
    · exact (none t l g w zw cw).elim
    exact loss.1
  have carry {t u : Nat} (l : s ≤ t) (g : u ≤ r) (le : t ≤ u) {w : Id}
      (edge : E.Bonded T t z w) : E.Bonded T u z w := by
    induction u, le using Nat.le_induction with
    | base => exact edge
    | succ j a ih =>
      have prev := ih (by omega)
      have on := live (j+1) (by omega) g
      refine prev.keep on ?_
      by_cases eq : w = z
      · exact eq.symm ▸ on
      exact (E.allowed_online ((adm b).2.2.2.2.1 j w z prev.symm eq
        ⟨200*(k+h),by omega,small j (by omega) (by omega)⟩)).1
  by_contra! grow
  have many (j : Nat) (bound : j ≤ n₀) : ∃ A : List Id, A.Nodup ∧ A.length = j ∧
      ∀ w ∈ A, E.Bonded T (s+j*L) z w := by
    induction j with
    | zero => exact ⟨[],by simp⟩
    | succ j ih =>
      obtain ⟨A,nd,len,all⟩ := ih (by omega)
      have mul := Nat.mul_le_mul_right L bound
      rw [Nat.succ_mul] at mul ⊢
      rw [← Nat.add_assoc]
      obtain ⟨w,edge,new⟩ := grow (s+j*L) (by omega) (by omega)
      refine ⟨w::A,List.nodup_cons.mpr ⟨fun m => new (all w m),nd⟩,by simp [len],?_⟩
      intro v m
      rcases List.mem_cons.mp m with rfl | m
      · exact edge
      exact carry (by omega) (by omega) (by omega) (all v m)
  obtain ⟨A,nd,len,all⟩ := many n₀ le_rfl
  have := small _ (Nat.le_add_right _ _) fit A nd all
  omega

/-- Parent: reservePort. Splice a crossing's history into the final cone. -/
theorem Past.splice {E : Execution (proto Id q) Δ} {i z v : Id}
    (p : Past E T d i r z) (q' : Past E T r z s v) : Past E T d i s v := by
  induction q' with
  | root => exact p
  | peer _ e ih => exact ih.peer e
  | prev _ a c ih => exact ih.prev a c

/-- Parent: relay out of a departing anchor. Either a contributor can be
reached in the prefix or a real link leaves a contractible class. -/
theorem reservePort (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ s)
    (size : 400*(h+k) < n₀) (rd : r ≤ d) (lt : d < H) (early : d-T+Δ ≤ s)
    (cap : ∀ t, s ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    {i z : Id} (onI : (env.run b).online d i)
    (settled : (env.run b).Settled T s z) (last : (env.run b).Settled T r z)
    (p : Past (env.run b) T d i r z) {L : Nat} (fit : s+n₀*L ≤ r) :
    let E := env.run b
    (∃ t, s ≤ t ∧ t ≤ r ∧ ∃ w, E.Bonded T t z w ∧ E.Contributor T t d i w) ∨
    ∃ m u v, s ≤ m ∧ m+L ≤ r ∧ E.Bonded T m z u ∧ ¬ E.Bonded T (m+L) z v ∧
      Past E T d i (m+L) v ∧ Stays E s (m+L) u ∧
      (∀ j, s ≤ j → j ≤ m+L → E.linked j u v) ∧
      ∃ p, p+Δ ≤ s ∧ m+L < p+T ∧ p+T ≤ d ∧ E.JoinStart T p u v ∧
        (∀ j, p ≤ j → j ≤ p+T → E.allowed j u v) ∧
        (E.MixedEdge T (d-T) u v ∨ E.Settled T p u ∨ E.Settled T p v) := by
  classical
  let E := env.run b
  by_cases found : ∃ t, s ≤ t ∧ t ≤ r ∧ ∃ w, E.Bonded T t z w ∧ E.Contributor T t d i w
  · exact .inl found
  right
  push Not at found
  obtain ⟨m,lo,hi,flat⟩ := reserveSlot ok adm pctOk positive delay age size rd lt (by omega)
    cap onI settled last p fit found
  have st : E.Settled T (m+L) z := fun j a c => (Nat.le_total j s).elim
    (fun e => settled j e (by omega)) (fun e => last j (by omega) (by omega))
  rcases reserveOrigin ok adm pctOk positive delay (age.trans (show s ≤ m+L by omega)) size hi rd lt
      (by omega) (fun j a => cap j (by omega)) (.self onI) st last p with
      ⟨w,zw,cw⟩ | ⟨_,t,tr,td,_,_,w,zw,cw,_,new⟩
  · exact (found _ (by omega) hi w zw cw).elim
  obtain ⟨a,u,v,l,g,zu,nv,av,hit,_,pv⟩ := recentExit (E.Bonded T (m+L) z)
    (fun _ _ e => ⟨fun h => h.trans e,fun h => h.trans e.symm⟩) zw (by omega)
    (.self (st _ le_rfl (by omega))) new
  have tip : Past E T d i d i := .root
  have pt := ((tip.peer cw.2.2).rewind td.le cw.2.1).peer zw.symm
  have start : E.JoinStart T a u v := by
    rcases hit with c|⟨p,h,z,gap,off⟩|⟨p,h,z,gap,off⟩
    · exact .inl c
    · exact .inr (.inl ⟨⟨p,z,h,off,gap⟩,av⟩)
    exact .inr (.inr ⟨⟨p,z,h,off,gap⟩,fun j b c => E.allowed_symm (av j b c)⟩)
  refine ⟨m,u,v,lo,hi,flat u zu,nv,(pt.splice pv).rewind l.le ?_,?_,?_,a,by omega,l,
    by omega,start,av,?_⟩
  · exact fun j b' c => (E.allowed_online (E.allowed_symm (av j (by omega) c))).1
  · exact fun j b' c => (E.allowed_online (av j (by omega) (by omega))).1
  swap
  · by_cases left : E.Settled T a u
    · exact .inr (.inl left)
    by_cases right : E.Settled T a v
    · exact .inr (.inr right)
    exact .inl ⟨a,by omega,by omega,start,left,right⟩
  intro j b' c
  have hist : E.contact a u v ∨ (∃ p ≤ a, E.linked p u v) ∨ E.contact a v u := by
    rcases hit with (e|e)|⟨p,h,z,_⟩|⟨p,h,z,_⟩
    · exact .inl e
    · exact .inr (.inr e)
    · exact .inr (.inl ⟨p,h.le,z⟩)
    exact .inr (.inl ⟨p,h.le,reverseLink E z⟩)
  have eq : a+(j-a) = j := by omega
  rcases or_assoc.symm.mp hist with e|e
  · have link := ok.matures (T := j-a) (by omega) a (by omega) u v e
      (fun w l h => av w l (by omega))
    rwa [eq] at link
  have link := ok.matures (T := j-a) (by omega) a (by omega) v u (.inl e)
    (fun w l h => E.allowed_symm (av w l (by omega)))
  rw [eq] at link
  exact reverseLink E link

/-- Parent: blind pair exchange. Transfer in both directions on the same
port. Reverse transfer uses the link first, not the forward time order. -/
theorem reserveExchange (ok : Ready env H b) (adm : env.Admissible k T n₀ a f pct W)
    (pctOk : pct ≤ 100) (positive : 0 < pct) (delay : Δ+Δ ≤ T) (age : T ≤ s)
    (size : 400*(h+k) < n₀) (lt : d < H) (early : d-T+Δ ≤ s)
    (cap : ∀ t, s ≤ t → t < d → ∀ x, AtMost h (BlindRow (env.run b) T t x))
    (prior : ∀ t ≤ d, ∀ u v, (env.run b).Bonded T t u v → Path (Aged (env.run b) T t) u v)
    {i z : Id} (onI : (env.run b).online d i)
    {C : Nat} (cost : C = 400*(h+k)*Δ+400*Δ) (rd : r+C < d)
    (settled : (env.run b).Settled T s z) (last : (env.run b).Settled T (r+C) z)
    (p : Past (env.run b) T d i (r+C) z) (fit : s+n₀*(C+Δ) ≤ r) :
    let E := env.run b
    ∃ t v, s ≤ t ∧ t ≤ r+C ∧ Past E T d i t v ∧
      Stays E s t v ∧ (E.Contributor T t d i v ∨ ¬ E.Bonded T t z v) ∧
      (∀ j, Layer env b j s z → Layer env b j t v) ∧
      (∀ j, Layer env b j s v → Layer env b j t z) := by
  let E := env.run b
  have live : Stays E s (r+C) z := fun j _ g => last j g (by omega)
  have st : E.Settled T r z := fun j a c => (Nat.le_total j s).elim
    (fun e => settled j e (by omega)) (fun e => live j e (by omega))
  have move {t : Nat} {u v j : Id} (l : s ≤ t) (g : t+C ≤ r+C)
      (edge : E.Bonded T t u v) (su : Stays E t (t+C) u) (sv : Stays E t (t+C) v)
      (kn : Layer env b j s u) : Layer env b j (t+C) v := by
    exact oldPair ok adm pctOk positive delay (age.trans l) size (by omega) (by omega)
      (by omega) (fun w a c => cap w (by omega) (by omega)) (fun w a => prior w (by omega))
      edge su sv (kn.imp_right fun h => retainID env h (by omega))
  rcases reservePort ok adm pctOk positive delay age size (by omega : r ≤ d) lt early cap
      onI settled st (p.rewind (by omega) (fun j a c => live j (by omega) c)) fit with
      ⟨t,l,g,w,zw,cw⟩ | ⟨m,u,v,l,g,zu,nv,pv,su,link,_⟩
  · have tip : Past E T d i d i := .root
    have sw : Stays E t (t+C) w := fun j a c => cw.2.1 j a (by omega)
    have sz : Stays E t (t+C) z := fun j a c => live j (by omega) (by omega)
    refine ⟨t+C,w,by omega,by omega,(tip.peer cw.2.2).rewind (by omega)
      (fun j a => cw.2.1 j (by omega)),?_,.inl ⟨?_,fun j a => cw.2.1 j (by omega),cw.2.2⟩,
      fun _ => move l (by omega) zw sz sw,fun _ => move l (by omega) zw.symm sw sz⟩
    · intro j a c
      exact (Nat.le_total j t).elim (fun e => cw.1 j e (by omega)) (fun e => sw j e c)
    intro j a c
    exact (Nat.le_total j t).elim (fun e => cw.1 j e (by omega)) (fun e => sw j e a)
  refine ⟨m+(C+Δ),v,by omega,by omega,pv,?_,.inr nv,?_,?_⟩
  · intro j a c
    cases j with
    | zero => exact (E.no_links _ _ (link 0 a c)).elim
    | succ j => exact (E.allowed_online (E.allowed_symm ((E.link_next j _ _).mp (link _ a c)).1)).1
  · intro j kn
    rw [← Nat.add_assoc]
    rcases move l (by omega) zu (fun w a c => live w (by omega) (by omega))
      (fun w a c => su w (by omega) (by omega)) kn with eq|mem
    · rw [eq]; exact .inr (stored E (reverseLink E (link _ (by omega) (by omega)))).2
    exact .inr (relayID env mem (fun w a c => link w (by omega) (by omega)))
  intro j kn
  have got : Layer env b j (m+Δ) u := by
    rcases kn with eq|mem
    · rw [eq]; exact .inr (stored E (link _ (by omega) (by omega))).2
    exact .inr (retainID env (relayID env mem (fun w a c => reverseLink E
      (link w (by omega) (by omega)))) (by omega))
  have carry (t) (a : m ≤ t) (c : t ≤ m+Δ) : E.Bonded T t z u := by
    induction t, a using Nat.le_induction with
    | base => exact zu
    | succ t a ih =>
      exact (ih (by omega)).keep (live _ (by omega) (by omega))
        (su _ (by omega) (by omega))
  exact oldPair ok adm pctOk positive delay (r := m+Δ) (by omega) size (by omega)
    (by omega) (by omega) (fun w a c => cap w (by omega) (by omega))
    (fun w a => prior w (by omega)) (carry _ (by omega) le_rfl).symm
    (fun w a c => su w (by omega) c) (fun w a c => live w (by omega) (by omega)) got

end Mesh.Replay
