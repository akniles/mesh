import MeshProtocol.LateBlind
import MeshProtocol.Merge
import MeshProtocol.JoinWindow

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T k n₀ a f pct d r : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {W : Nat → Nat}
  {E : Execution (proto Id q) Δ}

/-- Parent: recentExit. An unsettled device cannot carry a nontrivial old bond. -/
theorem bondSettled {x y : Id} (p : E.Bonded T r x y) :
    x = y ∨ E.Settled T r x ∧ E.Settled T r y := by
  induction p with
  | self => exact .inl rfl
  | contact _ av | back _ _ _ _ av =>
    exact .inr ⟨fun t l g => (E.allowed_online (av t (by omega) l)).1,
      fun t l g => (E.allowed_online (E.allowed_symm (av t (by omega) l))).1⟩
  | @keep t u v _ a b ih =>
    rcases ih with eq | ⟨i,j⟩
    · exact .inl eq
    right; constructor
    · intro s l g; by_cases h : s = t+1
      · exact h.symm ▸ a
      exact i s (by omega) (by omega)
    · intro s l g; by_cases h : s = t+1
      · exact h.symm ▸ b
      exact j s (by omega) (by omega)
  | symm _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ i j =>
    rcases i with rfl | i
    · exact j
    rcases j with rfl | j
    · exact .inr i
    exact .inr ⟨i.1,j.2⟩

def ExitTraining (E : Execution (proto Id q) Δ) (s : Nat) (u v : Id) :=
  ∃ p < s, E.linked p u v ∧ (∀ t, p < t → t < s → ¬ E.online t v) ∧ ¬ E.online (p+1) v

/-- Parent: blindAnchor. Orient the first crossing out of an unsettled set,
retaining the training direction even if it is opposite to the crossing. -/
theorem recentExit (P : Id → Prop)
    (closed : ∀ u v, E.Bonded T r u v → (P u ↔ P v))
    {x y : Id} (pair : E.Bonded T d x y) (le : r ≤ d) (px : P x) (ny : ¬ P y) :
    ∃ s u v, r < s+T ∧ s+T ≤ d ∧ P u ∧ ¬ P v ∧
      (∀ t, s ≤ t → t ≤ s+T → E.allowed t u v) ∧
      ((E.contact s u v ∨ E.contact s v u) ∨ ExitTraining E s u v ∨ ExitTraining E s v u) ∧
      Past E T d x (s+T) u ∧ Past E T d x (s+T) v := by
  by_contra no
  have step {s u v} (lo : r < s+T) (hi : s+T ≤ d)
      (av : ∀ t, s ≤ t → t ≤ s+T → E.allowed t u v)
      (hit : E.contact s u v ∨ ExitTraining E s u v)
      (pu' : Past E T d x (s+T) u) (pv' : Past E T d x (s+T) v) : P u ↔ P v := by
    constructor
    · intro pu; by_contra nv
      exact no ⟨s,u,v,lo,hi,pu,nv,av,hit.imp Or.inl Or.inl,pu',pv'⟩
    · intro pv; by_contra nu
      exact no ⟨s,v,u,lo,hi,pv,nu,fun t a b => E.allowed_symm (av t a b),hit.imp Or.inr Or.inr,pv',pu'⟩
  suffices ∀ t, r ≤ t → t ≤ d → ∀ u v, E.Bonded T t u v → Past E T d x t u → (P u ↔ P v) from
    ny ((this d le le_rfl _ _ pair .root).mp px)
  intro t l g u v p cone
  induction p with
  | self => rfl
  | @contact s u v c av =>
    by_cases h : r = s+T
    · exact closed u v (h.symm ▸ Bonded.contact c av)
    exact step (by omega) g av (.inl c) cone (cone.peer (.contact c av))
  | @back p u v s old lt gap off av =>
    by_cases h : r = s+T
    · exact closed u v (h.symm ▸ Bonded.back old lt gap off av)
    exact step (by omega) g av (.inr ⟨p,lt,old,gap,off⟩) cone (cone.peer (.back old lt gap off av))
  | @keep t u v h a b ih =>
    by_cases z : r ≤ t
    · exact ih z (by omega) (cone.prev a h.onlineLeft)
    have eq : r = t+1 := by omega
    exact closed u v (eq.symm ▸ h.keep a b)
  | symm h ih => exact (ih l g (cone.peer h.symm)).symm
  | trans h _ i j => exact (i l g cone).trans (j l g (cone.peer h))

theorem Past.rewind {i v : Id} {t : Nat} (p : Past E T d i t v) (le : r ≤ t)
    (on : ∀ j, r ≤ j → j ≤ t → E.online j v) : Past E T d i r v := by
  induction t, le using Nat.le_induction with
  | base => exact p
  | succ t l ih =>
    exact ih (p.prev (on _ (by omega) le_rfl) (on _ l (by omega)))
      (fun j a b => on j a (by omega))

/-- Parent: mixed merger repair. Return chains also reach an old holder. -/
theorem blindRoundTripGap (ok : Ready env H b) (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (lt : d < H) (le : r ≤ d) {e : Nat} (time : d-T+Δ+n₀*Δ ≤ e) (er : e ≤ r)
    {x y : Id} (pair : (env.run b).Bonded T d x y) (stay : Stays (env.run b) r d x)
    (miss : ¬ Layer env b x r y) :
    let F := env.run b
    ∃ u, F.Settled T r u ∧ (F.Settled T e u ∨ Path (F.MixedEdge T (d-T)) x u) ∧
      Layer env b x e u ∧ Past F T d x r u ∧
      ∀ j, Layer env b j (r-n₀*Δ) u → Layer env b j r x := by
  let F := env.run b
  let t := fun i : Nat => d-T+Δ+i*Δ
  have bound (i) (l : i ≤ n₀) : t i ≤ e := by
    have := Nat.mul_le_mul_right Δ l
    unfold t; omega
  have later {i u} (l : i ≤ n₀) (m : Layer env b x (t i) u) : Layer env b x e u :=
    m.imp_right fun h => retainID env h (bound i l)
  by_contra no
  let back := fun (i : Nat) (u : Id) => ∀ j, Layer env b j (r-i*Δ) u → Layer env b j r x
  have young {u i} (l : i ≤ n₀) (rev : back i u) (m : Layer env b x e u)
      (p : Past F T d x r u) (cert : F.Settled T e u ∨ Path (F.MixedEdge T (d-T)) x u) : ¬ F.Settled T r u := by
    have := Nat.mul_le_mul_right Δ l
    exact fun h => no ⟨u,h,cert,m,p,fun j z => rev j (z.imp_right fun w => retainID env w (by omega))⟩
  have grow (i) (l : i ≤ n₀) : ∃ L : List Id, L.Nodup ∧ i < L.length ∧ x ∈ L ∧
      ∀ u ∈ L, (Path (F.MixedEdge T (d-T)) x u ∧ back i u) ∧ Layer env b x (t i) u ∧ Past F T d x r u := by
    induction i with
    | zero =>
      refine ⟨[x],by simp,by simp,by simp,?_⟩
      simp only [List.mem_singleton]; rintro u rfl
      exact ⟨⟨.here _,by simp [back]⟩,.inl rfl,Past.root.rewind le (stay · · ·)⟩
    | succ i ih =>
      obtain ⟨L,nd,len,src,all⟩ := ih (by omega)
      clear ih
      have held (u) (m : u ∈ L) := later (i := i) (by omega) (all u m).2.1
      have closed (u v) (e : F.Bonded T r u v) : u ∈ L ↔ v ∈ L := by
        rcases bondSettled e with eq|⟨a,b⟩
        · rw [eq]
        exact iff_of_false (fun m => young (by omega : i ≤ n₀) (all u m).1.2 (held u m) (all u m).2.2 (.inr (all u m).1.1) a)
          (fun m => young (by omega : i ≤ n₀) (all v m).1.2 (held v m) (all v m).2.2 (.inr (all v m).1.1) b)
      obtain ⟨s,u,v,lo,hi,hu,hv,av,hit,_,pv⟩ := recentExit (fun u => u ∈ L)
        closed pair le src (fun m => miss ((held y m).imp_right fun z => retainID env z er))
      have eq : t (i+1) = t i + Δ := by simp [t,Nat.succ_mul,Nat.add_assoc]
      have top := bound (i+1) l
      have bot : d-T+Δ ≤ t i := Nat.le_add_right _ _
      have hist : F.contact s u v ∨ (∃ p ≤ s, F.linked p u v) ∨ F.contact s v u := by
        rcases hit with (c|c)|⟨p,h,z,_⟩|⟨p,h,z,_⟩
        · exact .inl c
        · exact .inr (.inr c)
        · exact .inr (.inl ⟨p,h.le,z⟩)
        exact .inr (.inl ⟨p,h.le,reverseLink F z⟩)
      have live (j) (a : d-T+Δ ≤ j) (g : j ≤ r) : F.linked j u v := by
        have e : s+(j-s) = j := by omega
        rcases or_assoc.symm.mp hist with c|c
        · have z := ok.matures (T := j-s) (by omega) s (by omega) u v c
            (fun w l h => av w l (by omega))
          rwa [e] at z
        have z := ok.matures (T := j-s) (by omega) s (by omega) v u (.inl c)
          (fun w l h => F.allowed_symm (av w l (by omega)))
        rw [e] at z; exact reverseLink F z
      have edge (j) (a : t i ≤ j) (g : j ≤ t (i+1)) := live j (by omega) (by omega)
      have rev : back (i+1) v := by
        intro j z
        apply (all u hu).1.2 j
        have mul := Nat.mul_le_mul_right Δ l
        rw [Nat.succ_mul] at mul
        have sub : r-(i+1)*Δ+Δ = r-i*Δ := by rw [Nat.succ_mul]; omega
        right
        rcases z with z|mem
        · subst j; exact (stored F (live (r-i*Δ) (by omega) (by omega))).2
        rw [← sub]
        exact relayID env mem (fun w a b => reverseLink F (live w (by omega) (by omega)))
      have mv : Layer env b x (t (i+1)) v := by
        right
        rcases (all u hu).2.1 with z|mem
        · subst u; exact (stored F (reverseLink F (edge _ (by omega) le_rfl))).2
        rw [eq]; exact relayID env mem (fun j a b => edge j a (by omega))
      have mu := held u hu
      have mv' := later l mv
      have past := pv.rewind lo.le (fun j a b => (F.allowed_online (F.allowed_symm (av j (by omega) b))).1)
      have c : F.JoinStart T s u v := by
        rcases hit with c|⟨p,h,z,g,o⟩|⟨p,h,z,g,o⟩
        · exact .inl c
        · exact .inr (.inl ⟨⟨p,z,h,o,g⟩,av⟩)
        exact .inr (.inr ⟨⟨p,z,h,o,g⟩,fun j a b => F.allowed_symm (av j a b)⟩)
      have fresh {w z} (lz : z ≤ n₀) (route : back z w) (m : Layer env b x e w) (p : Past F T d x r w) (on : ∀ j, s ≤ j → j ≤ r → F.online j w) :
          ¬ F.Settled T s w := by
        intro st
        have settled (t) (lo' : s ≤ t) (hi' : t ≤ r) : F.Settled T t w := by
          intro j a b
          by_cases z : j ≤ s
          · exact st j z (by omega)
          exact on j (by omega) (by omega)
        exact young lz route m p (.inl (settled e (by omega) er)) (settled r (by omega) le_rfl)
      refine ⟨v::L,List.nodup_cons.mpr ⟨hv,nd⟩,by simp; omega,List.mem_cons_of_mem _ src,?_⟩
      intro w m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨⟨.next (all u hu).1.1 ⟨s,by omega,by omega,c,
          fresh (by omega : i ≤ n₀) (all u hu).1.2 mu (all u hu).2.2 (fun j a b => (F.allowed_online (av j a (by omega))).1),
          fresh l rev mv' past (fun j a b => (F.allowed_online (F.allowed_symm (av j a (by omega)))).1)⟩,rev⟩,mv,past⟩
      exact ⟨⟨(all w m).1.1,fun j z => (all w m).1.2 j (z.imp_right fun h => retainID env h
        (by rw [Nat.succ_mul]; omega))⟩,(all w m).2.1.imp_right (fun h => retainID env h (by omega)),(all w m).2.2⟩
  obtain ⟨L,nd,len,_,all⟩ := grow n₀ le_rfl
  obtain ⟨n,l,cap⟩ := (join b).1 (d-T) x
  have := cap L nd (fun u m => (all u m).1.1)
  omega

theorem blindRoundTrip (ok : Ready env H b) (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (lt : d < H) (le : r ≤ d) {e : Nat} (time : d-T+Δ+n₀*Δ ≤ e) (er : e ≤ r)
    {x y : Id} (pair : (env.run b).Bonded T d x y) (stay : Stays (env.run b) r d x)
    (miss : ¬ Layer env b x r y) :
    let F := env.run b
    ∃ u, F.Settled T r u ∧ Layer env b x e u ∧ Past F T d x r u ∧
      ∀ j, Layer env b j (r-n₀*Δ) u → Layer env b j r x := by
  obtain ⟨u,s,_,rest⟩ := blindRoundTripGap ok join lt le time er pair stay miss
  exact ⟨u,s,rest⟩

theorem blindAnchor (ok : Ready env H b) (join : ∀ ω, (env.run ω).JoinWindow T n₀)
    (lt : d < H) (le : r ≤ d) {e : Nat} (time : d-T+Δ+n₀*Δ ≤ e) (er : e ≤ r)
    {x y : Id} (pair : (env.run b).Bonded T d x y) (stay : Stays (env.run b) r d x)
    (miss : ¬ Layer env b x r y) :
    let F := env.run b
    ∃ u, F.Settled T r u ∧ Layer env b x e u ∧ Past F T d x r u := by
  obtain ⟨u,a,c,p,_⟩ := blindRoundTrip ok join lt le time er pair stay miss
  exact ⟨u,a,c,p⟩

end Mesh.Replay
