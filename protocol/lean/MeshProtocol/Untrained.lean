import MeshProtocol.Bypass

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)
  {k T n₀ a f pct s : Nat} {W : Nat → Nat} {b : Randomness Id} {u v : Id}

/-- Parent: untrainedLoss. Adjacent losses cannot both be departures on a spoke. -/
theorem isolatedDeparture (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (start : 2 < n₀)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (h : Spoke env b (s+1) T u v) (gone : ¬ (env.run b).online (s+1+T+1) u) :
    (env.run b).online (s+1+T+1) v := by
  let E := env.run b
  let C := fun z => z = u ∨ z = v
  let R := fun i j => C i ∧ C j
  have cu : C u := .inl rfl
  have cv : C v := .inr rfl
  have mem : ∀ i, C i → E.Bonded T (s+1+T) u i := by
    rintro i (rfl|rfl)
    · exact .self h.1.onlineLeft
    exact h.1
  by_contra out
  have absent : ∀ i, C i → ¬ E.online (s+1+T+1) i := by
    rintro i (rfl|rfl)
    · exact gone
    exact out
  have cl : ∀ i j, E.contact (s+1) i j → (C i ↔ C j) := by
    intro i j c
    have ij := StableContacts.bond E (adm b).2.2.2.2.2.2.1 c
    have av (m : E.Bonded T (s+1+T) u i) :=
      ((E.link_next _ _ _).mp (wakeContact env adm pos off m c (bits i j) delay)).1
    exact ⟨fun p => (absent i p (E.allowed_online (av (mem i p))).1).elim,
      fun p => (absent j p (E.allowed_online (E.allowed_symm (av ((mem j p).trans ij.symm)))).1).elim⟩
  have replay := h.2.2 R ⟨cu,cv⟩ ⟨cv,cu⟩
  have ne := (E.allowed_online (h.2.1.2 _ le_rfl (by omega))).2
  apply gone
  apply (fun a : E.allowed (s+1+T+1) u v => (E.allowed_online a).1)
  refine env.protectedAcrossBits adm ne ⟨_,replay,2,start,?_⟩ b
  intro L nd all
  apply nd.length_le_of_subset (l₂ := [u,v])
  intro i hi
  have ci := (paddedCut env (ω := b) C R (fun j p => off j (mem j p)) cl
    (fun _ _ r => iff_of_true r.1 r.2) (all i hi) (by omega) le_rfl).mp cv
  simpa [C] using ci

/-- A failure requires a return without even indirect training via neutral pairs. -/
theorem untrainedLoss (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (start : 2 < n₀) (time : 2*n₀*Δ ≤ T) (pctOk : pct ≤ 100)
    (threshold : 200*k < pct*n₀) (bond : (env.run b).Bonded T (s+1+T) u v)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (ou : (env.run b).online (s+1+T+1) u) (ov : (env.run b).online (s+1+T+1) v)
    (fail : ¬ Path ((env.run b).linked (s+1+T+1)) u v) :
    ∃ x y r, (env.run b).Bonded T (s+1+T) u x ∧ (env.run b).linked r x y ∧ r < s+1 ∧
      (∀ i, r < i → i < s+1 → ¬ (env.run b).online i y) ∧ ¬ (env.run b).online (r+1) y ∧
      (∀ i, s+1 ≤ i → i ≤ s+1+T → (env.run b).allowed i x y) ∧
      ¬ (env.run b).allowed (s+1+T+1) x y ∧
      ¬ ∃ d, (Training env b (neutral env b (s+1) T) d x y ∨
        Training env b (neutral env b (s+1) T) d y x) ∧ d+Δ ≤ r ∧
        ∀ t, d ≤ t → t ≤ r → (env.run b).allowed t x y := by
  let E := env.run b
  let O := E.online (s+1+T+1)
  let C := Path (E.linked (s+1+T+1)) u
  let P := fun i => (O i → C i) ∧ (¬ O i → ∃ j, O j ∧ Spoke env b (s+1) T i j ∧ C j)
  have same (i j) (l : E.linked (s+1+T+1) i j) : C i ↔ C j :=
    ⟨fun p => p.next l,fun p => p.next (reverseLink E l)⟩
  have live {i} (o : O i) : P i ↔ C i := ⟨fun p => p.1 o,fun c => ⟨fun _ => c,fun g => (g o).elim⟩⟩
  have link {i j} (l : E.linked (s+1+T+1) i j) : P i ↔ P j := by
    have a := ((E.link_next _ _ _).mp l).1
    exact (live (E.allowed_online a).1).trans ((same i j l).trans (live (E.allowed_online (E.allowed_symm a)).1).symm)
  have bridge {i j} (m : E.Bonded T (s+1+T) u i) (h : Spoke env b (s+1) T i j)
      (g : ¬ O i) : P i ↔ P j := by
    have reset := fun z (a : E.Bonded T (s+1+T) i z) => off z (m.trans a)
    have oj := isolatedDeparture env adm pos delay start reset bits h g
    rw [live oj]
    constructor
    · intro p
      obtain ⟨z,oz,hz,c⟩ := p.2 g
      exact (bypassDepartures env adm pos delay time pctOk threshold reset bits last g hz h oz oj C same).mp c
    exact fun c => ⟨fun o => (g o).elim,fun _ => ⟨j,oj,h,c⟩⟩
  by_contra no
  apply fail
  apply (live ov).mp
  refine (wakeFold bond off P (fun x y m c => link (wakeContact env adm pos off m c (bits x y) delay)) ?_).mp
    ((live ou).mpr (.here u))
  intro x y r m old gap sleep out av
  by_cases a' : E.allowed (s+1+T+1) x y
  · have l := enabled env (retainID env (stored E old).2 gap.le) (bits x y) (Nat.add_le_add_left delay _) av
    exact link ((E.link_next _ _ _).mpr ⟨a',.inl l,noClose env _ _ _ _,noClose env _ _ _ _⟩)
  let A := neutral env b (s+1) T
  have cert : ∃ d, (Training env b A d x y ∨ Training env b A d y x) ∧ d+Δ ≤ r ∧ ∀ t, d ≤ t → t ≤ r → E.allowed t x y :=
    Classical.byContradiction fun h => no ⟨x,y,r,m,old,gap,sleep,out,av,a',h⟩
  obtain ⟨d,c,t,a⟩ := cert
  let F := pad env b (s+1) T
  have retry (R : Id → Id → Prop) {i j : Id} (f : Training env b A d i j) (w : R i j)
      (win : ∀ l, d ≤ l → l ≤ r → E.allowed l i j) : (env.run (select (F R))).linked r i j := by
    have mem := discover env (w := select (F R)) f
      (fun p _ u v h => (selected env (F R) p u v).mpr (.inr h))
    exact enabled env mem ((selected env (F R) d i j).mpr (.inl w)) t
      (fun l g h => (env.allowed_is_fixed b _ _ _ _).mp (win l g h))
  have replay (R : Id → Id → Prop) (pick : (Training env b A d x y ∧ R x y) ∨ (Training env b A d y x ∧ R y x)) :
      (env.run (select (F R))).Bonded T (s+1+T) x y := by
    refine .back (r := r) ?_ gap
      (fun i l g on => sleep i l g ((env.online_is_fixed _ b _ _).mp on))
      (fun on => out ((env.online_is_fixed _ b _ _).mp on))
      (fun i l g => (env.allowed_is_fixed b _ _ _ _).mp (av i l g))
    rcases pick with ⟨f,w⟩ | ⟨f,w⟩
    · exact retry R f w a
    exact reverseLink _ (retry R f w (fun i l g => E.allowed_symm (a i l g)))
  have h : Spoke env b (s+1) T x y := ⟨.back old gap sleep out av,⟨.inr (.inr ⟨r,gap,old⟩),av⟩,
    fun R f g => replay R (c.imp (fun e => ⟨e,f⟩) (fun e => ⟨e,g⟩))⟩
  by_cases ox : O x
  · by_cases oy : O y
    · rw [live ox,live oy]

      have repair {i j} (mi : E.Bonded T (s+1+T) u i) (ij : E.Bonded T (s+1+T) i j)
          (e : WakeEdge env b (s+1) T i j) (oi : O i) (oj : O j)
          (w : (env.run (select (F fun l z => l = i ∧ z = j))).Bonded T (s+1+T) i j)
          (bad : ¬ E.allowed (s+1+T+1) i j) : C i ↔ C j := by
        let R := F fun l z => l = i ∧ z = j
        refine survivorCut env adm pos delay pctOk threshold bits last (select R) j ?_ ?_ w.symm
          (.self w.symm.onlineLeft) oi oj C same
        · intro small
          exact bad (env.protectedAcrossBits adm (E.allowed_online (e.2 _ le_rfl (by omega))).2 ⟨_,w,small⟩ b)
        intro l z ml mz
        obtain ⟨n,lt,rte⟩ := pairRoutes env adm pos (fun z hz => off z (mi.trans hz)) ij e
          (R := R) (fun _ _ h g => h.resolve_right g) ml mz
        exact ⟨n,by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right Δ lt).trans time,rte⟩
      rcases c with f | f
      · have w := replay (fun i j => i = x ∧ j = y) (.inl ⟨f,rfl,rfl⟩)
        exact repair m h.1 h.2.1 ox oy w a'
      have w := replay (fun i j => i = y ∧ j = x) (.inr ⟨f,rfl,rfl⟩)
      exact (repair (m.trans h.1) h.1.symm (flipEdge env h.2.1) oy ox w.symm
        (fun g => a' (E.allowed_symm g))).symm
    exact (bridge (m.trans h.1) (flipSpoke env h) oy).symm
  exact bridge m h ox
end Mesh.Replay
