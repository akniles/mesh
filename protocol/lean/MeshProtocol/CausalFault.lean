import MeshProtocol.RobustReplay

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ) (b : Randomness Id)

abbrev Full (_ _ : Id) : Prop := True

/-- Parent BoundaryGap.causalSplit. True indexes an edge, false an ID.
Follow only failed prerequisites. Leaves identify a particular exceptional action. -/
inductive Fault : Bool → Nat → Id → Id → Prop
  | flip : Fault true t x y → Fault true t y x
  | persist : (env.run b).linked (t+1) x y → ¬ ReadyEdge env b Full (t+1) x y →
      Fault true t x y → Fault true (t+1) x y
  | dial : p < t → t ≤ p+Δ → ((env.run b).actions p x)[i]? = some (.link y) →
      (env.run b).finish x p i = some t → (env.run b).linked t x y → ¬ ReadyEdge env b Full t x y →
      Fault false p x y → Fault true t x y
  | retain : ¬ Training env b Full (t+1) x y → Fault false t x y → Fault false (t+1) x y
  | notice : ¬ Training env b Full t x y → Fault true t x y → Fault false t x y
  | frame : p < t → t ≤ p+Δ → ((env.run b).actions p x)[i]? = some (.send y z) →
      (env.run b).arrival x p i = some (t,j) → (u = x ∨ u = z) → ¬ Training env b Full t y u →
      Fault true p x y → Fault false t y u
  | data : p < t → t ≤ p+Δ → (env.run b).linked p x y →
      ((env.run b).actions p x)[i]? = some (.send y z) → (env.run b).arrival x p i = some (t,j) →
      ¬ Training env b Full t y z → Fault false p x z → Fault false t y z
  | finish : p < t → t ≤ p+Δ → ((env.run b).actions p x)[i]? = some (.link y) →
      (env.run b).finish x p i = some t → (env.run b).linked t x y → Training env b Full p x y →
      ¬ ReadyEdge env b Full t x y →
      (t < p+Δ ∨ ∃ d, p ≤ d ∧ d < t ∧ ¬ (env.run b).allowed d x y) → Fault true t x y
  | arrival : p < t → t ≤ p+Δ → ((env.run b).actions p x)[i]? = some (.send y z) →
      (env.run b).arrival x p i = some (t,j) → (env.run b).linked p x y →
      ReadyEdge env b Full p x y → Training env b Full p x z → ¬ Training env b Full t y z →
      (t < p+Δ ∨ ∃ d, p < d ∧ d ≤ t ∧ ¬ (env.run b).allowed d x y) → Fault false t y z

theorem causalFault (t : Nat) :
    (∀ x y, (env.run b).linked t x y → ¬ ReadyEdge env b Full t x y → Fault env b true t x y) ∧
    (∀ x y, y ∈ (env.run b).memory (t+1) x → ¬ Training env b Full t x y → Fault env b false t x y) := by
  let E := env.run b
  have allowed {t : Nat} {x y : Id} (l : E.linked t x y) : E.allowed t x y := by
    cases t with
    | zero => exact (E.no_links _ _ l).elim
    | succ i => exact ((E.link_next _ _ _).mp l).1
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have links : ∀ x y, E.linked t x y → ¬ ReadyEdge env b Full t x y → Fault env b true t x y := by
      intro x y l bad
      cases t with
      | zero => exact (E.no_links _ _ l).elim
      | succ t =>
        obtain ⟨av,old,_⟩ := (E.link_next _ _ _).mp l
        rcases old with old | op
        · have extend {a c} (m : ReadyDial env b Full t a c) (u : E.allowed (t+1) a c) :
              ReadyDial env b Full (t+1) a c := by
            obtain ⟨p,f,r,g,w⟩ := m
            refine ⟨p,f,r,by omega,?_⟩
            intro i a' c'
            by_cases v : i ≤ t
            · exact w i a' v
            exact (show t+1 = i by omega) ▸ u
          refine .persist l bad ((ih t (by omega)).1 x y old fun e => bad ?_)
          exact e.imp (fun m => extend m av) (fun m => extend m (E.allowed_symm av))
        obtain ⟨p,i,g,w,act⟩ := (E.opened_iff _ _ _).mp op
        have dial {a c} (d : (E.actions p a)[i]? = some (.link c))
            (f : E.finish a p i = some (t+1)) (l' : E.linked (t+1) a c)
            (n : ¬ ReadyEdge env b Full (t+1) a c) : Fault env b true (t+1) a c := by
          have m := (subsetEmit E p a).subset (List.mem_iff_getElem?.mpr ⟨i,d⟩)
          simp [Flood.emit] at m
          by_cases tr : Training env b Full p a c
          · refine .finish g w d f l' tr n ?_
            by_contra! no
            apply n
            refine .inl ⟨p,tr,trivial,no.1,?_⟩
            intro r lo hi
            rcases hi.eq_or_lt with rfl | lt
            · exact allowed l'
            exact no.2 r lo lt
          exact .dial g w d f l' n ((ih p g).2 a c m tr)
        rcases act with ⟨d,f,_⟩ | ⟨d,f,_⟩
        · exact dial d f l bad
        exact .flip (dial d f (reverseLink E l) fun e => bad (Or.symm e))
    refine ⟨links,?_⟩
    have learn {p : Nat} {x y} (e : ReadyEdge env b Full p x y) : Training env b Full p x y := by
      rcases e with ⟨d,m,_,l,_⟩ | ⟨d,m,r,l,a⟩
      · exact .wait m (by omega)
      exact .reverse m r l a
    intro x y mem bad
    have carry (v : y ∈ E.memory t x) : Fault env b false t x y := by
      cases t with
      | zero => simp [E.start,proto,Flood.proto] at v
      | succ t => exact .retain bad ((ih t (by omega)).2 x y v fun tr => bad (.wait tr (by omega)))
    change y ∈ E.memory (t+1) x at mem
    by_cases on : E.online t x
    · have eq := congrArg Prod.fst (E.runs on)
      dsimp only [proto] at eq
      rw [eq] at mem
      rcases List.mem_append.mp (List.mem_dedup.mp mem) with m | m
      · exact carry m
      obtain ⟨ev,he,v⟩ := List.mem_flatMap.mp m
      cases ev with
      | woke => simp [Flood.learn] at v
      | contact u =>
        simp [Flood.learn] at v
        subst y
        exact (bad (.intro ((E.told_contact _ _ _).mp he).2 on)).elim
      | linked u =>
        simp [Flood.learn] at v
        subst y
        cases t with
        | zero => exact (E.nobody _ on).elim
        | succ t =>
          have l := reverseLink E ((E.told_linked _ _ _).mp he).1
          exact .notice bad (links _ _ l fun e => bad (learn e))
      | received u z =>
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp he
        obtain ⟨p,i,g,w,l,_,d,a⟩ := (E.received_sent _ _ _ _ _).mp hj
        obtain ⟨edges,ids⟩ := ih p g
        simp [Flood.learn] at v
        rcases v with rfl | rfl
        · exact .frame g w d a (.inl rfl) bad (edges _ _ l fun e =>
            bad (.wait (learn (Or.symm e)) g.le))
        have m := (subsetEmit E p u).subset (List.mem_iff_getElem?.mpr ⟨i,d⟩)
        simp [Flood.emit] at m
        by_cases e : ReadyEdge env b Full p u x
        · by_cases tr : Training env b Full p u y
          · refine .arrival g w d a l e tr bad ?_
            by_contra! no
            apply bad
            refine relayTraining env b Full e tr no.1 ?_
            intro r lo hi
            rcases lo.eq_or_lt with rfl | lt
            · exact allowed l
            exact no.2 r lt (hi.trans no.1)
          exact .data g w l d a bad (ids _ _ (by grind) tr)
        exact .frame g w d a (.inr rfl) bad (edges _ _ l e)
    rw [(E.sleeps on).1] at mem
    exact carry mem

variable {env b} {T H d h : Nat}

/-- The fault is attached to a genuinely missing return, not just some
exception somewhere in the execution prefix. -/
def LostReturn (env : Environment (proto Id q) Δ) (b : Randomness Id) (T d : Nat) :=
  ∃ r s x y, s+T ≤ d ∧ (env.run b).linked r x y ∧ r < s ∧
    (∀ i, r < i → i < s → ¬ (env.run b).online i y) ∧ ¬ (env.run b).online (r+1) y ∧
    (∀ i, s ≤ i → i ≤ s+T → (env.run b).allowed i x y) ∧
    ¬ (env.run (robust env b Full)).Bonded T (s+T) x y ∧ Fault env b true r x y

theorem Broken.lost {u v : Id} (br : Broken env b Full T d u v) : LostReturn env b T d := by
  induction br with
  | back l g off out av n _ miss =>
    exact ⟨_,_,_,_,le_rfl,l,g,off,out,av,miss,(causalFault env b _).1 _ _ l n⟩
  | keep _ _ _ _ ih =>
    obtain ⟨r,s,x,y,le,rest⟩ := ih
    exact ⟨r,s,x,y,Nat.le_succ_of_le le,rest⟩
  | symm _ ih | left _ _ _ ih | right _ _ _ ih => exact ih

theorem BoundaryGap.causalSplit (gap : BoundaryGap env b T H h) (ok : Ready env H b) :
    ∃ d x y z, T ≤ d ∧ d+1 < H ∧ Boundary (env.run b) T d x y z ∧
      (LostReturn env b T d ∨
        ∃ i, (env.run (robust env b Full)).network T d x i ∧ (env.run b).online (d+1) i ∧
          ¬ AtMost h (fun j => (env.run (robust env b Full)).network T d x j ∧ i ≠ j ∧
            (∀ t, d-T ≤ t → t ≤ d → (env.run b).allowed t i j) ∧
            j ∉ (env.run b).memory (d-Δ+1) i ∧ i ∉ (env.run b).memory (d-Δ+1) j ∧
            ((env.run b).online (d+1) j → ¬ (Path (Inside (env.run b) T (d+1)) x i ↔
              Path (Inside (env.run b) T (d+1)) x j)))) := by
  obtain ⟨d,x,y,z,age,lt,bd,all⟩ := gap.robustSplit ok
  refine ⟨d,x,y,z,age,lt,bd,?_⟩
  rcases all Full with br | br | blind
  · exact .inl br.lost
  · exact .inl br.lost
  exact .inr blind

end Mesh.Replay
