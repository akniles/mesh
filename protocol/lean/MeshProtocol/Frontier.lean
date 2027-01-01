import MeshProtocol.Untrained

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ) (b : Randomness Id) (R : Id → Id → Prop)

def ReadyDial (t : Nat) (x y : Id) : Prop :=
  ∃ p, Training env b R p x y ∧ R x y ∧ p+Δ ≤ t ∧
    ∀ i, p ≤ i → i ≤ t → (env.run b).allowed i x y

def ReadyEdge (t : Nat) (x y : Id) : Prop :=
  ReadyDial env b R t x y ∨ ReadyDial env b R t y x

/-- Parent frontierLoss. The first unrepeatable transition has repeatable inputs. -/
def Frontier (h : Nat) : Prop :=
  (∃ (t p i : Nat) (x y : Id), t ≤ h ∧ p < t ∧ t ≤ p+Δ ∧
    ((env.run b).actions p x)[i]? = some (.link y) ∧ (env.run b).finish x p i = some t ∧
    (env.run b).linked t x y ∧ Training env b R p x y ∧ ¬ ReadyEdge env b R t x y) ∨
  (∃ (t p i j : Nat) (x y z : Id), t ≤ h ∧ p < t ∧ t ≤ p+Δ ∧
    ((env.run b).actions p x)[i]? = some (.send y z) ∧ (env.run b).arrival x p i = some (t,j) ∧
    (env.run b).linked p x y ∧ ReadyEdge env b R p x y ∧ Training env b R p x z ∧
    ¬ Training env b R t y z)

theorem beforeFrontier {h : Nat} (none : ¬ Frontier env b R h) (t : Nat) (le : t ≤ h) :
    (∀ x y, (env.run b).linked t x y → ReadyEdge env b R t x y) ∧
    (∀ x y, y ∈ (env.run b).memory (t+1) x → Training env b R t x y) := by
  let E := env.run b
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have links : ∀ x y, E.linked t x y → ReadyEdge env b R t x y := by
      intro x y l
      cases t with
      | zero => exact (E.no_links _ _ l).elim
      | succ t =>
        obtain ⟨av,old,_⟩ := (E.link_next _ _ _).mp l
        rcases old with old | op
        · have extend {a c} (m : ReadyDial env b R t a c) (u : E.allowed (t+1) a c) :
              ReadyDial env b R (t+1) a c := by
            obtain ⟨p,f,r,g,w⟩ := m
            refine ⟨p,f,r,by omega,?_⟩
            intro i a' c'
            by_cases v : i ≤ t
            · exact w i a' v
            exact (show t+1 = i by omega) ▸ u
          exact ((ih t (by omega) (by omega)).1 x y old).imp
            (fun m => extend m av) (fun m => extend m (E.allowed_symm av))
        obtain ⟨p,i,g,w,act⟩ := (E.opened_iff _ _ _).mp op
        have dial {a c} (d : (E.actions p a)[i]? = some (.link c))
            (f : E.finish a p i = some (t+1)) (l' : E.linked (t+1) a c) :
            ReadyEdge env b R (t+1) a c := by
          have m := (subsetEmit E p a).subset (List.mem_iff_getElem?.mpr ⟨i,d⟩)
          simp [Flood.emit] at m
          exact Classical.byContradiction fun bad => none (.inl ⟨_,_,_,_,_,le,g,w,d,f,l',
            (ih p g (by omega)).2 a c m,bad⟩)
        rcases act with ⟨d,f,_⟩ | ⟨d,f,_⟩
        · exact dial d f l
        exact Or.symm (dial d f (reverseLink E l))
    refine ⟨links,?_⟩
    have learn {p : Nat} {x y} (e : ReadyEdge env b R p x y) : Training env b R p x y := by
      rcases e with ⟨d,m,_,l,_⟩ | ⟨d,m,r,l,a⟩
      · exact .wait m (by omega)
      exact .reverse m r l a
    intro x y mem
    have carry (v : y ∈ E.memory t x) : Training env b R t x y := by
      cases t with
      | zero => simp [E.start,proto,Flood.proto] at v
      | succ t => exact .wait ((ih t (by omega) (by omega)).2 x y v) (by omega)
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
        exact .intro ((E.told_contact _ _ _).mp he).2 on
      | linked u =>
        simp [Flood.learn] at v
        subst y
        cases t with
        | zero => exact (E.nobody _ on).elim
        | succ t => exact learn (links _ _ (reverseLink E ((E.told_linked _ _ _).mp he).1))
      | received u z =>
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp he
        obtain ⟨p,i,g,w,l,_,d,a⟩ := (E.received_sent _ _ _ _ _).mp hj
        obtain ⟨edges,ids⟩ := ih p g (by omega)
        simp [Flood.learn] at v
        rcases v with rfl | rfl
        · exact .wait (learn (Or.symm (edges _ _ l))) g.le
        have m := (subsetEmit E p u).subset (List.mem_iff_getElem?.mpr ⟨i,d⟩)
        simp [Flood.emit] at m
        exact Classical.byContradiction fun bad => none (.inr ⟨_,_,_,_,_,_,_,le,g,w,d,a,l,
          edges _ _ l,ids _ _ (by grind),bad⟩)
    rw [(E.sleeps on).1] at mem
    exact carry mem

/-- A timely uninterrupted relay works in either orientation, without a second dial. -/
theorem relayTraining {p t : Nat} {x y z : Id} (ready : ReadyEdge env b R p x y)
    (m : Training env b R p x z) (time : p+Δ ≤ t)
    (av : ∀ i, p ≤ i → i ≤ p+Δ → (env.run b).allowed i x y) : Training env b R t y z := by
  apply Training.wait _ time
  have extend {a c : Id} {d : Nat} (old : ∀ i, d ≤ i → i ≤ p → (env.run b).allowed i a c)
      (new : ∀ i, p ≤ i → i ≤ p+Δ → (env.run b).allowed i a c) :
      ∀ i, d ≤ i → i ≤ p+Δ → (env.run b).allowed i a c := by
    intro i l u
    rcases le_total i p with h | h
    · exact old i l h
    exact new i h u
  rcases ready with ⟨d,f,r,g,w⟩ | ⟨d,f,r,g,w⟩
  · exact .forward f m r g (extend w av)
  exact .reply f m r g (extend w fun i l u => (env.run b).allowed_symm (av i l u))

/-- Each obstruction has a trained initiating ID. In the relay case the
payload is trained as well. A full-latency event needs a missing tick or
an essential non-neutral pair; the latter cannot explain a relay. -/
def ExceptionAt (h : Nat) : Prop :=
  ∃ (t p i : Nat) (x y : Id), t ≤ h ∧ p < t ∧ t ≤ p+Δ ∧ Training env b R p x y ∧
    ((((env.run b).actions p x)[i]? = some (.link y) ∧ (env.run b).finish x p i = some t ∧
      (env.run b).linked t x y ∧ ¬ ReadyEdge env b R t x y ∧
      (t < p+Δ ∨ (∃ d, p ≤ d ∧ d < t ∧ ¬ (env.run b).allowed d x y) ∨ ¬ R x y)) ∨
    (∃ (j : Nat) (z : Id), ((env.run b).actions p x)[i]? = some (.send y z) ∧
      (env.run b).arrival x p i = some (t,j) ∧ (env.run b).linked p x y ∧
      ReadyEdge env b R p x y ∧ Training env b R p x z ∧ ¬ Training env b R t y z ∧
      (t < p+Δ ∨ ∃ d, p < d ∧ d ≤ t ∧ ¬ (env.run b).allowed d x y)))

theorem classify {h : Nat} (ex : Frontier env b R h) : ExceptionAt env b R h := by
  let E := env.run b
  have allowed {t : Nat} {x y : Id} (l : E.linked t x y) : E.allowed t x y := by
    cases t with
    | zero => exact (E.no_links _ _ l).elim
    | succ i => exact ((E.link_next _ _ _).mp l).1
  rcases ex with ⟨t,p,i,x,y,a,g,w,d,f,l,m,n⟩ | ⟨t,p,i,j,x,y,z,a,g,w,d,f,l,e,m,n⟩
  · refine ⟨t,p,i,x,y,a,g,w,m,.inl ⟨d,f,l,n,?_⟩⟩
    by_contra! no
    apply n
    refine .inl ⟨p,m,no.2.2,no.1,?_⟩
    intro r lo hi
    rcases hi.eq_or_lt with rfl | lt
    · exact allowed l
    exact no.2.1 r lo lt
  have xy : Training env b R p x y := by
    rcases e with ⟨u,v,_,b,_⟩ | ⟨u,v,r,b,c⟩
    · exact .wait v (by omega)
    exact .reverse v r b c
  refine ⟨t,p,i,x,y,a,g,w,xy,.inr ⟨j,z,d,f,l,e,m,n,?_⟩⟩
  by_contra! no
  apply n
  refine relayTraining env b R e m no.1 ?_
  intro r lo hi
  rcases lo.eq_or_lt with rfl | lt
  · exact allowed l
  exact no.2 r lt (hi.trans no.1)

/-- A reset endpoint cannot have been trained solely by ephemeral internal
links. Its own earlier introduction matured strictly before the reset. -/
def PriorBond (T s : Nat) (x : Id) : Prop := ∃ i y, 0 < i ∧ i+T < s ∧
  ((env.run b).contact i x y ∨ (env.run b).contact i y x) ∧
  (env.run b).Bonded T (i+T) x y

theorem priorBond {T s r : Nat} {x y : Id} (stable : (env.run b).StableContacts T)
    (l : (env.run b).linked r x y) (lt : r < s) (off : ¬ (env.run b).online s x) :
    PriorBond env b T s x := by
  let E := env.run b
  have ne : x ≠ y := by
    cases r with
    | zero => exact (E.no_links _ _ l).elim
    | succ i => exact (E.allowed_online ((E.link_next _ _ _).mp l).1).2
  by_contra no
  let p := fun z : Id => if z = x then 1 else 0
  have away {i : Nat} {z : Id} (hi : i ≤ r) (c : E.contact i x z ∨ E.contact i z x) : False := by
    have a (j : Nat) (lo : i ≤ j) (up : j ≤ i+T) : E.allowed j x z :=
      c.elim (fun h => stable i x z h j lo up) (fun h => E.allowed_symm (stable i z x h j lo up))
    have pos : 0 < i := Nat.pos_of_ne_zero fun eq => E.nobody x (eq ▸ (E.allowed_online (a i le_rfl (by omega))).1)
    by_cases time : i+T < s
    · exact no ⟨i,z,pos,time,c,c.elim (fun h => stable.bond E h) (fun h => (stable.bond E h).symm)⟩
    exact off (E.allowed_online (a s (by omega) (by omega))).1
  have rad := E.coneRadius p (s := r+1) (d := r) (by
    intro i hi u v c
    have a : u ≠ x := fun e => away hi (.inl (e ▸ c : E.contact i x v))
    have d : v ≠ x := fun e => away hi (.inr (e ▸ c : E.contact i u x))
    simp [p,a,d]) le_rfl ((E.coneSafety (noGuess E) r).1 x y l)
  simp [p,Ne.symm ne] at rad

theorem frontierLoss {k T n₀ a f pct s : Nat} {W : Nat → Nat} {u v : Id}
    (adm : env.Admissible k T n₀ a f pct W) (pos : 0 < T)
    (delay : Δ ≤ T) (start : 2 < n₀) (time : 2*n₀*Δ ≤ T) (pctOk : pct ≤ 100)
    (threshold : 200*k < pct*n₀) (bond : (env.run b).Bonded T (s+1+T) u v)
    (off : ∀ z, (env.run b).Bonded T (s+1+T) u z → ¬ (env.run b).online s z)
    (bits : ∀ i j : Id, gate q ((env.run b).bits (s+1) i) j = true)
    (last : ∀ i j : Id, gate q ((env.run b).bits (s+1+T-Δ) i) j = true)
    (ou : (env.run b).online (s+1+T+1) u) (ov : (env.run b).online (s+1+T+1) v)
    (fail : ¬ Path ((env.run b).linked (s+1+T+1)) u v) :
    ∃ r x y, r < s ∧ (env.run b).linked r x y ∧ PriorBond env b T s x ∧ PriorBond env b T s y ∧
      ¬ (env.run b).online s x ∧ ¬ (env.run b).online s y ∧
      ExceptionAt env b (neutral env b (s+1) T) r := by
  obtain ⟨x,y,r,m,l,g,gap,out,av,_,bad⟩ := untrainedLoss env adm pos delay start time pctOk threshold
    bond off bits last ou ov fail
  have lt : r < s := by
    by_contra h
    have e : r = s := by omega
    subst r
    cases s with
    | zero => exact (env.run b).no_links _ _ l
    | succ i => exact off x m ((env.run b).allowed_online (((env.run b).link_next _ _ _).mp l).1).1
  have stable := (adm b).2.2.2.2.2.2.1
  refine ⟨r,x,y,lt,l,priorBond env b stable l lt (off x m),
    priorBond env b stable (reverseLink _ l) lt (gap s lt (by omega)),off x m,
    gap s lt (by omega),classify env b _ ?_⟩
  by_contra none
  apply bad
  rcases (beforeFrontier env b _ none r le_rfl).1 x y l with ⟨p,h,_,t,w⟩ | ⟨p,h,_,t,w⟩
  · exact ⟨p,.inl h,t,w⟩
  exact ⟨p,.inr h,t,fun i a c => (env.run b).allowed_symm (w i a c)⟩
end Mesh.Replay
