import MeshProtocol.CausalFault

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T d h : Nat}
  {env : Environment (proto Id q) Δ} {b : Randomness Id} {R S : Id → Id → Prop}

/-- Parent BoundaryGap.essentialSplit. A filter need only preserve dials that
can actually mature, not every ordered pair in the original relation. -/
def CoversBy (env : Environment (proto Id q) Δ) (b : Randomness Id)
    (R S : Id → Id → Prop) (n : Nat) :=
  ∀ r ≤ n, ∀ i j, ReadyDial env b R r i j → S i j

private theorem trainCover {p n : Nat} {i j : Id} (cov : CoversBy env b R S n)
    (tr : Training env b R p i j) (time : p ≤ n) : Training env b S p i j := by
  induction tr with
  | intro c o => exact .intro c o
  | wait _ l ih => exact .wait (ih (by omega)) l
  | reverse a e l av ih =>
    exact .reverse (ih (by omega)) (cov _ time _ _ ⟨_,a,e,l,av⟩) l av
  | forward a _ e l av ih jh =>
    exact .forward (ih (by omega)) (jh (by omega))
      (cov _ time _ _ ⟨_,a,e,by omega,av⟩) l av
  | reply a _ e l av ih jh =>
    exact .reply (ih (by omega)) (jh (by omega))
      (cov _ time _ _ ⟨_,a,e,by omega,av⟩) l av

/-- A return requires at least one offline tick between departure and wake. -/
theorem robustCover {x y : Id} (cov : CoversBy env b R S (d-T-2))
    (a : (env.run (robust env b R)).Bonded T d x y) :
    (env.run (robust env b S)).Bonded T d x y := by
  let w := robust env b S
  induction a with
  | self o => exact .self ((env.online_is_fixed _ w _ _).mp o)
  | contact c av =>
    exact .contact ((env.contact_is_fixed _ w _ _ _).mp c)
      (fun r l h => (env.allowed_is_fixed _ w _ _ _).mp (av r l h))
  | keep _ u v ih =>
    exact (ih (fun r l => cov r (by omega))).keep
      ((env.online_is_fixed _ w _ _).mp u) ((env.online_is_fixed _ w _ _).mp v)
  | symm _ ih => exact (ih cov).symm
  | trans _ _ l r => exact (l cov).trans (r cov)
  | @back r u v s link gap off out av =>
    have on := ((env.run (robust env b R)).allowed_online
      ((env.run (robust env b R)).allowed_symm (av s le_rfl (by omega)))).1
    have ne : r+1 ≠ s := fun e => out (e.symm ▸ on)
    have le : r ≤ s+T-T-2 := by omega
    have lift {i j : Id} (a : ReadyDial env b R r i j) : ReadyDial env b S r i j := by
      have e := cov r le i j a
      obtain ⟨p,tr,_,l,v⟩ := a
      exact ⟨p,trainCover cov tr (by omega),e,l,v⟩
    have edge := robustDeparture env b R link (fun o => out ((env.online_is_fixed _ b _ _).mpr o))
    exact .back (robustLink env b S (edge.imp lift lift)) gap
      (fun t l h o => off t l h ((env.online_is_fixed _ w _ _).mpr o))
      (fun o => out ((env.online_is_fixed _ w _ _).mpr o))
      (fun t l h => (env.allowed_is_fixed _ w _ _ _).mp (av t l h))

def Joint (env : Environment (proto Id q) Δ) (b : Randomness Id) (T d : Nat)
    (x y z : Id) (R : Id → Id → Prop) :=
  (env.run (robust env b R)).Bonded T d x y ∧ (env.run (robust env b R)).Bonded T d x z

private theorem minimalJoint {x y z : Id} (j : Joint env b T d x y z Full) :
    ∃ R, Joint env b T d x y z R ∧
      ∀ S, (∀ i j, S i j → R i j) → Joint env b T d x y z S → ∀ i j, R i j → S i j := by
  classical
  let rel := fun (A : Finset (Id × Id)) (i j : Id) => (i,j) ∈ A
  let P := fun n => ∃ A : Finset (Id × Id), A.card = n ∧ Joint env b T d x y z (rel A)
  have ex : ∃ n, P n := by
    refine ⟨_,Finset.univ,rfl,?_⟩
    have eq : rel Finset.univ = Full := by funext i j; simp [rel,Full]
    rw [eq]; exact j
  obtain ⟨A,eq,ja⟩ := Nat.find_spec ex
  refine ⟨rel A,ja,?_⟩
  intro S sub js i k m
  let B := A.filter (fun p => S p.1 p.2)
  have e : rel B = S := by
    funext u v
    exact propext (Finset.mem_filter.trans (and_iff_right_of_imp (sub u v)))
  have jb : Joint env b T d x y z (rel B) := e.symm ▸ js
  have le : A.card ≤ B.card := eq.le.trans (Nat.find_min' ex ⟨B,rfl,jb⟩)
  have same : B = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) le
  exact (Finset.mem_filter.mp (show (i,k) ∈ B by rw [same]; exact m)).2

/-- Each indispensable direction is realized before the final reset window.
Blind peers cannot be endpoints of such a direction, even reversed. -/
theorem BoundaryGap.essentialSplit (gap : BoundaryGap env b T H h) (ok : Ready env H b)
    (delay : Δ ≤ T) :
    ∃ d x y z, T ≤ d ∧ d+1 < H ∧ Boundary (env.run b) T d x y z ∧
      (LostReturn env b T d ∨ ∃ R, Joint env b T d x y z R ∧
        (∀ S, (∀ i j, S i j → R i j) → Joint env b T d x y z S → ∀ i j, R i j → S i j) ∧
        (∀ i j, R i j → ∃ r ≤ d-T-2, ReadyDial env b R r i j ∧
          (env.run b).linked r i j ∧ (env.run (robust env b R)).linked r i j) ∧
        ∃ i, (env.run (robust env b R)).network T d x i ∧ (env.run b).online (d+1) i ∧
          ¬ AtMost h (fun j => (env.run (robust env b R)).network T d x j ∧ i ≠ j ∧
            (∀ t, d-T ≤ t → t ≤ d → (env.run b).allowed t i j) ∧
            j ∉ (env.run b).memory (d-Δ+1) i ∧ i ∉ (env.run b).memory (d-Δ+1) j ∧
            ¬ R i j ∧ ¬ R j i ∧
            ((env.run b).online (d+1) j → ¬ (Path (Inside (env.run b) T (d+1)) x i ↔
              Path (Inside (env.run b) T (d+1)) x j)))) := by
  obtain ⟨d,x,y,z,age,lt,bd,xz,all⟩ := gap
  refine ⟨d,x,y,z,age,lt,bd,?_⟩
  by_cases a : (env.run (robust env b Full)).Bonded T d x y
  case neg => exact .inl (brokenOfMissing env b Full bd.2.2.2.1.1 a).lost
  by_cases c : (env.run (robust env b Full)).Bonded T d x z
  case neg => exact .inl (brokenOfMissing env b Full xz c).lost
  obtain ⟨R,joint,minimal⟩ := minimalJoint (env := env) (b := b) (T := T) (d := d)
    (x := x) (y := y) (z := z) ⟨a,c⟩
  let S := fun i j => ∃ r ≤ d-T-2, ReadyDial env b R r i j
  have cov : CoversBy env b R S (d-T-2) := fun r l _ _ e => ⟨r,l,e⟩
  have needed := minimal S (by rintro i j ⟨_,_,_,_,e,_⟩; exact e)
    ⟨robustCover cov joint.1, robustCover cov joint.2⟩
  have known {i j} (e : R i j) : j ∈ (env.run b).memory (d-Δ+1) i := by
    obtain ⟨r,l,p,tr,_,u,_⟩ := needed i j e
    exact retainID env (discover env tr (fun t v a c _ => ok t (by omega) a c)) (by omega)
  refine .inr ⟨R,joint,minimal,?_,?_⟩
  · intro i j e
    obtain ⟨r,l,rd⟩ := needed i j e
    refine ⟨r,l,rd,?_,robustLink env b R (.inl rd)⟩
    obtain ⟨p,tr,_,u,av⟩ := rd
    exact enabled env (discover env tr (fun t v a c _ => ok t (by omega) a c))
      (ok p (by omega) i j) u av
  obtain ⟨i,m,o,n⟩ := all _ joint.1 joint.2 (fun _ e => robustSubset env b R ok e (by omega))
  refine ⟨i,m,o,fun sm => n (sm.mono ?_)⟩
  rintro j ⟨nj,ne,av,u,v,sep⟩
  exact ⟨nj,ne,av,u,v,fun e => u (known e),fun e => v (known e),sep⟩

/-- Parent pivotalReturn. A deletion matters only if a return itself loses
its bond at maturity, not merely its original dial. -/
def LostBack (env : Environment (proto Id q) Δ) (b : Randomness Id)
    (R S : Id → Id → Prop) (T r : Nat) (u v : Id) (s : Nat) :=
  ReadyEdge env b R r u v ∧ ¬ ReadyEdge env b S r u v ∧ r+2 ≤ s ∧
  (∀ t, r < t → t < s → ¬ (env.run b).online t v) ∧
  (∀ t, s ≤ t → t ≤ s+T → (env.run b).allowed t u v) ∧
  ¬ (env.run (robust env b S)).Bonded T (s+T) u v

private theorem lostBackOfMissing {x y : Id}
    (a : (env.run (robust env b R)).Bonded T d x y)
    (miss : ¬ (env.run (robust env b S)).Bonded T d x y) :
    ∃ r u v s, s+T ≤ d ∧ LostBack env b R S T r u v s := by
  let w := robust env b S
  induction a with
  | self o => exact (miss (.self ((env.online_is_fixed _ w _ _).mp o))).elim
  | contact c av =>
    exact (miss (.contact ((env.contact_is_fixed _ w _ _ _).mp c)
      (fun r l h => (env.allowed_is_fixed _ w _ _ _).mp (av r l h)))).elim
  | keep _ u v ih =>
    obtain ⟨r,i,j,s,l,e⟩ := ih (fun a => miss (a.keep ((env.online_is_fixed _ w _ _).mp u)
      ((env.online_is_fixed _ w _ _).mp v)))
    exact ⟨r,i,j,s,by omega,e⟩
  | symm _ ih => exact ih (fun a => miss a.symm)
  | @trans t x y z _ _ l r =>
    by_cases h : (env.run w).Bonded T t x y
    · exact r (fun a => miss (h.trans a))
    exact l h
  | @back r u v s link gap off out av =>
    have on := ((env.run (robust env b R)).allowed_online
      ((env.run (robust env b R)).allowed_symm (av s le_rfl (by omega)))).1
    have ne : r+1 ≠ s := fun e => out (e.symm ▸ on)
    refine ⟨r,u,v,s,le_rfl,robustDeparture env b R link
      (fun o => out ((env.online_is_fixed _ b _ _).mpr o)),?_,by omega,
      fun t l h o => off t l h ((env.online_is_fixed _ b _ _).mpr o),
      fun t l h => (env.allowed_is_fixed _ b _ _ _).mp (av t l h),miss⟩
    intro edge
    exact miss (.back (robustLink env b S edge) gap
      (fun t l h o => off t l h ((env.online_is_fixed _ w _ _).mpr o))
      (fun o => out ((env.online_is_fixed _ w _ _).mpr o))
      (fun t l h => (env.allowed_is_fixed _ w _ _ _).mp (av t l h)))

def Drop (R : Id → Id → Prop) (i j u v : Id) := R u v ∧ (u,v) ≠ (i,j)

/-- If the removed direction isn't itself the departure dial, its
completion must precede that departure by at least one full delay. -/
private theorem lostDial {i j u v : Id} {r : Nat} (rd : ReadyDial env b R r u v)
    (no : ¬ ReadyDial env b (Drop R i j) r u v) :
    ((u,v) = (i,j) ∧ ReadyDial env b R r i j) ∨
    ∃ p, p+Δ ≤ r ∧ Training env b R p u v ∧ ¬ Training env b (Drop R i j) p u v ∧
      ∃ t ≤ p, ReadyDial env b R t i j := by
  by_cases e : (u,v) = (i,j)
  · cases Prod.mk.inj e with
    | intro a c => subst u; subst v; exact .inl ⟨rfl,rd⟩
  obtain ⟨p,tr,m,l,av⟩ := rd
  have bad : ¬ Training env b (Drop R i j) p u v := fun h => no ⟨p,h,⟨m,e⟩,l,av⟩
  refine .inr ⟨p,l,tr,bad,?_⟩
  by_contra absent
  apply bad
  apply trainCover (n := p) _ tr le_rfl
  intro t le x y dial
  obtain ⟨a,c,g,k,f⟩ := dial
  refine ⟨g,fun eq => ?_⟩
  obtain ⟨ex,ey⟩ := Prod.mk.inj eq
  subst x; subst y
  exact absent ⟨t,le,a,c,g,k,f⟩

/-- Apply to the minimum supplied by BoundaryGap.essentialSplit. Select
an earliest missing departure, then orient it by the dial, not the wake. -/
theorem pivotalReturn {x y z i j : Id} (joint : Joint env b T d x y z R)
    (minimal : ∀ S, (∀ a c, S a c → R a c) → Joint env b T d x y z S → ∀ a c, R a c → S a c)
    (m : R i j) :
    ∃ r u v s, s+T ≤ d ∧ LostBack env b R (Drop R i j) T r u v s ∧
      (∀ t a c w, w+T ≤ d → LostBack env b R (Drop R i j) T t a c w → r ≤ t) ∧
      ∃ a c, ((a,c) = (u,v) ∨ (a,c) = (v,u)) ∧ ReadyDial env b R r a c ∧
        (((a,c) = (i,j) ∧ ReadyDial env b R r i j) ∨
        ∃ p, p+Δ ≤ r ∧ Training env b R p a c ∧ ¬ Training env b (Drop R i j) p a c ∧
          ∃ t ≤ p, ReadyDial env b R t i j) := by
  classical
  let S := Drop R i j
  have no : ¬ Joint env b T d x y z S := fun h =>
    (minimal S (fun _ _ g => g.1) h i j m).2 rfl
  let P := fun r => ∃ u v s, s+T ≤ d ∧ LostBack env b R S T r u v s
  have ex : ∃ r, P r := by
    by_cases a : (env.run (robust env b S)).Bonded T d x y
    · exact lostBackOfMissing joint.2 (fun c => no ⟨a,c⟩)
    exact lostBackOfMissing joint.1 a
  obtain ⟨u,v,s,l,f⟩ := Nat.find_spec ex
  refine ⟨_,u,v,s,l,f,fun _ a c w g e => Nat.find_min' ex ⟨a,c,w,g,e⟩,?_⟩
  rcases f.1 with h | h
  · exact ⟨u,v,.inl rfl,h,lostDial h (fun a => f.2.1 (.inl a))⟩
  exact ⟨v,u,.inr rfl,h,lostDial h (fun a => f.2.1 (.inr a))⟩

/-- Terminal support directions all carry actual traffic on a common
window. Earlier directions need not do so: they can train later dials. -/
theorem terminalWindow {x y z i j : Id} (joint : Joint env b T d x y z R)
    (minimal : ∀ S, (∀ a c, S a c → R a c) → Joint env b T d x y z S → ∀ a c, R a c → S a c)
    (m : R i j) (ok : Ready env H b) (lt : d < H)
    (late : ∀ t, ReadyDial env b R t i j → d < t+Δ+2+T) :
    ∀ t, d-T+Δ ≤ t → t+Δ ≤ d → (env.run b).linked t i j := by
  obtain ⟨r,u,v,s,l,f,_,a,c,orient,_,alt⟩ := pivotalReturn joint minimal m
  obtain ⟨_,_,gap,_,av,_⟩ := f
  rcases alt with ⟨eq,dial⟩ | ⟨p,h,_,_,w,g,rd⟩
  · have bound := late r dial
    have allow : ∀ t, s ≤ t → t ≤ s+T → (env.run b).allowed t i j := by
      rcases orient with e | e
      · obtain ⟨e₁,e₂⟩ := Prod.mk.inj (e.symm.trans eq)
        subst u; subst v; exact av
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj (e.symm.trans eq)
      subst u; subst v
      exact fun t g h => (env.run b).allowed_symm (av t g h)
    obtain ⟨p,tr,_,h,_⟩ := dial
    have mem := discover env tr (fun t g a c _ => ok t (by omega) a c)
    intro t lo hi
    exact enabled env (retainID env mem (show p ≤ s by omega)) (ok s (by omega) i j)
      (by omega) (fun w g k => allow w g (by omega))
  have := late w rd
  omega

/-- Parent terminalBatch. Even simultaneous deletion cannot disrupt
training of a departure dial that remains in the selected relation. -/
theorem terminalBatch {x y z : Id} (joint : Joint env b T d x y z R)
    (minimal : ∀ S, (∀ a c, S a c → R a c) → Joint env b T d x y z S → ∀ a c, R a c → S a c)
    (ok : Ready env H b) (lt : d < H)
    (pres : ∀ t i j, t+Δ+2+T ≤ d → ReadyDial env b R t i j → S i j)
    {r s : Nat} {u v : Id} (time : s+T ≤ d) (lost : LostBack env b R S T r u v s) :
    ((R u v ∧ ¬ S u v) ∨ (R v u ∧ ¬ S v u)) ∧
    ∀ t, d-T+Δ ≤ t → t+Δ ≤ d → (env.run b).linked t u v := by
  obtain ⟨edge,no,gap,_⟩ := lost
  have step {i j : Id} (a : ReadyDial env b R r i j) (n : ¬ ReadyDial env b S r i j) :
      (R i j ∧ ¬ S i j) ∧ ∀ t, d-T+Δ ≤ t → t+Δ ≤ d → (env.run b).linked t i j := by
    obtain ⟨p,tr,m,l,av⟩ := a
    have cov : CoversBy env b R S p := fun t h i j => pres t i j (by omega)
    have absent : ¬ S i j := fun e => n ⟨p,trainCover cov tr le_rfl,e,l,av⟩
    exact ⟨⟨m,absent⟩,terminalWindow joint minimal m ok lt
      (fun t rd => Nat.lt_of_not_ge (fun h => absent (pres t i j h rd)))⟩
  rcases edge with a | a
  · obtain ⟨m,h⟩ := step a (fun e => no (.inl e))
    exact ⟨.inl m,h⟩
  obtain ⟨m,h⟩ := step a (fun e => no (.inr e))
  exact ⟨.inr m,fun t l g => reverseLink _ (h t l g)⟩

/-- Parent terminalCut. Labels may change after a departure. No need to
assume that the middle node of a transitivity proof survives to d. -/
theorem terminalCut {x y z : Id} (joint : Joint env b T d x y z R)
    (minimal : ∀ S, (∀ a c, S a c → R a c) → Joint env b T d x y z S → ∀ a c, R a c → S a c)
    (ok : Ready env H b) (lt : d < H)
    (pres : ∀ t i j, t+Δ+2+T ≤ d → ReadyDial env b R t i j → S i j)
    (C : Nat → Id → Prop)
    (flat : ∀ t ≤ d, d < t+Δ → ∀ i j, (env.run (robust env b S)).Bonded T t i j →
      (C t i ↔ C t j))
    (carry : ∀ t < d, d < t+Δ → ∀ i, (env.run b).online t i → (env.run b).online (t+1) i →
      (C t i ↔ C (t+1) i))
    {i j : Id} (a : (env.run (robust env b R)).Bonded T d i j)
    (sep : ¬ (C d i ↔ C d j)) (pos : 0 < Δ) :
    ∃ r u v s, s+T ≤ d ∧ d < s+T+Δ ∧ LostBack env b R S T r u v s ∧
      ¬ (C (s+T) u ↔ C (s+T) v) ∧
      (∀ t, d-T+Δ ≤ t → t+Δ ≤ d → (env.run b).linked t u v) := by
  by_contra no
  let w := robust env b S
  have all {t i j} (e : (env.run (robust env b R)).Bonded T t i j) (le : t ≤ d)
      (late : d < t+Δ) : C t i ↔ C t j := by
    induction e with
    | self _ => exact Iff.rfl
    | contact c av =>
      exact flat _ le late _ _ (.contact ((env.contact_is_fixed _ w _ _ _).mp c)
        (fun r l h => (env.allowed_is_fixed _ w _ _ _).mp (av r l h)))
    | symm _ ih => exact (ih le late).symm
    | trans _ _ l r => exact (l le late).trans (r le late)
    | @keep t u v old onU onV ih =>
      by_cases h : d < t+Δ
      · have step := carry t (by omega) h
        have left := step u ((env.online_is_fixed _ b _ _).mp old.onlineLeft)
          ((env.online_is_fixed _ b _ _).mp onU)
        have right := step v ((env.online_is_fixed _ b _ _).mp old.symm.onlineLeft)
          ((env.online_is_fixed _ b _ _).mp onV)
        exact left.symm.trans ((ih (by omega) h).trans right)
      have bond : (env.run w).Bonded T t u v := by
        by_contra missing
        obtain ⟨r,i,j,s,time,bad⟩ := lostBackOfMissing old missing
        have gap := bad.2.2.1
        have cov : CoversBy env b R S r := fun n g a c => pres n a c (by omega)
        have lift {a c} (rd : ReadyDial env b R r a c) : ReadyDial env b S r a c := by
          have m := cov r le_rfl a c rd
          obtain ⟨p,tr,_,k,av⟩ := rd
          exact ⟨p,trainCover cov tr (by omega),m,k,av⟩
        exact bad.2.1 (bad.1.imp lift lift)
      exact flat _ le late _ _ (bond.keep ((env.online_is_fixed _ w _ _).mp onU)
        ((env.online_is_fixed _ w _ _).mp onV))
    | @back r u v s link gap off out av =>
      by_contra cut
      have miss := fun e => cut (flat _ le late u v e)
      have on := ((env.run (robust env b R)).allowed_online
        ((env.run (robust env b R)).allowed_symm (av s le_rfl (by omega)))).1
      have ne : r+1 ≠ s := fun e => out (e.symm ▸ on)
      have lost : LostBack env b R S T r u v s := by
        refine ⟨robustDeparture env b R link (fun o => out ((env.online_is_fixed _ b _ _).mpr o)),
          fun edge => miss (.back (robustLink env b S edge) gap
            (fun t l h o => off t l h ((env.online_is_fixed _ w _ _).mpr o))
            (fun o => out ((env.online_is_fixed _ w _ _).mpr o))
            (fun t l h => (env.allowed_is_fixed _ w _ _ _).mp (av t l h))),by omega,
          fun t l h o => off t l h ((env.online_is_fixed _ b _ _).mpr o),
          fun t l h => (env.allowed_is_fixed _ b _ _ _).mp (av t l h),miss⟩
      exact no ⟨r,u,v,s,le,late,lost,cut,(terminalBatch joint minimal ok lt pres le lost).2⟩
  exact sep (all a le_rfl (by omega))

/-- Parent blindLayer. Count the origin even if it never stores its own ID. -/
def Layer (env : Environment (proto Id q) Δ) (b : Randomness Id) (i : Id) (p : Nat) (u : Id) :=
  i = u ∨ i ∈ (env.run b).memory (p+1) u

/-- At each relay delay before the last retry, blindness forces growth on a
terminal endpoint or a specific crossing inside the reduced replay. -/
theorem blindLayer {x y z : Id} (joint : Joint env b T d x y z R)
    (minimal : ∀ S, (∀ a c, S a c → R a c) → Joint env b T d x y z S → ∀ a c, R a c → S a c)
    (ok : Ready env H b) (lt : d < H)
    (pres : ∀ t i j, t+Δ+2+T ≤ d → ReadyDial env b R t i j → S i j)
    {i j : Id} (a : (env.run (robust env b R)).Bonded T d i j)
    (ne : i ≠ j) (blind : i ∉ (env.run b).memory (d-Δ+1) j) (pos : 0 < Δ)
    {p : Nat} (lo : d-T+Δ ≤ p) (hi : p+Δ+Δ ≤ d) :
    (∃ t ≤ d, d < t+Δ ∧ ∃ u v, (env.run (robust env b S)).Bonded T t u v ∧
      Layer env b i p u ∧ ¬ Layer env b i p v) ∨
    ∃ r u v s, s+T ≤ d ∧ LostBack env b R S T r u v s ∧
      ∃ w, (w = u ∨ w = v) ∧ ¬ Layer env b i p w ∧ i ∈ (env.run b).memory (p+Δ+1) w := by
  by_cases cross : ∃ t ≤ d, d < t+Δ ∧ ∃ u v, (env.run (robust env b S)).Bonded T t u v ∧
      Layer env b i p u ∧ ¬ Layer env b i p v
  · exact .inl cross
  have flat : ∀ t ≤ d, d < t+Δ → ∀ u v, (env.run (robust env b S)).Bonded T t u v →
      (Layer env b i p u ↔ Layer env b i p v) := by
    intro t l h u v e
    exact ⟨fun g => Classical.byContradiction fun n => cross ⟨t,l,h,u,v,e,g,n⟩,
      fun g => Classical.byContradiction fun n => cross ⟨t,l,h,v,u,e.symm,g,n⟩⟩
  have sep : ¬ (Layer env b i p i ↔ Layer env b i p j) := by
    intro eq
    exact (eq.mp (.inl rfl)).elim ne (fun m => blind (retainID env m (by omega)))
  obtain ⟨r,u,v,s,l,_,lost,cut,win⟩ := terminalCut joint minimal ok lt pres
    (fun _ => Layer env b i p) flat (fun _ _ _ _ _ _ => Iff.rfl) a sep pos
  have pass {u v} (h : Layer env b i p u)
      (edge : ∀ t, p ≤ t → t ≤ p+Δ → (env.run b).linked t u v) :
      i ∈ (env.run b).memory (p+Δ+1) v := by
    rcases h with e | m
    · subst u
      exact (stored _ (reverseLink _ (edge _ (by omega) le_rfl))).2
    exact relayID env m edge
  refine .inr ⟨r,u,v,s,l,lost,?_⟩
  by_cases h : Layer env b i p u
  · exact ⟨v,.inr rfl,fun g => cut (iff_of_true h g),pass h (fun t a c => win t (by omega) (by omega))⟩
  have g : Layer env b i p v := Classical.byContradiction fun n => cut (iff_of_false h n)
  exact ⟨u,.inl rfl,h,pass g (fun t a c => reverseLink _ (win t (by omega) (by omega)))⟩

end Mesh.Replay
