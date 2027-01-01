import MeshProtocol.Boundary
import MeshProtocol.Frontier

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ H T d : Nat}
  (env : Environment (proto Id q) Δ) (b : Randomness Id) (R : Id → Id → Prop)

/-- Parent robustSubset. Filter the tape, never the events or the network assumptions. -/
def Permit (p : Nat) (x y : Id) := Training env b R p x y ∧ R x y ∧
  ∀ i, p ≤ i → i ≤ p+Δ → (env.run b).allowed i x y

noncomputable def robust : Randomness Id := fun (t,x,i) =>
  select (Permit env b R t) (t,x,i)

theorem robustGate (p : Nat) (x y : Id) :
    gate q ((env.run (robust env b R)).bits p x) y = true ↔ Permit env b R p x y := by
  have h := selected env (Permit env b R p) p x y
  simp only [gate,List.any_eq_true,env.bits_are_used] at h ⊢
  exact h

private theorem traceRobust {r : Nat} {x y : Id}
    (l : (env.run (robust env b R)).linked r x y) :
    ∃ p, p < r ∧ (Permit env b R p x y ∨ Permit env b R p y x) ∧
      ∀ i, p+Δ ≤ i → i ≤ r → (env.run b).allowed i x y := by
  let E := env.run (robust env b R)
  have pick {p : Nat} {u v : Id} (a : Action.link v ∈ E.actions p u) : Permit env b R p u v := by
    by_cases on : E.online p u
    · have h := congrArg Prod.snd (E.runs on)
      dsimp only [proto] at h
      rw [h] at a
      exact (robustGate env b R p u v).mp (List.mem_filter.mp a).2
    simp [(E.sleeps on).2] at a
  induction r with
  | zero => exact (E.no_links _ _ l).elim
  | succ r ih =>
    obtain ⟨av,h,_⟩ := (E.link_next _ _ _).mp l
    have now := (env.allowed_is_fixed _ b _ _ _).mp av
    rcases h with old | op
    · obtain ⟨p,lt,gateP,prev⟩ := ih old
      refine ⟨p,by omega,gateP,?_⟩
      intro i lo hi
      by_cases e : i = r+1
      · exact e.symm ▸ now
      exact prev i lo (by omega)
    obtain ⟨p,i,lt,up,h⟩ := (E.opened_iff _ _ _).mp op
    refine ⟨p,lt,?_,fun i lo hi => (show r+1 = i by omega) ▸ now⟩
    rcases h with ⟨a,_⟩ | ⟨a,_⟩
    · exact .inl (pick (List.mem_of_getElem? a))
    exact .inr (pick (List.mem_of_getElem? a))

/-- An early optional completion cannot matter at departure until its dial has matured. -/
theorem robustDeparture {r : Nat} {x y : Id}
    (l : (env.run (robust env b R)).linked r x y) (off : ¬ (env.run b).online (r+1) y) :
    ReadyEdge env b R r x y := by
  obtain ⟨p,lt,pick,tail⟩ := traceRobust env b R l
  let E := env.run b
  have finish (a : ∀ i, p ≤ i → i ≤ p+Δ → E.allowed i x y) :
      p+Δ ≤ r ∧ ∀ i, p ≤ i → i ≤ r → E.allowed i x y := by
    constructor
    · by_contra h
      exact off (E.allowed_online (E.allowed_symm (a _ (by omega) (by omega)))).1
    intro i lo hi
    by_cases h : i ≤ p+Δ
    · exact a i lo h
    exact tail i (by omega) hi
  rcases pick with ⟨tr,h,a⟩ | ⟨tr,h,a⟩
  · exact .inl ⟨p,tr,h,finish a⟩
  obtain ⟨time,av⟩ := finish (fun i j k => E.allowed_symm (a i j k))
  exact .inr ⟨p,tr,h,time,fun i j k => E.allowed_symm (av i j k)⟩

theorem robustSubset (ok : Ready env H b) {x y : Id}
    (bond : (env.run (robust env b R)).Bonded T d x y) (lt : d < H) :
    (env.run b).Bonded T d x y := by
  induction bond with
  | self o => exact .self ((env.online_is_fixed _ b _ _).mp o)
  | contact c av =>
    exact .contact ((env.contact_is_fixed _ b _ _ _).mp c)
      (fun r l h => (env.allowed_is_fixed _ b _ _ _).mp (av r l h))
  | keep _ u v ih =>
    exact (ih (by omega)).keep ((env.online_is_fixed _ b _ _).mp u)
      ((env.online_is_fixed _ b _ _).mp v)
  | symm _ ih => exact (ih lt).symm
  | trans _ _ l r => exact (l lt).trans (r lt)
  | @back r u v s link gap off out av =>
    have gone : ¬ (env.run b).online (r+1) v := fun o => out ((env.online_is_fixed _ b _ _).mpr o)
    refine .back (r := r) ?_ gap
      (fun t l h o => off t l h ((env.online_is_fixed _ b _ _).mpr o)) gone
      (fun t l h => (env.allowed_is_fixed _ b _ _ _).mp (av t l h))
    have actual {i j : Id} (h : ReadyDial env b R r i j) : (env.run b).linked r i j := by
      obtain ⟨p,tr,_,time,allow⟩ := h
      exact enabled env (discover env tr (fun t l x y _ => ok t (by omega) x y))
        (ok p (by omega) i j) time allow
    exact (robustDeparture env b R link gone).elim actual (fun h => reverseLink _ (actual h))

private theorem forceRobust {p r : Nat} {x y : Id}
    (tr : Training env b R p x y) (pick : R x y) (time : p+Δ ≤ r)
    (av : ∀ i, p ≤ i → i ≤ r → (env.run b).allowed i x y)
    (m : y ∈ (env.run (robust env b R)).memory (p+1) x) :
    (env.run (robust env b R)).linked r x y :=
  enabled env m ((robustGate env b R p x y).mpr ⟨tr,pick,fun i l h => av i l (h.trans time)⟩)
    time (fun i l h => (env.allowed_is_fixed b _ _ _ _).mp (av i l h))

theorem robustLearn {p : Nat} {x y : Id} (tr : Training env b R p x y) :
    y ∈ (env.run (robust env b R)).memory (p+1) x := by
  induction tr with
  | intro c on =>
    exact remembered env ((env.contact_is_fixed b _ _ _ _).mp c)
      ((env.online_is_fixed b _ _ _).mp on) le_rfl
  | wait _ l ih => exact retainID env ih l
  | reverse tr pick time av ih =>
    exact (stored _ (reverseLink _ (forceRobust env b R tr pick time av ih))).2
  | forward tr _ pick time av ih im =>
    apply relayID env im
    intro i j k
    exact forceRobust env b R tr pick (time.trans j) (fun r l h => av r l (h.trans k)) ih
  | reply tr _ pick time av ih im =>
    apply relayID env im
    intro i j k
    exact reverseLink _ (forceRobust env b R tr pick (time.trans j)
      (fun r l h => av r l (h.trans k)) ih)

theorem robustLink {r : Nat} {x y : Id} (e : ReadyEdge env b R r x y) :
    (env.run (robust env b R)).linked r x y := by
  rcases e with ⟨_,tr,pick,time,av⟩ | ⟨_,tr,pick,time,av⟩
  · exact forceRobust env b R tr pick time av (robustLearn env b R tr)
  exact reverseLink _ (forceRobust env b R tr pick time av (robustLearn env b R tr))

/-- A missing return is relevant only along an unbroken chain of failed
replays leading to one of the two boundary obligations. -/
inductive Broken (T : Nat) : Nat → Id → Id → Prop
  | back {r s : Nat} {u v : Id} : (env.run b).linked r u v → r < s →
      (∀ i, r < i → i < s → ¬ (env.run b).online i v) → ¬ (env.run b).online (r+1) v →
      (∀ i, s ≤ i → i ≤ s+T → (env.run b).allowed i u v) →
      ¬ ReadyEdge env b R r u v → ExceptionAt env b R r →
      ¬ (env.run (robust env b R)).Bonded T (s+T) u v → Broken T (s+T) u v
  | keep : Broken T t u v → (env.run b).online (t+1) u → (env.run b).online (t+1) v →
      ¬ (env.run (robust env b R)).Bonded T (t+1) u v → Broken T (t+1) u v
  | symm : Broken T t u v → Broken T t v u
  | left : Broken T t u v → (env.run b).Bonded T t v w →
      ¬ (env.run (robust env b R)).Bonded T t u w → Broken T t u w
  | right : (env.run (robust env b R)).Bonded T t u v → Broken T t v w →
      ¬ (env.run (robust env b R)).Bonded T t u w → Broken T t u w

theorem brokenOfMissing {u v : Id} (bond : (env.run b).Bonded T d u v)
    (miss : ¬ (env.run (robust env b R)).Bonded T d u v) : Broken env b R T d u v := by
  let w := robust env b R
  induction bond with
  | self o => exact (miss (.self ((env.online_is_fixed b w _ _).mp o))).elim
  | contact c av =>
    exact (miss (.contact ((env.contact_is_fixed b w _ _ _).mp c)
      (fun r l h => (env.allowed_is_fixed b w _ _ _).mp (av r l h)))).elim
  | keep _ u v ih =>
    exact .keep (ih fun a => miss (a.keep ((env.online_is_fixed b w _ _).mp u)
      ((env.online_is_fixed b w _ _).mp v))) u v miss
  | symm _ ih => exact .symm (ih fun a => miss a.symm)
  | @trans t x y z _ yz l r =>
    by_cases h : (env.run w).Bonded T t x y
    · exact .right h (r fun a => miss (h.trans a)) miss
    exact .left (l h) yz miss
  | @back r x y s link gap off out av =>
    have neg : ¬ ReadyEdge env b R r x y := by
      intro ready
      exact miss (.back (robustLink env b R ready) gap
        (fun i l h o => off i l h ((env.online_is_fixed b w _ _).mpr o))
        (fun o => out ((env.online_is_fixed b w _ _).mpr o))
        (fun i l h => (env.allowed_is_fixed b w _ _ _).mp (av i l h)))
    refine .back link gap off out av neg (classify env b R ?_) miss
    by_contra no
    exact neg ((beforeFrontier env b R no r le_rfl).1 x y link)

variable {env b}

theorem BoundaryGap.robustSplit {h : Nat} (gap : BoundaryGap env b T H h) (ok : Ready env H b) :
    ∃ d x y z, T ≤ d ∧ d+1 < H ∧ Boundary (env.run b) T d x y z ∧
      ∀ S : Id → Id → Prop, Broken env b S T d x y ∨ Broken env b S T d x z ∨
        ∃ i, (env.run (robust env b S)).network T d x i ∧ (env.run b).online (d+1) i ∧
          ¬ AtMost h (fun j => (env.run (robust env b S)).network T d x j ∧ i ≠ j ∧
            (∀ t, d-T ≤ t → t ≤ d → (env.run b).allowed t i j) ∧
            j ∉ (env.run b).memory (d-Δ+1) i ∧ i ∉ (env.run b).memory (d-Δ+1) j ∧
            ((env.run b).online (d+1) j → ¬ (Path (Inside (env.run b) T (d+1)) x i ↔
              Path (Inside (env.run b) T (d+1)) x j))) := by
  obtain ⟨d,x,y,z,age,lt,bd,xz,all⟩ := gap
  refine ⟨d,x,y,z,age,lt,bd,?_⟩
  intro S
  let w := robust env b S
  by_cases a : (env.run w).Bonded T d x y
  · by_cases c : (env.run w).Bonded T d x z
    · exact .inr (.inr (all w a c (fun _ m => robustSubset env b S ok m (by omega))))
    exact .inr (.inl (brokenOfMissing env b S xz c))
  exact .inl (brokenOfMissing env b S bd.2.2.2.1.1 a)

end Mesh.Replay
