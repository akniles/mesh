import MeshProtocol.Replay

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)

theorem remembered {b : Randomness Id} {p t : Nat} {x y : Id}
    (c : (env.run b).contact p x y) (on : (env.run b).online p x) (le : p ≤ t) :
    y ∈ (env.run b).memory (t+1) x := by
  let E := env.run b
  induction le with
  | refl =>
    have f := congrArg Prod.fst (E.runs on)
    dsimp only [proto] at f
    change y ∈ E.memory _ _
    rw [f]
    exact List.mem_dedup.mpr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,(E.told_contact _ _ _).mpr ⟨on,c⟩,by simp [Flood.learn]⟩)))
  | @step t _ ih =>
    change y ∈ E.memory (t+1+1) x
    by_cases awake : E.online (t+1) x
    · have f := congrArg Prod.fst (E.runs awake)
      dsimp only [proto] at f
      rw [f]
      exact List.mem_dedup.mpr (List.mem_append.mpr (.inl ih))
    rw [(E.sleeps awake).1]
    exact ih

theorem enabled {b : Randomness Id} {s d : Nat} {x y : Id}
    (m : y ∈ (env.run b).memory (s+1) x)
    (bit : gate q ((env.run b).bits s x) y = true) (time : s+Δ ≤ d)
    (av : ∀ t, s ≤ t → t ≤ d → (env.run b).allowed t x y) :
    (env.run b).linked d x y := by
  let E := env.run b
  have on := (E.allowed_online (av s le_rfl (by omega))).1
  have act : Action.link y ∈ E.actions s x := by
    have g := congrArg Prod.snd (E.runs on)
    have f := congrArg Prod.fst (E.runs on)
    dsimp only [proto] at g f
    rw [g,← f]
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨y,m,List.mem_cons_self⟩,bit⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp act
  obtain ⟨r,l,h,f⟩ := E.asked_opens hi (fun t lo up => ⟨av t lo (by omega),trivial⟩)
  have op := (E.opened_iff r x y).mpr ⟨s,i,l,h,.inl ⟨hi,f,trivial⟩⟩
  suffices ∀ t, r ≤ t → t ≤ d → E.linked t x y from this _ (by omega) le_rfl
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro lo up
    refine (E.link_next _ _ _).mpr ⟨av _ (by omega) up,?_,noClose env _ _ _ _,noClose env _ _ _ _⟩
    by_cases eq : r = t+1
    · exact .inr (eq ▸ op)
    exact .inl (ih (by omega) (by omega))

/-- Even if the training dial was masked on this outcome, one enabled
wake dial suffices through the first unprotected tick. -/
theorem returnLink {k T n₀ a f pct s r p : Nat} {W : Nat → Nat}
    (adm : env.Admissible k T n₀ a f pct W) {b : Randomness Id}
    {x y : Id} (C : Id → Prop) (cx : C x) (cy : C y)
    (small : ∃ n < n₀, AtMost n C)
    (off : ∀ z, C z → ¬ (env.run b).online s z)
    (closed : ∀ u v, (env.run b).contact (s+1) u v → (C u ↔ C v))
    (c : (env.run b).contact p x y) (time : p+Δ ≤ r)
    (av : ∀ t, p ≤ t → t ≤ r → (env.run b).allowed t x y)
    (gap : r < s) (sleep : ∀ t, r < t → t ≤ s → ¬ (env.run b).online t y)
    (back : ∀ t, s+1 ≤ t → t ≤ s+1+T → (env.run b).allowed t x y)
    (bit : gate q ((env.run b).bits (s+1) x) y = true) (delay : Δ ≤ T) :
    (env.run b).linked (s+1+T+1) x y := by
  have on := ((env.run b).allowed_online (av p le_rfl (by omega))).1
  apply enabled env (remembered env c on (show p ≤ s+1 by omega)) bit (by omega)
  intro t l h
  by_cases up : t ≤ s+1+T
  · exact back t l up
  have eq : t = s+1+T+1 := by omega
  subst t
  exact protectReturn env adm C cx cy small off closed c time av gap sleep back b

end Mesh.Replay
