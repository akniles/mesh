import MeshProtocol.ReplayCost

namespace Mesh.Replay
open Execution
variable {Id : Type} [Fintype Id] [DecidableEq Id] {q Δ : Nat}
  (env : Environment (proto Id q) Δ)

/-- A proof tree of forced learning, not an assumption on environments.
At a forward step the sender opens the relay link by s. -/
inductive Training (b : Randomness Id) (R : Id → Id → Prop) : Nat → Id → Id → Prop
  | intro : (env.run b).contact p u x → (env.run b).online p u → Training b R p u x
  | wait : Training b R p u x → p ≤ t → Training b R t u x
  | reverse : Training b R p u v → R u v → p+Δ ≤ s →
      (∀ i, p ≤ i → i ≤ s → (env.run b).allowed i u v) → Training b R s v u
  | forward : Training b R p u v → Training b R s u x → R u v → p+Δ ≤ s →
      (∀ i, p ≤ i → i ≤ s+Δ → (env.run b).allowed i u v) → Training b R (s+Δ) v x

  | reply : Training b R p u v → Training b R s v x → R u v → p+Δ ≤ s →
      (∀ i, p ≤ i → i ≤ s+Δ → (env.run b).allowed i u v) → Training b R (s+Δ) u x

theorem retainID {b : Randomness Id} {s t : Nat} {u x : Id}
    (h : x ∈ (env.run b).memory (s+1) u) (l : s ≤ t) : x ∈ (env.run b).memory (t+1) u := by
  let E := env.run b
  induction l with
  | refl => exact h
  | @step i _ ih =>
    change x ∈ E.memory (i+1+1) u
    by_cases on : E.online (i+1) u
    · have f := congrArg Prod.fst (E.runs on)
      dsimp only [proto] at f
      rw [f]
      exact List.mem_dedup.mpr (List.mem_append.mpr (.inl ih))
    rw [(E.sleeps on).1]
    exact ih

theorem relayID {b : Randomness Id} {s : Nat} {u v x : Id}
    (m : x ∈ (env.run b).memory (s+1) u)
    (edge : ∀ i, s ≤ i → i ≤ s+Δ → (env.run b).linked i u v) :
    x ∈ (env.run b).memory (s+Δ+1) v := by
  let E := env.run b
  have awake {i} (h : E.linked i u v) : E.online i u ∧ E.online i v := by
    cases i with
    | zero => exact (E.no_links _ _ h).elim
    | succ i =>
      have a := ((E.link_next _ _ _).mp h).1
      exact ⟨(E.allowed_online a).1,(E.allowed_online (E.allowed_symm a)).1⟩
  have l := edge s le_rfl (by omega)
  have send : .send v x ∈ E.actions s u := by
    have g := congrArg Prod.snd (E.runs (awake l).1)
    have f := congrArg Prod.fst (E.runs (awake l).1)
    dsimp only [proto] at g f
    rw [g,← f]
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨v,(stored E l).2,
      List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨x,m,rfl⟩))⟩,rfl⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp send
  obtain ⟨t,j,a,h,arr⟩ := E.sent_received hi edge
  have on := (awake (edge t a.le h)).2
  have ev := (E.received_sent t j u v x).mpr ⟨s,i,a,h,l,on,hi,arr⟩
  refine retainID env (s := t) ?_ h
  have f := congrArg Prod.fst (E.runs on)
  dsimp only [proto] at f
  change x ∈ E.memory (t+1) v
  rw [f]
  exact List.mem_dedup.mpr (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨_,List.mem_iff_getElem?.mpr ⟨j,ev⟩,by simp [Flood.learn]⟩)))

theorem discover {b w : Randomness Id} {R : Id → Id → Prop} {t : Nat} {u x : Id}
    (cert : Training env b R t u x)
    (gates : ∀ i, i ≤ t → ∀ v y, R v y → gate q ((env.run w).bits i v) y = true) :
    x ∈ (env.run w).memory (t+1) u := by
  induction cert with
  | intro c on =>
    exact remembered env ((env.contact_is_fixed b w _ _ _).mp c)
      ((env.online_is_fixed b w _ _).mp on) le_rfl
  | wait _ l ih => exact retainID env (ih fun i h => gates i (h.trans l)) l
  | reverse _ pick time av ih =>
    have m := ih (fun i h => gates i (by omega))
    exact (stored _ (reverseLink _ (enabled env m (gates _ (by omega) _ _ pick) time
      (fun i j k => (env.allowed_is_fixed b w _ _ _).mp (av i j k))))).2
  | forward _ _ pick time av ih im =>
    have m := ih (fun i h => gates i (by omega))
    apply relayID env (im fun i h => gates i (by omega))
    intro i j k
    exact enabled env m (gates _ (by omega) _ _ pick) (time.trans j)
      (fun r l h => (env.allowed_is_fixed b w _ _ _).mp (av r l (h.trans k)))

  | reply _ _ pick time av ih im =>
    have m := ih (fun i h => gates i (by omega))
    apply relayID env (im fun i h => gates i (by omega))
    intro i j k
    exact reverseLink _ (enabled env m (gates _ (by omega) _ _ pick) (time.trans j)
      (fun r l h => (env.allowed_is_fixed b w _ _ _).mp (av r l (h.trans k))))

theorem keepIndirect {k T n₀ a f pct s d p r : Nat} {W : Nat → Nat}
    (adm : env.Admissible k T n₀ a f pct W) {b : Randomness Id}
    {x y : Id} (C : Id → Prop) (cy : C y) (small : ∃ n < n₀, AtMost n C)
    (off : ∀ z, C z → ¬ (env.run b).online s z)
    (closed : ∀ i, s < i → i+T ≤ d → ∀ u v, (env.run b).contact i u v → (C u ↔ C v))
    (R : Id → Id → Prop)
    (internal : ∀ i, s < i → i+T ≤ d → ∀ u v, R u v →
      (∀ j, i ≤ j → j ≤ i+T → (env.run b).allowed j u v) → (C u ↔ C v))
    (cert : Training env b R p x y) (pick : R x y) (time : p+Δ ≤ r)
    (av : ∀ i, p ≤ i → i ≤ r → (env.run b).allowed i x y)
    (gap : r < s) (sleep : ∀ i, r < i → i ≤ s → ¬ (env.run b).online i y)
    (back : ∀ i, s+1 ≤ i → i ≤ s+1+T → (env.run b).allowed i x y)
    (gates : ∀ i, i ≤ p → ∀ u v, R u v → gate q ((env.run b).bits i u) v = true)
    (bit : gate q ((env.run b).bits (s+1) x) y = true) (delay : Δ ≤ T) :
    ∀ t, s+1+T ≤ t → t ≤ d+1 → (env.run b).linked t x y := by
  have m := discover env (w := select R) cert (fun i _ u v h => (selected env R i u v).mpr h)
  have l := enabled env m ((selected env R p x y).mpr pick) time
    (fun i j k => (env.allowed_is_fixed b _ _ _ _).mp (av i j k))
  have out : ∀ i, r < i → i ≤ s → ¬ (env.run (select R)).online i y :=
    fun i j k awake => sleep i j k ((env.online_is_fixed _ b _ _).mp awake)
  have all := extendWitness env adm C cy small off closed R internal
    (.back l (by omega) (fun i j k => out i j (by omega)) (out _ (by omega) (by omega))
      (fun i j k => (env.allowed_is_fixed b _ _ _ _).mp (back i j k))) back
  intro t lo hi
  exact enabled env (retainID env (discover env cert gates) (show p ≤ s+1 by omega)) bit
    (by omega) (fun i j k => all i j (k.trans hi))

end Mesh.Replay
