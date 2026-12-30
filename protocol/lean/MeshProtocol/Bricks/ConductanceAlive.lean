import Mathlib
import MeshProtocol.Bricks.Mixing
import MeshProtocol.Bricks.Conductance

/-!
# Conductance of the graph of alive entries

Like `Conductance.lean`, but an entry may be dead: `target j : Option V`, `none` means dead.
The graph is built from the alive entries only: the weight between `x` and `y` is the number of
alive entries from `x` to `y` plus the number of alive entries from `y` to `x`.

Main results:
* `aliveGraph`: this graph as a `WeightedGraph`, assuming every node owns at least `ℓ' ≥ 1`
  alive entries.
* `aliveGraph_hasConductance`: if at least `γ |S|` alive entries leave every set `S` with
  `2 |S| ≤ N`, and degrees are at most `dmax`, the conductance is at least `γ / dmax`.
  (The general part is `hasConductance_of_cut_card` from `Conductance.lean`.)
* `aliveGraph_tv_le`: the resulting mixing time of the lazy walk, with `γ = β ℓ / 2`.
-/

open Finset

namespace MeshBricks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The graph made of alive entries -/

/-- The number of alive entries `j < M` owned by `x` that point at `y`. -/
noncomputable def aliveCount (owner : ℕ → V) (target : ℕ → Option V) (M : ℕ) (x y : V) : ℝ :=
  (((range M).filter fun j => owner j = x ∧ target j = some y).card : ℝ)

/-- The weight between `x` and `y`: alive entries from `x` to `y` plus from `y` to `x`. -/
noncomputable def aliveWeight (owner : ℕ → V) (target : ℕ → Option V) (M : ℕ) (x y : V) : ℝ :=
  aliveCount owner target M x y + aliveCount owner target M y x

variable (owner : ℕ → V) (target : ℕ → Option V) (M : ℕ)

/-- Summing over the target recovers the alive entries owned by `x`. -/
lemma sum_aliveCount_target (x : V) :
    ∑ y, aliveCount owner target M x y =
      (((range M).filter fun j => owner j = x ∧ target j ≠ none).card : ℝ) := by
  unfold aliveCount
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : owner j = x
  · cases target j <;> simp [h]
  · simp [h]

/-- Summing over the owner recovers the alive entries pointing at `y`. -/
lemma sum_aliveCount_owner (y : V) :
    ∑ x, aliveCount owner target M x y =
      (((range M).filter fun j => target j = some y).card : ℝ) := by
  unfold aliveCount
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : target j = some y <;> simp [h]

/-- The degree: alive entries owned by `x` plus alive entries pointing at `x`. -/
lemma sum_aliveWeight (x : V) :
    ∑ y, aliveWeight owner target M x y =
      (((range M).filter fun j => owner j = x ∧ target j ≠ none).card : ℝ) +
        (((range M).filter fun j => target j = some x).card : ℝ) := by
  unfold aliveWeight
  rw [Finset.sum_add_distrib, sum_aliveCount_target, sum_aliveCount_owner]

variable {owner target M}

/-- The symmetric graph of the alive entries `j < M`.  Every node owns at least `ℓ' ≥ 1` alive
entries. -/
noncomputable def aliveGraph {ℓ' : ℕ} (hℓ' : 1 ≤ ℓ')
    (alive : ∀ x, ℓ' ≤ ((range M).filter fun j => owner j = x ∧ target j ≠ none).card) :
    WeightedGraph V where
  w := aliveWeight owner target M
  symm x y := by unfold aliveWeight; ring
  nonneg x y := by unfold aliveWeight aliveCount; positivity
  deg_pos x := by
    rw [sum_aliveWeight]
    have h1 : (ℓ' : ℝ) ≤ (((range M).filter fun j => owner j = x ∧ target j ≠ none).card : ℝ) :=
      by exact_mod_cast alive x
    have : (0 : ℝ) ≤ (((range M).filter fun j => target j = some x).card : ℝ) := by positivity
    have : (1 : ℝ) ≤ ℓ' := by exact_mod_cast hℓ'
    linarith

/-! ### The alive entry graph -/

variable {ℓ' : ℕ}

/-- Every alive entry from `S` to outside `S` adds at least `1` to the cut of `S`. -/
lemma alive_leaving_le_cut (hℓ' : 1 ≤ ℓ')
    (alive : ∀ x, ℓ' ≤ ((range M).filter fun j => owner j = x ∧ target j ≠ none).card)
    (S : Finset V) :
    (((range M).filter fun j => owner j ∈ S ∧ ∃ y, target j = some y ∧ y ∉ S).card : ℝ) ≤
      (aliveGraph hℓ' alive).cut S := by
  have hcount : (((range M).filter fun j => owner j ∈ S ∧ ∃ y, target j = some y ∧ y ∉ S).card
      : ℝ) = ∑ x ∈ S, ∑ y ∈ Sᶜ, aliveCount owner target M x y := by
    unfold aliveCount
    simp only [Finset.card_filter]
    push_cast
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : ∀ x y : V, (if owner j = x ∧ target j = some y then (1 : ℝ) else 0) =
        (if owner j = x then (if target j = some y then 1 else 0) else 0) := by
      intro x y
      by_cases h : owner j = x <;> simp [h]
    simp_rw [this]
    by_cases h1 : owner j ∈ S
    · cases ht : target j with
      | none => simp [h1]
      | some z => by_cases h2 : z ∈ S <;> simp [h1, h2]
    · simp [h1]
  rw [hcount]
  refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
  show _ ≤ aliveWeight owner target M x y
  unfold aliveWeight aliveCount
  have : (0 : ℝ) ≤ (((range M).filter fun j => owner j = y ∧ target j = some x).card : ℝ) := by
    positivity
  unfold aliveCount at *
  linarith

/-- **Bridge lemma.**  Every node owns at least `ℓ' ≥ 1` alive entries, every degree in the
alive graph is at most `dmax`, and for every non-empty `S` with `2 |S| ≤ N` at least `γ |S|` alive
entries leave `S`.  Then the alive graph has conductance at least `γ / dmax`. -/
theorem aliveGraph_hasConductance [Nonempty V] (hℓ' : 1 ≤ ℓ')
    (alive : ∀ x, ℓ' ≤ ((range M).filter fun j => owner j = x ∧ target j ≠ none).card)
    {γ dmax : ℝ} (hγ : 0 < γ) (hdeg : ∀ x, (aliveGraph hℓ' alive).deg x ≤ dmax)
    (hexp : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      γ * S.card ≤
        (((range M).filter fun j => owner j ∈ S ∧ ∃ y, target j = some y ∧ y ∉ S).card : ℝ)) :
    (aliveGraph hℓ' alive).HasConductance (γ / dmax) := by
  refine hasConductance_of_cut_card _ hγ hdeg (fun S hS hS2 => ?_)
  exact (hexp S hS hS2).trans (alive_leaving_le_cut hℓ' alive S)

/-- The conductance `γ / dmax` is at most `1` as soon as there are at least two nodes. -/
lemma aliveGraph_conductance_le_one (hN : 2 ≤ Fintype.card V) (hℓ' : 1 ≤ ℓ')
    (alive : ∀ x, ℓ' ≤ ((range M).filter fun j => owner j = x ∧ target j ≠ none).card)
    {γ dmax : ℝ} (hdeg : ∀ x, (aliveGraph hℓ' alive).deg x ≤ dmax)
    (hexp : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      γ * S.card ≤
        (((range M).filter fun j => owner j ∈ S ∧ ∃ y, target j = some y ∧ y ∉ S).card : ℝ)) :
    γ / dmax ≤ 1 :=
  div_le_one_of_cut_card _ hN hdeg
    (fun S hS hS2 => (hexp S hS hS2).trans (alive_leaving_le_cut hℓ' alive S))

/-- **Mixing of the lazy walk on the alive graph.**  Every node owns `ℓ` slots, at least `ℓ' ≥ 1`
of them alive, and at least `(β/2) ℓ |S|` alive entries leave every `S` with `2 |S| ≤ N`.  With
conductance `Φ = β ℓ / (2 dmax)`, the total variation distance to stationarity is at most `ε`
after `t ≥ 8 / Φ² * log (1 / (ε √(π x)))` steps. -/
theorem aliveGraph_tv_le (hN : 2 ≤ Fintype.card V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ')
    (alive : ∀ x, ℓ' ≤ ((range M).filter fun j => owner j = x ∧ target j ≠ none).card)
    {β dmax : ℝ} (hβ : 0 < β)
    (hdeg : ∀ x, (aliveGraph hℓ' alive).deg x ≤ dmax)
    (hexp : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      β / 2 * ℓ * S.card ≤
        (((range M).filter fun j => owner j ∈ S ∧ ∃ y, target j = some y ∧ y ∉ S).card : ℝ))
    (x : V) {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (ht : 8 / (β * ℓ / (2 * dmax)) ^ 2 *
      Real.log (1 / (ε * Real.sqrt ((aliveGraph hℓ' alive).stationary x))) ≤ t) :
    (1 / 2) * ∑ y, |((aliveGraph hℓ' alive).lazyMatrix ^ t) x y -
      (aliveGraph hℓ' alive).stationary y| ≤ ε := by
  have : Nonempty V := ⟨x⟩
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hγ : 0 < β * ℓ / 2 := by positivity
  have hexp' : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      β * ℓ / 2 * S.card ≤
        (((range M).filter fun j => owner j ∈ S ∧ ∃ y, target j = some y ∧ y ∉ S).card : ℝ) := by
    intro S h1 h2
    have := hexp S h1 h2
    linarith
  have hΦ := aliveGraph_hasConductance hℓ' alive hγ hdeg hexp'
  have hΦ1 := aliveGraph_conductance_le_one hN hℓ' alive hdeg hexp'
  have hΦeq : β * ℓ / 2 / dmax = β * ℓ / (2 * dmax) := by rw [div_div]
  rw [hΦeq] at hΦ hΦ1
  exact (aliveGraph hℓ' alive).lazy_walk_tv_le hΦ hΦ1 x hε t ht

end MeshBricks
