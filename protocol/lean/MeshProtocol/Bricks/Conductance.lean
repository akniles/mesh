import MeshProtocol.Bricks.Mixing

/-!
# From "many leaving entries" to conductance

The graph is built from the realised entries `j < M`: entry `j` is owned by `owner j` and points
at `target j`.  The weight between `x` and `y` is the number of entries from `x` to `y` plus the
number of entries from `y` to `x`.

Main results:
* `entryGraph`: this graph as a `WeightedGraph`.
* `hasConductance_of_cut_card`: if every set `S` with `2 |S| ≤ N` has `cut S ≥ γ |S|` and all
  degrees are at most `dmax`, then the graph has conductance at least `γ / dmax`.
* `entryGraph_hasConductance`: the same for `entryGraph`, assuming that at least `γ |S|` entries
  leave every such set.
* `entryGraph_tv_le`: the resulting mixing time for the lazy walk, with `γ = β ℓ / 2`.
-/

open Finset

namespace MeshBricks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The graph made of entries -/

/-- The number of entries `j < M` owned by `x` that point at `y`. -/
noncomputable def entryCount (owner target : ℕ → V) (M : ℕ) (x y : V) : ℝ :=
  (((range M).filter fun j => owner j = x ∧ target j = y).card : ℝ)

/-- The weight between `x` and `y`: entries from `x` to `y` plus entries from `y` to `x`. -/
noncomputable def entryWeight (owner target : ℕ → V) (M : ℕ) (x y : V) : ℝ :=
  entryCount owner target M x y + entryCount owner target M y x

variable (owner target : ℕ → V) (M : ℕ)

/-- Summing over the target recovers the entries owned by `x`. -/
lemma sum_entryCount_target (x : V) :
    ∑ y, entryCount owner target M x y = (((range M).filter fun j => owner j = x).card : ℝ) := by
  unfold entryCount
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : owner j = x <;> simp [h]

/-- Summing over the owner recovers the entries pointing at `y`. -/
lemma sum_entryCount_owner (y : V) :
    ∑ x, entryCount owner target M x y = (((range M).filter fun j => target j = y).card : ℝ) := by
  unfold entryCount
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : target j = y <;> simp [h]

/-- The degree in the entry graph: `deg x` is the number of entries owned by `x` plus the number
of entries pointing at `x`.  An entry from `x` to itself is counted twice. -/
lemma sum_entryWeight (x : V) :
    ∑ y, entryWeight owner target M x y =
      (((range M).filter fun j => owner j = x).card : ℝ) +
        (((range M).filter fun j => target j = x).card : ℝ) := by
  unfold entryWeight
  rw [Finset.sum_add_distrib, sum_entryCount_target, sum_entryCount_owner]

variable {owner M}

/-- The symmetric graph of the entries `j < M`.  Every node owns `ℓ ≥ 1` of them. -/
noncomputable def entryGraph {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (owns : ∀ x, ((range M).filter fun j => owner j = x).card = ℓ) : WeightedGraph V where
  w := entryWeight owner target M
  symm x y := by unfold entryWeight; ring
  nonneg x y := by unfold entryWeight entryCount; positivity
  deg_pos x := by
    rw [sum_entryWeight, owns x]
    have : (0 : ℝ) ≤ (((range M).filter fun j => target j = x).card : ℝ) := by positivity
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith

/-! ### From a cut bound on small sets to conductance -/

namespace WeightedGraph

variable (G : WeightedGraph V)

/-- The weight leaving a set equals the weight leaving its complement. -/
lemma cut_compl (S : Finset V) : G.cut S = G.cut Sᶜ := by
  rw [cut, cut, compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => G.symm _ _))

/-- The weight leaving a set is at most its volume. -/
lemma cut_le_volOf (S : Finset V) : G.cut S ≤ G.volOf S := by
  refine Finset.sum_le_sum (fun x _ => ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun y _ _ => G.nonneg x y)

end WeightedGraph

/-- **Conductance from small sets.**  If every set `S` with `2 |S| ≤ N` has `cut S ≥ γ |S|` and
all degrees are at most `dmax`, then `G` has conductance at least `γ / dmax`. -/
theorem hasConductance_of_cut_card [Nonempty V] (G : WeightedGraph V) {γ dmax : ℝ} (hγ : 0 < γ)
    (hdeg : ∀ x, G.deg x ≤ dmax)
    (hcut : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      γ * S.card ≤ G.cut S) :
    G.HasConductance (γ / dmax) := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hd : 0 < dmax := lt_of_lt_of_le (G.deg_pos' x₀) (hdeg x₀)
  -- on a small set the volume is at most `dmax * |T|`
  have hsmall : ∀ T : Finset V, 0 < T.card → 2 * T.card ≤ Fintype.card V →
      γ / dmax * G.volOf T ≤ G.cut T := by
    intro T hT hT2
    have hvol : G.volOf T ≤ dmax * T.card := by
      have := Finset.sum_le_card_nsmul T G.deg dmax (fun x _ => hdeg x)
      rwa [nsmul_eq_mul, mul_comm] at this
    calc γ / dmax * G.volOf T ≤ γ / dmax * (dmax * T.card) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = γ * T.card := by field_simp
      _ ≤ G.cut T := hcut T hT hT2
  refine ⟨by positivity, fun S hpos hS => ?_⟩
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [WeightedGraph.volOf, h] at hpos
  by_cases hsz : 2 * S.card ≤ Fintype.card V
  · exact hsmall S hne.card_pos hsz
  · -- the complement is small, has at least half of the volume, and the same cut
    have hcard : Sᶜ.card = Fintype.card V - S.card := by rw [Finset.card_compl]
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hc2 : 2 * Sᶜ.card ≤ Fintype.card V := by omega
    have hcne : Sᶜ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
      rw [h, G.volOf_univ] at hS hpos
      linarith
    have hvol := G.volOf_compl S
    have hmono : G.volOf S ≤ G.volOf Sᶜ := by linarith
    calc γ / dmax * G.volOf S ≤ γ / dmax * G.volOf Sᶜ :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ G.cut Sᶜ := hsmall Sᶜ hcne.card_pos hc2
      _ = G.cut S := (G.cut_compl S).symm

/-- In the conditions of `hasConductance_of_cut_card`, with at least two nodes,
`γ ≤ dmax`, so the conductance `γ / dmax` is at most `1`. -/
lemma div_le_one_of_cut_card (G : WeightedGraph V) {γ dmax : ℝ} (hN : 2 ≤ Fintype.card V)
    (hdeg : ∀ x, G.deg x ≤ dmax)
    (hcut : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      γ * S.card ≤ G.cut S) : γ / dmax ≤ 1 := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x₀⟩ := this
  have hd : 0 < dmax := lt_of_lt_of_le (G.deg_pos' x₀) (hdeg x₀)
  have h1 := hcut {x₀} (by simp) (by simpa using hN)
  have h2 := G.cut_le_volOf {x₀}
  have h3 : G.volOf {x₀} = G.deg x₀ := by simp [WeightedGraph.volOf]
  rw [div_le_one hd]
  simp at h1
  linarith [hdeg x₀]

/-! ### The entry graph -/

variable {ℓ : ℕ}

/-- Every entry from `S` to outside `S` adds at least `1` to the cut of `S`. -/
lemma leaving_le_cut (hℓ : 1 ≤ ℓ)
    (owns : ∀ x, ((range M).filter fun j => owner j = x).card = ℓ) (S : Finset V) :
    (((range M).filter fun j => owner j ∈ S ∧ target j ∉ S).card : ℝ) ≤
      (entryGraph target hℓ owns).cut S := by
  have hcount : (((range M).filter fun j => owner j ∈ S ∧ target j ∉ S).card : ℝ) =
      ∑ x ∈ S, ∑ y ∈ Sᶜ, entryCount owner target M x y := by
    unfold entryCount
    simp only [Finset.card_filter]
    push_cast
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : ∀ x y : V, (if owner j = x ∧ target j = y then (1 : ℝ) else 0) =
        (if owner j = x then (if target j = y then 1 else 0) else 0) := by
      intro x y
      by_cases h : owner j = x <;> simp [h]
    simp_rw [this]
    by_cases h1 : owner j ∈ S <;> by_cases h2 : target j ∈ S <;> simp [h1, h2]
  rw [hcount]
  refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
  show _ ≤ entryWeight owner target M x y
  unfold entryWeight entryCount
  have : (0 : ℝ) ≤ (((range M).filter fun j => owner j = y ∧ target j = x).card : ℝ) := by
    positivity
  unfold entryCount at *
  linarith

/-- **Bridge lemma.**  Every node owns `ℓ ≥ 1` entries (`owns`), every degree in the entry graph
is at most `dmax`, and for every non-empty `S` with `2 |S| ≤ N` at least `γ |S|` entries leave `S`.
Then the entry graph has conductance at least `γ / dmax`, and `γ / dmax ≤ 1` when `N ≥ 2`.

The degree is `deg x = (entries owned by x) + (entries pointing at x)`, where a self-entry is
counted twice; in particular `deg x ≥ ℓ`. -/
theorem entryGraph_hasConductance [Nonempty V] (hℓ : 1 ≤ ℓ)
    (owns : ∀ x, ((range M).filter fun j => owner j = x).card = ℓ)
    {γ dmax : ℝ} (hγ : 0 < γ) (hdeg : ∀ x, (entryGraph target hℓ owns).deg x ≤ dmax)
    (hexp : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      γ * S.card ≤ (((range M).filter fun j => owner j ∈ S ∧ target j ∉ S).card : ℝ)) :
    (entryGraph target hℓ owns).HasConductance (γ / dmax) := by
  refine hasConductance_of_cut_card _ hγ hdeg (fun S hS hS2 => ?_)
  exact (hexp S hS hS2).trans (leaving_le_cut target hℓ owns S)

/-- The conductance `γ / dmax` is at most `1` as soon as there are at least two nodes. -/
lemma entryGraph_conductance_le_one (hN : 2 ≤ Fintype.card V) (hℓ : 1 ≤ ℓ)
    (owns : ∀ x, ((range M).filter fun j => owner j = x).card = ℓ)
    {γ dmax : ℝ} (hdeg : ∀ x, (entryGraph target hℓ owns).deg x ≤ dmax)
    (hexp : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      γ * S.card ≤ (((range M).filter fun j => owner j ∈ S ∧ target j ∉ S).card : ℝ)) :
    γ / dmax ≤ 1 :=
  div_le_one_of_cut_card _ hN hdeg
    (fun S hS hS2 => (hexp S hS hS2).trans (leaving_le_cut target hℓ owns S))

/-- **Mixing of the lazy walk on the entry graph.**  With `γ = β ℓ / 2` and conductance
`Φ = β ℓ / (2 dmax)`, the total variation distance to stationarity is at most `ε` after
`t ≥ 8 / Φ² * log (1 / (ε √(π x)))` steps. -/
theorem entryGraph_tv_le (hN : 2 ≤ Fintype.card V) (hℓ : 1 ≤ ℓ)
    (owns : ∀ x, ((range M).filter fun j => owner j = x).card = ℓ)
    {β dmax : ℝ} (hβ : 0 < β)
    (hdeg : ∀ x, (entryGraph target hℓ owns).deg x ≤ dmax)
    (hexp : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      β / 2 * ℓ * S.card ≤
        (((range M).filter fun j => owner j ∈ S ∧ target j ∉ S).card : ℝ))
    (x : V) {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (ht : 8 / (β * ℓ / (2 * dmax)) ^ 2 *
      Real.log (1 / (ε * Real.sqrt ((entryGraph target hℓ owns).stationary x))) ≤ t) :
    (1 / 2) * ∑ y, |((entryGraph target hℓ owns).lazyMatrix ^ t) x y -
      (entryGraph target hℓ owns).stationary y| ≤ ε := by
  have : Nonempty V := ⟨x⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hγ : 0 < β * ℓ / 2 := by positivity
  have hexp' : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      β * ℓ / 2 * S.card ≤
        (((range M).filter fun j => owner j ∈ S ∧ target j ∉ S).card : ℝ) := by
    intro S h1 h2
    have := hexp S h1 h2
    linarith
  have hΦ := entryGraph_hasConductance target hℓ owns hγ hdeg hexp'
  have hΦ1 := entryGraph_conductance_le_one target hN hℓ owns hdeg hexp'
  have hΦeq : β * ℓ / 2 / dmax = β * ℓ / (2 * dmax) := by rw [div_div]
  rw [hΦeq] at hΦ hΦ1
  exact (entryGraph target hℓ owns).lazy_walk_tv_le hΦ hΦ1 x hε t ht

end MeshBricks
