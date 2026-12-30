import Mathlib
import MeshProtocol.Bricks.Azuma
import MeshProtocol.Bricks.Expansion

/-!
# Expansion by a union bound, when entries may be dead

Same as `Expansion.lean`, but an entry `E j ω : Option V` may be dead (`none`).  An entry
"leaves `S`" only if it is alive and its target is outside `S`.  If every entry owned by a node of
`S` is alive and leaving `S` with conditional chance at least `β`, then with high probability every
such `S` has at least `(β/2) ℓ |S|` alive leaving entries.

The proof is the one of `Expansion.lean`; only the indicator of "stays" changes (a dead entry
counts as staying).  Hoeffding with inactive steps, the binomial arithmetic and the owner counting
are reused from there.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

namespace MeshBricks

namespace Alive

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {V : Type*} [Fintype V] [DecidableEq V]

/-- Entry `j` is alive and its target lies outside `S`. -/
def Out (E : ℕ → Ω → Option V) (S : Finset V) (j : ℕ) (ω : Ω) : Prop :=
  ∃ y, E j ω = some y ∧ y ∉ S

open Classical in
/-- The indicator of `Out`. -/
noncomputable def outInd (E : ℕ → Ω → Option V) (S : Finset V) (j : ℕ) (ω : Ω) : ℝ :=
  if Out E S j ω then 1 else 0

open Classical in
/-- The number of entries owned by `S` that are alive and land outside `S`. -/
noncomputable def leaving (owner : ℕ → V) (E : ℕ → Ω → Option V) (M : ℕ) (S : Finset V)
    (ω : Ω) : ℕ :=
  ((range M).filter fun j => owner j ∈ S ∧ Out E S j ω).card

open Classical in
/-- The indicator that entry `j` is owned by `S` and does not leave it (it stays or is dead). -/
noncomputable def stays (owner : ℕ → V) (E : ℕ → Ω → Option V) (M : ℕ) (S : Finset V) (j : ℕ)
    (ω : Ω) : ℝ :=
  if j ∈ ownedBy owner M S then (if Out E S j ω then 0 else 1) else 0

/-- The entries `E j` (`j < M`, possibly dead), with owners `owner j`, each node owning `ℓ` of
them.  `ℱ j` is everything before entry `j`.  Hypothesis `leaves`: for every `S` with
`2 |S| ≤ |V|`, an entry owned by `S` is alive and outside `S` with conditional chance at least
`β`.  `adapted` says each event `E j = some y` is known right after entry `j`. -/
structure ExpandingEntries (μ : Measure Ω) (ℱ : Filtration ℕ m0) (owner : ℕ → V)
    (E : ℕ → Ω → Option V) (M ℓ : ℕ) (β : ℝ) : Prop where
  owns : ∀ x, ((range M).filter (owner · = x)).card = ℓ
  adapted : ∀ j y, MeasurableSet[ℱ (j + 1)] {ω | E j ω = some y}
  beta_pos : 0 < β
  beta_le_one : β ≤ 1
  leaves : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → ∀ j < M, owner j ∈ S →
    (fun _ => β) ≤ᵐ[μ] μ[outInd E S j | ℱ j]

variable {μ : Measure Ω} {ℱ : Filtration ℕ m0} {owner : ℕ → V} {E : ℕ → Ω → Option V}
  {M ℓ : ℕ} {β : ℝ}

omit [Fintype V] in
lemma stays_eq_zero (S : Finset V) {j : ℕ} (hj : j ∉ ownedBy owner M S) (ω : Ω) :
    stays owner E M S j ω = 0 := by
  simp [stays, hj]

omit [Fintype V] in
/-- Entries owned by `S` either stay (or are dead) or leave. -/
lemma sum_stays_add_leaving (S : Finset V) (ω : Ω) :
    ∑ j ∈ range M, stays owner E M S j ω + leaving owner E M S ω
      = (ownedBy owner M S).card := by
  classical
  have h1 : ∑ j ∈ range M, stays owner E M S j ω
      = (((range M).filter fun j => owner j ∈ S ∧ ¬ Out E S j ω).card : ℝ) := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    by_cases ho : owner j ∈ S <;> by_cases he : Out E S j ω <;>
      simp [stays, ownedBy, hj, ho, he]
  have h2 : ((range M).filter fun j => owner j ∈ S ∧ ¬ Out E S j ω).card
      + ((range M).filter fun j => owner j ∈ S ∧ Out E S j ω).card
      = (ownedBy owner M S).card := by
    rw [ownedBy, ← card_filter_add_card_filter_not (s := (range M).filter
      fun j => owner j ∈ S) (fun j => Out E S j ω)]
    simp only [filter_filter]
    omega
  rw [h1, leaving]
  exact_mod_cast h2

/-- The event `Out E S j` is known right after entry `j`. -/
lemma ExpandingEntries.measurableSet_out (h : ExpandingEntries μ ℱ owner E M ℓ β)
    (S : Finset V) (j : ℕ) : MeasurableSet[ℱ (j + 1)] {ω | Out E S j ω} := by
  have : {ω | Out E S j ω} = ⋃ y ∈ (Sᶜ : Finset V), {ω | E j ω = some y} := by
    ext ω
    simp only [Out, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_compl]
    constructor
    · rintro ⟨y, hy, hS⟩; exact ⟨y, hS, hy⟩
    · rintro ⟨y, hS, hy⟩; exact ⟨y, hy, hS⟩
  rw [this]
  exact Finset.measurableSet_biUnion _ fun y _ => h.adapted j y

/-- For a fixed `S`, the indicators `stays` have conditional mean at most `1 - β`. -/
lemma ExpandingEntries.boundedMean_stays [IsProbabilityMeasure μ]
    (h : ExpandingEntries μ ℱ owner E M ℓ β) {S : Finset V}
    (hS : 2 * S.card ≤ Fintype.card V) :
    BoundedMean μ ℱ (stays owner E M S) (1 - β) := by
  classical
  have hmeas : ∀ j, Measurable[ℱ (j + 1)] (outInd E S j) := by
    intro j
    exact Measurable.ite (h.measurableSet_out S j) measurable_const measurable_const
  have hmeas' : ∀ j, Measurable[ℱ (j + 1)] (stays owner E M S j) := by
    intro j
    unfold stays
    split_ifs
    · have : (fun ω => if Out E S j ω then (0 : ℝ) else 1) = fun ω => 1 - outInd E S j ω := by
        ext ω
        by_cases he : Out E S j ω <;> simp [outInd, he]
      simp only [this]
      exact measurable_const.sub (hmeas j)
    · exact measurable_const
  refine ⟨fun j => (hmeas' j).stronglyMeasurable, ?_, ?_⟩
  · intro j ω
    unfold stays
    split_ifs <;> simp
  · intro j
    by_cases hj : j ∈ ownedBy owner M S
    · have hjM : j < M := mem_range.1 (mem_filter.1 hj).1
      have hjS : owner j ∈ S := (mem_filter.1 hj).2
      have hmeasY : Measurable (outInd E S j) :=
        (hmeas j).mono (ℱ.le (j + 1)) le_rfl
      have hYi : Integrable (outInd E S j) μ :=
        integrable_of_bounded hmeasY (C := 1) fun ω => by
          unfold outInd; split_ifs <;> simp
      have hsub : stays owner E M S j = (fun _ => (1 : ℝ)) - outInd E S j := by
        ext ω
        by_cases he : Out E S j ω <;> simp [stays, hj, he, outInd]
      have hce := condExp_sub (m := ℱ j) (integrable_const (1 : ℝ)) hYi
      rw [hsub]
      filter_upwards [hce, h.leaves S hS j hjM hjS] with ω h1 h2
      rw [h1]
      simp only [Pi.sub_apply]
      rw [condExp_const (ℱ.le j) (1 : ℝ)]
      linarith
    · have : stays owner E M S j = fun _ => 0 := by
        ext ω; exact stays_eq_zero S hj ω
      have h0 : μ[(0 : Ω → ℝ) | ℱ j] = 0 := condExp_zero
      rw [this, show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, h0]
      filter_upwards with ω
      simp [h.beta_le_one]

/-- **One set.**  For a fixed `S` with `2 |S| ≤ |V|`, the chance that fewer than `(β/2) ℓ |S|`
alive entries leave `S` is at most `exp (-|S| ℓ β² / 2)`. -/
theorem ExpandingEntries.tail_leaving [IsProbabilityMeasure μ]
    (h : ExpandingEntries μ ℱ owner E M ℓ β) {S : Finset V}
    (hS : 2 * S.card ≤ Fintype.card V) :
    μ.real {ω | (leaving owner E M S ω : ℝ) < β / 2 * ℓ * S.card}
      ≤ exp (-(S.card * ℓ * β ^ 2 / 2)) := by
  have hbm := h.boundedMean_stays hS
  have hcard : (ownedBy owner M S).card = S.card * ℓ := card_ownedBy h.owns S
  have hfilter : (range M).filter (· ∈ ownedBy owner M S) = ownedBy owner M S := by
    ext j
    simp [ownedBy]
  have hk := hbm.tail_hoeffding_sparse (by linarith [h.beta_le_one]) (by linarith [h.beta_pos])
    (A := ownedBy owner M S) (fun j hj ω => stays_eq_zero S hj ω) M
    (a := S.card * ℓ * β / 2) (by have := h.beta_pos; positivity)
  rw [hfilter, hcard] at hk
  refine (measureReal_mono ?_).trans (hk.trans_eq ?_)
  · intro ω hω
    have hsum := sum_stays_add_leaving (M := M) (owner := owner) (E := E) S ω
    rw [hcard] at hsum
    push_cast at hsum
    simp only [Set.mem_ofPred_eq] at hω ⊢
    push_cast
    nlinarith
  · congr 1
    rcases Nat.eq_zero_or_pos (S.card * ℓ) with h0 | h0
    · rw [h0]; simp at h0 ⊢; rcases h0 with h0 | h0 <;> simp [h0]
    · have : (0 : ℝ) < S.card * ℓ := by exact_mod_cast h0
      push_cast
      field_simp

/-- **Union bound.**  The chance that some nonempty `S` with `2 |S| ≤ |V|` has fewer than
`(β/2) ℓ |S|` alive leaving entries is at most `Σ_{s=1}^{|V|/2} (|V| choose s) exp (-s ℓ β² / 2)`. -/
theorem ExpandingEntries.expansion [IsProbabilityMeasure μ]
    (h : ExpandingEntries μ ℱ owner E M ℓ β) :
    μ.real {ω | ∃ S : Finset V, 0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧
        (leaving owner E M S ω : ℝ) < β / 2 * ℓ * S.card}
      ≤ ∑ s ∈ Icc 1 (Fintype.card V / 2),
          (Fintype.card V).choose s * exp (-(s * ℓ * β ^ 2 / 2)) := by
  have hsub : {ω | ∃ S : Finset V, 0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧
        (leaving owner E M S ω : ℝ) < β / 2 * ℓ * S.card}
      ⊆ ⋃ s ∈ Icc 1 (Fintype.card V / 2), ⋃ S ∈ powersetCard s (univ : Finset V),
          {ω | (leaving owner E M S ω : ℝ) < β / 2 * ℓ * S.card} := by
    rintro ω ⟨S, hpos, hS, hlt⟩
    simp only [Set.mem_iUnion]
    refine ⟨S.card, ?_, S, ?_, hlt⟩
    · rw [mem_Icc]
      exact ⟨hpos, Nat.le_div_iff_mul_le (by norm_num) |>.2 (by omega)⟩
    · simp
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _ |>.trans ?_)
  refine sum_le_sum fun s hs => ?_
  have hs2 : 2 * s ≤ Fintype.card V := by
    have := (mem_Icc.1 hs).2
    exact (Nat.le_div_iff_mul_le (by norm_num)).1 this |> fun h => by omega
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc ∑ S ∈ powersetCard s (univ : Finset V),
        μ.real {ω | (leaving owner E M S ω : ℝ) < β / 2 * ℓ * S.card}
      ≤ ∑ S ∈ powersetCard s (univ : Finset V), exp (-(s * ℓ * β ^ 2 / 2)) := by
        refine sum_le_sum fun S hS => ?_
        have hcard : S.card = s := (mem_powersetCard.1 hS).2
        rw [← hcard]
        exact h.tail_leaving (by omega)
    _ = (Fintype.card V).choose s * exp (-(s * ℓ * β ^ 2 / 2)) := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

/-- **With high probability every `S` expands.**  If `ln |V| + ln (2/δ) ≤ ℓ β² / 2`, then
with probability at least `1 - δ` every nonempty `S` with `2 |S| ≤ |V|` has at least
`(β/2) ℓ |S|` alive leaving entries. -/
theorem ExpandingEntries.expansion_whp [IsProbabilityMeasure μ]
    (h : ExpandingEntries μ ℱ owner E M ℓ β) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hℓ : log (Fintype.card V) + log (2 / δ) ≤ ℓ * β ^ 2 / 2) :
    1 - δ ≤ μ.real {ω | ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
        β / 2 * ℓ * S.card ≤ (leaving owner E M S ω : ℝ)} := by
  set bad := {ω | ∃ S : Finset V, 0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧
        (leaving owner E M S ω : ℝ) < β / 2 * ℓ * S.card} with hbad
  have hcompl : {ω | ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
        β / 2 * ℓ * S.card ≤ (leaving owner E M S ω : ℝ)} = badᶜ := by
    ext ω
    simp only [hbad, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_and, not_lt]
  have hN : (Fintype.card V : ℝ) * exp (-(ℓ * β ^ 2 / 2)) ≤ δ / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
    · rw [h0]; simp; linarith
    · have hNpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast h0
      have h2 : (Fintype.card V : ℝ) * (2 / δ) ≤ exp (ℓ * β ^ 2 / 2) := by
        calc (Fintype.card V : ℝ) * (2 / δ)
            = exp (log (Fintype.card V) + log (2 / δ)) := by
              rw [exp_add, exp_log hNpos, exp_log (by positivity)]
          _ ≤ _ := exp_le_exp.2 hℓ
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      rw [mul_div_assoc', div_le_iff₀ hδ0] at h2
      linarith
  have hsum := sum_choose_exp_le (N := Fintype.card V) (c := ℓ * β ^ 2 / 2) hδ0 hδ1 hN
  have hbound : μ.real bad ≤ δ := by
    refine h.expansion.trans (le_trans (le_of_eq ?_) hsum)
    refine sum_congr rfl fun s _ => ?_
    ring_nf
  have hone : 1 ≤ μ.real bad + μ.real badᶜ := by
    have := measureReal_union_le (μ := μ) bad badᶜ
    rw [Set.union_compl_self] at this
    simpa using this
  rw [hcompl]
  linarith

end Alive

end MeshBricks
