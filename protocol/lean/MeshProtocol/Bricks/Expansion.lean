import Mathlib
import MeshProtocol.Bricks.Azuma

/-!
# Expansion by a union bound

`V` is a finite set of `N` nodes.  Every node owns `ℓ` random "entries", each an element of `V`.
Suppose that for every set `S` with `2 |S| ≤ N`, every entry owned by a node of `S` lands outside
`S` with conditional chance at least `β`, whatever happened before.  Then with high probability
every such `S` has at least `(β/2) ℓ |S|` entries leaving it.

The entries are numbered `j < M` (`owner j` is the node owning entry `j`, `E j` its value) and
the filtration `ℱ j` is "everything before entry `j`".

Steps of the proof:
1. `tail_hoeffding_sparse`: Hoeffding for a sum in which only the steps of a set `A` may be
   nonzero; the exponent counts the steps of `A` only.
2. `ExpandingEntries.tail_leaving`: for one fixed `S` the entries owned by `S` are the active steps.
3. `ExpandingEntries.expansion`: union bound over all `S`.
4. `ExpandingEntries.expansion_whp`: the arithmetic that makes the bound at most `δ`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

namespace MeshBricks

/-! ### Hoeffding for a sum with inactive steps -/

section Sparse

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {q : ℝ} [IsProbabilityMeasure μ]

/-- Like `BoundedMean.integral_exp_sum_le`, but the steps outside `A` are `0`, so only the steps
in `A` contribute a factor: `E[exp (t Σ_{i<m} X i)] ≤ (1 - q + q eᵗ)^(number of steps of A below m)`. -/
lemma BoundedMean.integral_exp_sum_le_sparse (h : BoundedMean μ ℱ X q) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {A : Finset ℕ} (hA : ∀ j, j ∉ A → ∀ ω, X j ω = 0) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) :
    ∫ ω, exp (t * ∑ i ∈ range m, X i ω) ∂μ ≤
      (1 - q + q * exp t) ^ ((range m).filter (· ∈ A)).card := by
  have hc : 0 ≤ 1 - q + q * exp t := by nlinarith [exp_pos t]
  induction m with
  | zero => simp
  | succ n ih =>
    set Z : Ω → ℝ := fun ω => exp (t * ∑ i ∈ range n, X i ω) with hZ
    set W : Ω → ℝ := fun ω => exp (t * X n ω) with hW
    have hZm : StronglyMeasurable[ℱ n] Z :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
        (h.sum_adapted n)
    have hZi : Integrable Z μ := h.integrable_exp_sum t n
    have hprod : (fun ω => exp (t * ∑ i ∈ range (n + 1), X i ω)) = Z * W := by
      ext ω
      simp [hZ, hW, sum_range_succ, mul_add, exp_add]
    by_cases hn : n ∈ A
    · have hcount : ((range (n + 1)).filter (· ∈ A)).card
          = ((range n).filter (· ∈ A)).card + 1 := by
        rw [range_add_one, filter_insert]
        simp [hn]
      rw [hcount, pow_succ]
      have hWm : Measurable W :=
        (((h.adapted n).mono (ℱ.le (n + 1))).measurable.const_mul t).exp
      have hWi : Integrable W μ := integrable_of_bounded hWm (C := exp t) fun ω => by
        rw [abs_of_pos (exp_pos _), exp_le_exp]
        nlinarith [(h.mem_Icc n ω).1, (h.mem_Icc n ω).2]
      have hZWi : Integrable (Z * W) μ := hprod ▸ h.integrable_exp_sum t (n + 1)
      have hW_le := condExp_exp_le (ℱ.le n) ((h.adapted n).mono (ℱ.le (n + 1))).measurable
        (h.mem_Icc n) (h.condExp_le n) ht
      have hpull := condExp_mul_of_stronglyMeasurable_left hZm hZWi hWi
      rw [hprod, ← integral_condExp (ℱ.le n) (f := Z * W), integral_congr_ae hpull]
      calc ∫ ω, (Z * μ[W | ℱ n]) ω ∂μ
          ≤ ∫ ω, Z ω * (1 - q + q * exp t) ∂μ := by
            refine integral_mono_ae ?_ (hZi.mul_const _) ?_
            · exact integrable_condExp.congr hpull
            · filter_upwards [hW_le] with ω hω
              exact mul_le_mul_of_nonneg_left hω (exp_pos _).le
        _ = (∫ ω, Z ω ∂μ) * (1 - q + q * exp t) := integral_mul_const _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hc
    · have hcount : ((range (n + 1)).filter (· ∈ A)).card = ((range n).filter (· ∈ A)).card := by
        rw [range_add_one, filter_insert]
        simp [hn]
      rw [hcount]
      have hW1 : W = fun _ => 1 := by
        ext ω
        simp [hW, hA n hn ω]
      have : Z * W = Z := by rw [hW1]; ext ω; simp
      rw [hprod, this]
      exact ih

/-- Chernoff bound with a free parameter, counting only the steps of `A`. -/
lemma BoundedMean.tail_exp_sparse (h : BoundedMean μ ℱ X q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {A : Finset ℕ} (hA : ∀ j, j ∉ A → ∀ ω, X j ω = 0) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (ε : ℝ) :
    μ.real {ω | ε ≤ ∑ i ∈ range m, X i ω} ≤
      exp (-t * ε) * (1 - q + q * exp t) ^ ((range m).filter (· ∈ A)).card :=
  calc μ.real {ω | ε ≤ ∑ i ∈ range m, X i ω}
      ≤ exp (-t * ε) * mgf (fun ω => ∑ i ∈ range m, X i ω) μ t :=
        measure_ge_le_exp_mul_mgf ε ht (h.integrable_exp_sum t m)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.integral_exp_sum_le_sparse hq0 hq1 hA ht m)
        (exp_pos _).le

/-- **Hoeffding bound with inactive steps.**  If the steps outside `A` vanish, then with
`n = |A ∩ [0,m)|` active steps, `P(Σ_{i<m} X i ≥ n q + a) ≤ exp (-2 a² / n)` for `a ≥ 0`. -/
theorem BoundedMean.tail_hoeffding_sparse (h : BoundedMean μ ℱ X q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {A : Finset ℕ} (hA : ∀ j, j ∉ A → ∀ ω, X j ω = 0) (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | (((range m).filter (· ∈ A)).card : ℝ) * q + a ≤ ∑ i ∈ range m, X i ω}
      ≤ exp (-2 * a ^ 2 / (((range m).filter (· ∈ A)).card : ℝ)) := by
  set n : ℕ := ((range m).filter (· ∈ A)).card with hn_def
  rcases n.eq_zero_or_pos with hn | hn
  · rw [hn]
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the best parameter is `t = 4 a / n`
  set t : ℝ := 4 * a / n with ht_def
  have ht : 0 ≤ t := by positivity
  calc μ.real {ω | n * q + a ≤ ∑ i ∈ range m, X i ω}
      ≤ exp (-t * (n * q + a)) * (1 - q + q * exp t) ^ n :=
        h.tail_exp_sparse hq0 hq1 hA ht m _
    _ ≤ exp (-t * (n * q + a)) * (exp (t * q + t ^ 2 / 8)) ^ n := by
        gcongr
        exact bernoulli_mgf_le hq0 hq1 ht
    _ = exp (-2 * a ^ 2 / n) := by
        rw [← exp_natCast_mul, ← exp_add]
        congr 1
        rw [ht_def]
        field_simp
        ring

end Sparse

/-! ### The entries and the union bound -/

section Expansion

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {V : Type*} [Fintype V] [DecidableEq V]
  [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The entries `E j` (`j < M`), with owners `owner j`, each node owning `ℓ` of them.
`ℱ j` is everything before entry `j`; `E j` is known right after it.  Hypothesis `leaves`:
for every `S` with `2 |S| ≤ |V|`, an entry owned by `S` lands outside `S` with conditional
chance at least `β`. -/
structure ExpandingEntries (μ : Measure Ω) (ℱ : Filtration ℕ m0) (owner : ℕ → V)
    (E : ℕ → Ω → V) (M ℓ : ℕ) (β : ℝ) : Prop where
  owns : ∀ x, ((range M).filter (owner · = x)).card = ℓ
  adapted : ∀ j, Measurable[ℱ (j + 1)] (E j)
  beta_pos : 0 < β
  beta_le_one : β ≤ 1
  leaves : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → ∀ j < M, owner j ∈ S →
    (fun _ => β) ≤ᵐ[μ] μ[fun ω => if E j ω ∈ S then (0 : ℝ) else 1 | ℱ j]

variable {μ : Measure Ω} {ℱ : Filtration ℕ m0} {owner : ℕ → V} {E : ℕ → Ω → V} {M ℓ : ℕ}
  {β : ℝ}

/-- The arithmetic: if `N e^{-c} ≤ δ/2` with `δ ≤ 1`, then
`Σ_{s=1}^{N/2} (N choose s) e^{-s c} ≤ δ` (bound `(N choose s) ≤ Nˢ`, then a geometric sum). -/
lemma sum_choose_exp_le {N : ℕ} {c δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : N * exp (-c) ≤ δ / 2) :
    ∑ s ∈ Icc 1 (N / 2), (N.choose s : ℝ) * exp (-(s * c)) ≤ δ := by
  set r : ℝ := N * exp (-c) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by linarith
  have hterm : ∀ s ∈ Icc 1 (N / 2), (N.choose s : ℝ) * exp (-(s * c)) ≤ r ^ s := by
    intro s _
    have h1 : (N.choose s : ℝ) ≤ (N : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow N s
    have h2 : exp (-(s * c)) = exp (-c) ^ s := by
      rw [← exp_natCast_mul]; ring_nf
    rw [h2, hr, mul_pow]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc ∑ s ∈ Icc 1 (N / 2), (N.choose s : ℝ) * exp (-(s * c))
      ≤ ∑ s ∈ Icc 1 (N / 2), r ^ s := sum_le_sum hterm
    _ = ∑ s ∈ Ico 1 (N / 2 + 1), r ^ s := by congr 1
    _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
    _ ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith

/-- The number of entries owned by `S` that land outside `S`. -/
def leaving (owner : ℕ → V) (E : ℕ → Ω → V) (M : ℕ) (S : Finset V) (ω : Ω) : ℕ :=
  ((range M).filter fun j => owner j ∈ S ∧ E j ω ∉ S).card

/-- The entries owned by `S`. -/
def ownedBy (owner : ℕ → V) (M : ℕ) (S : Finset V) : Finset ℕ :=
  (range M).filter fun j => owner j ∈ S

/-- The indicator that entry `j` is owned by `S` and lands inside `S`. -/
def stays (owner : ℕ → V) (E : ℕ → Ω → V) (M : ℕ) (S : Finset V) (j : ℕ) (ω : Ω) : ℝ :=
  if j ∈ ownedBy owner M S then (if E j ω ∈ S then 1 else 0) else 0

omit [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
lemma card_ownedBy (h : ∀ x, ((range M).filter (owner · = x)).card = ℓ) (S : Finset V) :
    (ownedBy owner M S).card = S.card * ℓ := by
  have hmaps : Set.MapsTo owner (ownedBy owner M S) S := fun j hj => (mem_filter.1 hj).2
  rw [card_eq_sum_card_fiberwise hmaps]
  have : ∀ x ∈ S, ((ownedBy owner M S).filter (owner · = x)).card = ℓ := by
    intro x hx
    rw [← h x]
    congr 1
    ext j
    simp only [ownedBy, mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hx⟩, h3⟩
  rw [sum_congr rfl this]
  simp

omit [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- Entries owned by `S` either stay in `S` or leave it. -/
lemma sum_stays_add_leaving (S : Finset V) (ω : Ω) :
    ∑ j ∈ range M, stays owner E M S j ω + leaving owner E M S ω
      = (ownedBy owner M S).card := by
  have h1 : ∑ j ∈ range M, stays owner E M S j ω
      = (((range M).filter fun j => owner j ∈ S ∧ E j ω ∈ S).card : ℝ) := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    by_cases ho : owner j ∈ S <;> by_cases he : E j ω ∈ S <;>
      simp [stays, ownedBy, hj, ho, he]
  have h2 : ((range M).filter fun j => owner j ∈ S ∧ E j ω ∈ S).card
      + ((range M).filter fun j => owner j ∈ S ∧ E j ω ∉ S).card
      = (ownedBy owner M S).card := by
    rw [ownedBy, ← card_filter_add_card_filter_not (s := (range M).filter
      fun j => owner j ∈ S) (fun j => E j ω ∈ S)]
    simp only [filter_filter]
  rw [h1, leaving]
  exact_mod_cast h2

omit [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
lemma stays_eq_zero (S : Finset V) {j : ℕ} (hj : j ∉ ownedBy owner M S) (ω : Ω) :
    stays owner E M S j ω = 0 := by
  simp [stays, hj]

/-- For a fixed `S`, the indicators `stays` have conditional mean at most `1 - β`. -/
lemma ExpandingEntries.boundedMean_stays [IsProbabilityMeasure μ]
    (h : ExpandingEntries μ ℱ owner E M ℓ β) {S : Finset V}
    (hS : 2 * S.card ≤ Fintype.card V) :
    BoundedMean μ ℱ (stays owner E M S) (1 - β) := by
  have hmeas : ∀ j, Measurable[ℱ (j + 1)] fun ω => if E j ω ∈ S then (1 : ℝ) else 0 := by
    intro j
    exact Measurable.ite ((h.adapted j) (S.measurableSet)) measurable_const measurable_const
  have hmeas' : ∀ j, Measurable[ℱ (j + 1)] (stays owner E M S j) := by
    intro j
    unfold stays
    split_ifs
    · exact hmeas j
    · exact measurable_const
  refine ⟨fun j => (hmeas' j).stronglyMeasurable, ?_, ?_⟩
  · intro j ω
    unfold stays
    split_ifs <;> simp
  · intro j
    by_cases hj : j ∈ ownedBy owner M S
    · have hjM : j < M := mem_range.1 (mem_filter.1 hj).1
      have hjS : owner j ∈ S := (mem_filter.1 hj).2
      have hmeasY : Measurable fun ω => if E j ω ∈ S then (0 : ℝ) else 1 :=
        Measurable.ite (((h.adapted j).mono (ℱ.le (j + 1)) le_rfl) S.measurableSet)
          measurable_const measurable_const
      have hYi : Integrable (fun ω => if E j ω ∈ S then (0 : ℝ) else 1) μ :=
        integrable_of_bounded hmeasY (C := 1) fun ω => by split_ifs <;> simp
      have hsub : stays owner E M S j
          = (fun _ => (1 : ℝ)) - fun ω => if E j ω ∈ S then (0 : ℝ) else 1 := by
        ext ω
        by_cases he : E j ω ∈ S <;> simp [stays, hj, he]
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
entries leave `S` is at most `exp (-|S| ℓ β² / 2)`. -/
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
`(β/2) ℓ |S|` entries leaving it is at most `Σ_{s=1}^{|V|/2} (|V| choose s) exp (-s ℓ β² / 2)`. -/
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
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _ |>.trans ?_)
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
`(β/2) ℓ |S|` entries leaving it. -/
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

end Expansion

end MeshBricks
