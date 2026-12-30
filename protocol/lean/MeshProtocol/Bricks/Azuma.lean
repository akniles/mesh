import Mathlib

/-!
# Upper tail of a sum of 0/1-like variables with bounded conditional mean

Convention.  `X i` is known after step `i`, i.e. it is `ℱ (i+1)`-measurable, and `ℱ i` is
"everything before `X i`".  The hypothesis is `E[X i | ℱ i] ≤ q` almost surely, `0 ≤ X i ≤ 1`.

Main results (all for a probability measure `μ`):
* `tail_hoeffding`: `μ {n q + a ≤ Σ_{i<n} X i} ≤ exp (-2 a² / n)`.
* `tail_chernoff`: `μ {p n ≤ Σ_{i<n} X i} ≤ exp (-n (p log (p/q) + (1-p) log ((1-p)/(1-q))))`.
* `tail_shifted`: the form `s = ℓ - K`, `ℓ q ≤ s`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

namespace MeshBricks

/-! ### The Bernoulli moment generating function -/

/-- The Bernoulli(`q`) law on `ℝ`: `1` with chance `q`, `0` otherwise. -/
noncomputable def bernoulli (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1

lemma bernoulli_isProbability {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulli q) := by
  constructor
  simp only [bernoulli, add_apply, smul_apply, Measure.dirac_apply_of_mem,
    Set.mem_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp

lemma integral_bernoulli {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂bernoulli q = (1 - q) * f 0 + q * f 1 := by
  have hi : ∀ a : ℝ, ∀ c : ℝ≥0∞, c ≠ ∞ → Integrable f (c • Measure.dirac a) := by
    intro a c hc
    exact (integrable_dirac (by simp)).smul_measure hc
  rw [bernoulli, integral_add_measure (hi 0 _ (by simp)) (hi 1 _ (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal, h0, h1]

lemma bernoulli_ae_mem_Icc (q : ℝ) : ∀ᵐ x ∂bernoulli q, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  simp [bernoulli]

/-- Hoeffding's lemma for a Bernoulli variable: `1 - q + q eᵗ ≤ exp (t q + t²/8)`. -/
lemma bernoulli_mgf_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    1 - q + q * exp t ≤ exp (t * q + t ^ 2 / 8) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have := bernoulli_isProbability h0 h1
  have hmean : ∫ x, (x - q) ∂bernoulli q = 0 := by
    rw [integral_bernoulli h0 h1 (fun x => x - q)]; ring
  have key := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero
    (μ := bernoulli q) (X := fun x => x - q) (a := -q) (b := 1 - q) (t := t)
    (by fun_prop) ?_ hmean ht
  · have hm : mgf (fun x : ℝ => x - q) (bernoulli q) t = exp (-t * q) * (1 - q + q * exp t) := by
      unfold mgf
      rw [integral_bernoulli h0 h1 (fun x => exp (t * (x - q)))]
      have e1 : exp (t * (0 - q)) = exp (-t * q) := by ring_nf
      have e2 : exp (t * (1 - q)) = exp (-t * q) * exp t := by
        rw [← exp_add]; ring_nf
      rw [e1, e2]; ring
    rw [hm] at key
    have hnorm : (((‖(1 - q) - -q‖₊ : ℝ≥0) : ℝ) / 2) ^ 2 = 1 / 4 := by
      have : (1 - q) - -q = 1 := by ring
      rw [this]; simp; norm_num
    rw [hnorm] at key
    have : exp (t * q) * exp (-t * q) = 1 := by rw [← exp_add]; simp
    calc 1 - q + q * exp t = exp (t * q) * (exp (-t * q) * (1 - q + q * exp t)) := by
          rw [← mul_assoc, this, one_mul]
      _ ≤ exp (t * q) * exp (1 / 4 * t ^ 2 / 2) := by gcongr
      _ = exp (t * q + t ^ 2 / 8) := by rw [← exp_add]; ring_nf
  · filter_upwards [bernoulli_ae_mem_Icc q] with x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-! ### One step: conditional moment generating function -/

section Steps

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A bounded measurable real function is integrable. -/
lemma integrable_of_bounded {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => hC ω)

/-- Convexity of `exp`: for `x ∈ [0,1]`, `exp (t x) ≤ 1 + x (eᵗ - 1)`. -/
lemma exp_mul_le_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    exp (t * x) ≤ 1 + (exp t - 1) * x := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.2 hx.2) hx.1
    (by ring : 1 - x + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  rw [mul_comm t x]
  linarith [h, show 1 + (exp t - 1) * x = 1 - x + x * exp t by ring]

/-- If `0 ≤ X ≤ 1` and `E[X | m] ≤ q`, then `E[exp (t X) | m] ≤ 1 - q + q eᵗ` for `t ≥ 0`. -/
lemma condExp_exp_le {m : MeasurableSpace Ω} (hm : m ≤ m0) {X : Ω → ℝ} {q t : ℝ}
    (hXm : Measurable[m0] X) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond : μ[X | m] ≤ᵐ[μ] fun _ => q) (ht : 0 ≤ t) :
    μ[fun ω => exp (t * X ω) | m] ≤ᵐ[μ] fun _ => 1 - q + q * exp t := by
  have hXi : Integrable X μ := integrable_of_bounded hXm (C := 1) fun ω => by
    rw [abs_of_nonneg (hX ω).1]; exact (hX ω).2
  have hEi : Integrable (fun ω => exp (t * X ω)) μ :=
    integrable_of_bounded (by fun_prop) (C := exp t) fun ω => by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.2 (by nlinarith [(hX ω).1, (hX ω).2])
  have hUi : Integrable (fun ω => 1 + (exp t - 1) * X ω) μ :=
    (integrable_const 1).add (hXi.const_mul _)
  have hmono := condExp_mono (m := m) hEi hUi
    (Filter.Eventually.of_forall fun ω => exp_mul_le_of_mem_Icc (hX ω) t)
  have hadd : μ[fun ω => 1 + (exp t - 1) * X ω | m]
      =ᵐ[μ] μ[fun _ => (1 : ℝ) | m] + μ[fun ω => (exp t - 1) * X ω | m] :=
    condExp_add (integrable_const (1 : ℝ)) (hXi.const_mul (exp t - 1)) m
  have hsmul : μ[fun ω => (exp t - 1) * X ω | m] =ᵐ[μ] fun ω => (exp t - 1) * (μ[X | m]) ω :=
    condExp_smul (μ := μ) (exp t - 1) X m
  have hconst : μ[fun _ => (1 : ℝ) | m] = fun _ => 1 := condExp_const hm (1 : ℝ)
  filter_upwards [hmono, hadd, hsmul, hcond] with ω h1 h2 h3 h4
  simp only [Pi.add_apply, hconst] at h2
  have : (exp t - 1) * (μ[X | m]) ω ≤ (exp t - 1) * q :=
    mul_le_mul_of_nonneg_left h4 (by linarith [add_one_le_exp t])
  linarith

end Steps

/-! ### The whole sum -/

section Sum

variable {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0)
  (X : ℕ → Ω → ℝ) (q : ℝ)

/-- A process of `[0,1]`-valued variables, where `X i` is known after step `i`
(`ℱ (i+1)`-measurable) and, given everything before it (`ℱ i`), has mean at most `q`. -/
structure BoundedMean : Prop where
  adapted : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i)
  mem_Icc : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1
  condExp_le : ∀ i, μ[X i | ℱ i] ≤ᵐ[μ] fun _ => q

variable {μ ℱ X q} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The partial sum up to `n` is known at time `n`. -/
lemma BoundedMean.sum_adapted (h : BoundedMean μ ℱ X q) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω => ∑ i ∈ range n, X i ω) := by
  have := Finset.stronglyMeasurable_sum (m := ℱ n) (f := X) (range n) fun i hi =>
    (h.adapted i).mono (ℱ.mono (by simpa [Nat.succ_le_iff] using hi))
  convert this using 1
  ext ω
  simp [Finset.sum_apply]

/-- `exp (t · partial sum)` is measurable and bounded, hence integrable. -/
lemma BoundedMean.integrable_exp_sum (h : BoundedMean μ ℱ X q) (t : ℝ) (n : ℕ) :
    Integrable (fun ω => exp (t * ∑ i ∈ range n, X i ω)) μ := by
  have hm : Measurable (fun ω => ∑ i ∈ range n, X i ω) :=
    ((h.sum_adapted n).mono (ℱ.le n)).measurable
  refine integrable_of_bounded (by fun_prop) (C := exp (|t| * n)) fun ω => ?_
  rw [abs_of_pos (exp_pos _), exp_le_exp]
  have h0 : 0 ≤ ∑ i ∈ range n, X i ω := sum_nonneg fun i _ => (h.mem_Icc i ω).1
  have h1 : ∑ i ∈ range n, X i ω ≤ n := by
    simpa using sum_le_sum (s := range n) (fun i _ => (h.mem_Icc i ω).2)
  calc t * ∑ i ∈ range n, X i ω ≤ |t| * ∑ i ∈ range n, X i ω :=
        mul_le_mul_of_nonneg_right (le_abs_self t) h0
    _ ≤ |t| * n := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)

/-- The exponential moment of the sum is at most the Bernoulli one:
`E[exp (t Σ_{i<n} X i)] ≤ (1 - q + q eᵗ)ⁿ` for `t ≥ 0`. -/
lemma BoundedMean.integral_exp_sum_le (h : BoundedMean μ ℱ X q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ ω, exp (t * ∑ i ∈ range n, X i ω) ∂μ ≤ (1 - q + q * exp t) ^ n := by
  have hc : 0 ≤ 1 - q + q * exp t := by nlinarith [exp_pos t]
  induction n with
  | zero => simp
  | succ n ih =>
    -- `Z` is known at time `n`, `W` is the new factor.
    set Z : Ω → ℝ := fun ω => exp (t * ∑ i ∈ range n, X i ω) with hZ
    set W : Ω → ℝ := fun ω => exp (t * X n ω) with hW
    have hZm : StronglyMeasurable[ℱ n] Z :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
        (h.sum_adapted n)
    have hZi : Integrable Z μ := h.integrable_exp_sum t n
    have hWm : Measurable W :=
      (((h.adapted n).mono (ℱ.le (n + 1))).measurable.const_mul t).exp
    have hWi : Integrable W μ := integrable_of_bounded hWm (C := exp t) fun ω => by
      rw [abs_of_pos (exp_pos _), exp_le_exp]
      nlinarith [(h.mem_Icc n ω).1, (h.mem_Icc n ω).2]
    have hprod : (fun ω => exp (t * ∑ i ∈ range (n + 1), X i ω)) = Z * W := by
      ext ω
      simp [hZ, hW, sum_range_succ, mul_add, exp_add]
    have hZWi : Integrable (Z * W) μ := hprod ▸ h.integrable_exp_sum t (n + 1)
    have hW_le := condExp_exp_le (ℱ.le n) ((h.adapted n).mono (ℱ.le (n + 1))).measurable
      (h.mem_Icc n) (h.condExp_le n) ht
    have hpull := condExp_mul_of_stronglyMeasurable_left hZm hZWi hWi
    rw [hprod, ← integral_condExp (ℱ.le n) (f := Z * W),
      integral_congr_ae hpull]
    calc ∫ ω, (Z * μ[W | ℱ n]) ω ∂μ
        ≤ ∫ ω, Z ω * (1 - q + q * exp t) ∂μ := by
          refine integral_mono_ae ?_ (hZi.mul_const _) ?_
          · exact integrable_condExp.congr hpull
          · filter_upwards [hW_le] with ω hω
            exact mul_le_mul_of_nonneg_left hω (exp_pos _).le
      _ = (∫ ω, Z ω ∂μ) * (1 - q + q * exp t) := integral_mul_const _ _
      _ ≤ (1 - q + q * exp t) ^ n * (1 - q + q * exp t) :=
          mul_le_mul_of_nonneg_right ih hc
      _ = (1 - q + q * exp t) ^ (n + 1) := (pow_succ _ _).symm

/-- Chernoff bound with a free parameter: for `t ≥ 0`,
`P(ε ≤ Σ_{i<n} X i) ≤ exp (-t ε) (1 - q + q eᵗ)ⁿ`. -/
lemma BoundedMean.tail_exp (h : BoundedMean μ ℱ X q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (ε : ℝ) :
    μ.real {ω | ε ≤ ∑ i ∈ range n, X i ω} ≤ exp (-t * ε) * (1 - q + q * exp t) ^ n :=
  calc μ.real {ω | ε ≤ ∑ i ∈ range n, X i ω}
      ≤ exp (-t * ε) * mgf (fun ω => ∑ i ∈ range n, X i ω) μ t :=
        measure_ge_le_exp_mul_mgf ε ht (h.integrable_exp_sum t n)
    _ ≤ exp (-t * ε) * (1 - q + q * exp t) ^ n :=
        mul_le_mul_of_nonneg_left (h.integral_exp_sum_le hq0 hq1 ht n) (exp_pos _).le

/-- **Hoeffding-type bound.** `P(Σ_{i<n} X i ≥ n q + a) ≤ exp (-2 a² / n)` for `a ≥ 0`. -/
theorem BoundedMean.tail_hoeffding (h : BoundedMean μ ℱ X q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | n * q + a ≤ ∑ i ∈ range n, X i ω} ≤ exp (-2 * a ^ 2 / n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the best parameter is `t = 4 a / n`
  set t : ℝ := 4 * a / n with ht_def
  have ht : 0 ≤ t := by positivity
  calc μ.real {ω | n * q + a ≤ ∑ i ∈ range n, X i ω}
      ≤ exp (-t * (n * q + a)) * (1 - q + q * exp t) ^ n := h.tail_exp hq0 hq1 ht n _
    _ ≤ exp (-t * (n * q + a)) * (exp (t * q + t ^ 2 / 8)) ^ n := by
        gcongr
        exact bernoulli_mgf_le hq0 hq1 ht
    _ = exp (-2 * a ^ 2 / n) := by
        rw [← exp_natCast_mul, ← exp_add]
        congr 1
        rw [ht_def]
        field_simp
        ring

/-- The form used for counting: with `s ≥ ℓ q`,
`P(Σ_{i<ℓ} X i ≥ s) ≤ exp (-2 (s - ℓ q)² / ℓ)`.  (Take `s = ℓ - K` for "at most `K` zeros".) -/
theorem BoundedMean.tail_shifted (h : BoundedMean μ ℱ X q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ℓ : ℕ) {s : ℝ} (hs : ℓ * q ≤ s) :
    μ.real {ω | s ≤ ∑ i ∈ range ℓ, X i ω} ≤ exp (-2 * (s - ℓ * q) ^ 2 / ℓ) := by
  have := h.tail_hoeffding hq0 hq1 ℓ (a := s - ℓ * q) (by linarith)
  simpa using this

/-- **Chernoff bound, relative entropy form**, for `q < p < 1`:
`P(Σ_{i<n} X i ≥ p n) ≤ exp (-n (p log (p/q) + (1-p) log ((1-p)/(1-q))))`. -/
theorem BoundedMean.tail_chernoff_lt_one (h : BoundedMean μ ℱ X q) (hq0 : 0 < q) (hq1 : q < 1)
    {p : ℝ} (hqp : q < p) (hp1 : p < 1) (n : ℕ) :
    μ.real {ω | p * n ≤ ∑ i ∈ range n, X i ω}
      ≤ exp (-n * (p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q)))) := by
  have hp0 : 0 < p := hq0.trans hqp
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  -- the optimal parameter: `exp t = p (1-q) / (q (1-p))`
  set A : ℝ := log (p / q) with hA
  set B : ℝ := log ((1 - q) / (1 - p)) with hB
  have hratio : 1 ≤ p / q * ((1 - q) / (1 - p)) := by
    rw [div_mul_div_comm, one_le_div (by positivity)]
    nlinarith
  have ht : 0 ≤ A + B := by
    rw [hA, hB, ← log_mul (by positivity) (by positivity)]
    exact log_nonneg hratio
  have hexp : exp (A + B) = p / q * ((1 - q) / (1 - p)) := by
    rw [exp_add, hA, hB, exp_log (by positivity), exp_log (by positivity)]
  have hbase : 1 - q + q * exp (A + B) = (1 - q) / (1 - p) := by
    rw [hexp]; field_simp; ring
  have hlog : log ((1 - p) / (1 - q)) = -B := by
    rw [hB, ← log_inv, inv_div]
  calc μ.real {ω | p * n ≤ ∑ i ∈ range n, X i ω}
      ≤ exp (-(A + B) * (p * n)) * (1 - q + q * exp (A + B)) ^ n :=
        h.tail_exp hq0.le hq1.le ht n _
    _ = exp (-n * (p * A + (1 - p) * -B)) := by
        rw [hbase, ← exp_log (show 0 < (1 - q) / (1 - p) by positivity), ← exp_natCast_mul,
          ← exp_add, ← hB]
        congr 1
        ring
    _ = exp (-n * (p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q)))) := by
        rw [hlog]

/-- The endpoint `p = 1`: `P(Σ_{i<n} X i ≥ n) ≤ qⁿ`, which is the entropy form at `p = 1`. -/
theorem BoundedMean.tail_chernoff_one (h : BoundedMean μ ℱ X q) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) :
    μ.real {ω | 1 * n ≤ ∑ i ∈ range n, X i ω}
      ≤ exp (-n * (1 * log (1 / q) + (1 - 1) * log ((1 - 1) / (1 - q)))) := by
  have hrhs : exp (-n * (1 * log (1 / q) + (1 - 1) * log ((1 - 1) / (1 - q)))) = q ^ n := by
    rw [sub_self, zero_mul, add_zero, one_mul, one_div, log_inv,
      show -(n : ℝ) * -log q = n * log q by ring, exp_natCast_mul, exp_log hq0]
  rw [hrhs]
  -- for every `t ≥ 0` the bound is `((1-q) e⁻ᵗ + q)ⁿ`; let `t → ∞`
  have hbound : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | 1 * n ≤ ∑ i ∈ range n, X i ω} ≤ ((1 - q) * exp (-t) + q) ^ n := by
    intro t ht
    refine (h.tail_exp hq0.le hq1.le ht n _).trans_eq ?_
    have hbase : (1 - q) * exp (-t) + q = exp (-t) * (1 - q + q * exp t) := by
      have : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
      linear_combination (-q) * this
    rw [hbase, mul_pow, ← exp_natCast_mul]
    congr 2
    ring
  have hlim : Filter.Tendsto (fun t : ℝ => ((1 - q) * exp (-t) + q) ^ n) Filter.atTop
      (nhds (((1 - q) * 0 + q) ^ n)) :=
    (((tendsto_exp_neg_atTop_nhds_zero).const_mul (1 - q)).add_const q).pow n
  simp only [mul_zero, zero_add] at hlim
  exact ge_of_tendsto hlim ((Filter.eventually_ge_atTop 0).mono hbound)

/-- **Chernoff bound, relative entropy form**, for `0 < q < 1` and `q < p ≤ 1`:
`P(Σ_{i<n} X i ≥ p n) ≤ exp (-n (p log (p/q) + (1-p) log ((1-p)/(1-q))))`. -/
theorem BoundedMean.tail_chernoff (h : BoundedMean μ ℱ X q) (hq0 : 0 < q) (hq1 : q < 1)
    {p : ℝ} (hqp : q < p) (hp1 : p ≤ 1) (n : ℕ) :
    μ.real {ω | p * n ≤ ∑ i ∈ range n, X i ω}
      ≤ exp (-n * (p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q)))) := by
  rcases hp1.eq_or_lt with rfl | hp1
  · exact h.tail_chernoff_one hq0 hq1 n
  · exact h.tail_chernoff_lt_one hq0 hq1 hqp hp1 n

end Sum

end MeshBricks
