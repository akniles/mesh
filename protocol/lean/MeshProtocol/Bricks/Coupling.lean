import Mathlib
import MeshProtocol.Bricks.Mixing

/-!
# Following slightly different kernels is almost the same as following one kernel

A walker takes step `s` with kernel `P s`.  If every `P s` is within `ε` of a fixed kernel `Q`
(row by row, in total variation), then after `R` steps the walker's distribution is within
`R * ε` of the distribution of a walker that always uses `Q`.

Main results:
* `tv_vecMul_le`: kernels do not increase total variation.
* `tv_vecMul_kernel_le`: one step with `P` or with `Q` differs by at most `ε`.
* `tv_walk_le_sum`, `tv_walk_le`: the telescoping bound, `Σ ε_s` and `R * ε`.
* `tv_walk_stationary_le`: with `Q` the lazy walk of a graph with conductance,
  the distance from stationary is at most `δ + R * ε`.

Proof idea: change the kernels one step at a time.  Each change costs at most `ε_s` (one step) and
the steps that come after it can only shrink the distance (kernels do not increase total variation).
-/

open Finset

set_option linter.unusedSectionVars false

namespace MeshBricks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A kernel: non-negative entries, every row sums to one. -/
def IsKernel (P : Matrix V V ℝ) : Prop := (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

/-- A distribution: non-negative entries that sum to one. -/
def IsDist (μ : V → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Total variation distance. -/
noncomputable def tv (μ ν : V → ℝ) : ℝ := (1 / 2) * ∑ y, |μ y - ν y|

/-- The distribution after `s` steps of a walker whose step `s` uses the kernel `P s`. -/
noncomputable def walk (P : ℕ → Matrix V V ℝ) (μ : V → ℝ) : ℕ → V → ℝ
  | 0 => μ
  | s + 1 => Matrix.vecMul (walk P μ s) (P s)

/-- The point mass at `x`. -/
def pointMass (x : V) : V → ℝ := Pi.single x 1

/-! ### Total variation is a pseudometric -/

lemma tv_nonneg (μ ν : V → ℝ) : 0 ≤ tv μ ν := by
  unfold tv
  positivity

lemma tv_triangle (μ ν ρ : V → ℝ) : tv μ ρ ≤ tv μ ν + tv ν ρ := by
  unfold tv
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with y
  calc |μ y - ρ y| = |(μ y - ν y) + (ν y - ρ y)| := by ring_nf
    _ ≤ |μ y - ν y| + |ν y - ρ y| := abs_add_le _ _

/-! ### One step -/

lemma IsDist.vecMul {μ : V → ℝ} {P : Matrix V V ℝ} (hμ : IsDist μ) (hP : IsKernel P) :
    IsDist (Matrix.vecMul μ P) := by
  refine ⟨fun y => ?_, ?_⟩
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hP.1 x y)
  · simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hP.2, mul_one]
    exact hμ.2

/-- Pushing a signed vector through a kernel does not increase its `ℓ¹` norm. -/
lemma sum_abs_vecMul_le {Q : Matrix V V ℝ} (hQ : IsKernel Q) (f : V → ℝ) :
    ∑ y, |Matrix.vecMul f Q y| ≤ ∑ x, |f x| := by
  calc ∑ y, |Matrix.vecMul f Q y| ≤ ∑ y, ∑ x, |f x| * Q x y := by
        gcongr with y
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul, abs_of_nonneg (hQ.1 _ y)]
    _ = ∑ x, |f x| := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hQ.2, mul_one]

/-- Kernels do not increase total variation. -/
theorem tv_vecMul_le {Q : Matrix V V ℝ} (hQ : IsKernel Q) (μ ν : V → ℝ) :
    tv (Matrix.vecMul μ Q) (Matrix.vecMul ν Q) ≤ tv μ ν := by
  unfold tv
  have h := sum_abs_vecMul_le hQ (μ - ν)
  simp only [Matrix.sub_vecMul, Pi.sub_apply] at h
  linarith

/-- Starting from the same distribution, one step with `P` or with `Q` differs by at most `ε`
if every row of `P` is within `ε` of the same row of `Q`. -/
theorem tv_vecMul_kernel_le {μ : V → ℝ} (hμ : IsDist μ) {P Q : Matrix V V ℝ} {ε : ℝ}
    (hPQ : ∀ x, tv (P x) (Q x) ≤ ε) :
    tv (Matrix.vecMul μ P) (Matrix.vecMul μ Q) ≤ ε := by
  have hrow : ∀ x, ∑ y, |P x y - Q x y| ≤ 2 * ε := fun x => by
    have := hPQ x
    unfold tv at this
    linarith
  unfold tv
  have h1 : ∑ y, |Matrix.vecMul μ P y - Matrix.vecMul μ Q y| ≤ ∑ y, ∑ x, μ x * |P x y - Q x y| := by
    gcongr with y
    have : Matrix.vecMul μ P y - Matrix.vecMul μ Q y = ∑ x, μ x * (P x y - Q x y) := by
      simp [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp only [abs_mul, abs_of_nonneg (hμ.1 _)]
  have h2 : ∑ y, ∑ x, μ x * |P x y - Q x y| ≤ 2 * ε := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc ∑ x, μ x * ∑ y, |P x y - Q x y| ≤ ∑ x, μ x * (2 * ε) := by
          gcongr with x
          exacts [hμ.1 x, hrow x]
      _ = 2 * ε := by rw [← Finset.sum_mul, hμ.2, one_mul]
  linarith

/-! ### Telescoping -/

lemma IsDist.walk {μ : V → ℝ} (hμ : IsDist μ) {P : ℕ → Matrix V V ℝ} {R : ℕ}
    (hP : ∀ s < R, IsKernel (P s)) : ∀ s ≤ R, IsDist (walk P μ s) := by
  intro s
  induction s with
  | zero => intro _; exact hμ
  | succ s ih =>
    intro hs
    exact (ih (by omega)).vecMul (hP s (by omega))

/-- **Telescoping, with a separate error for each step.** -/
theorem tv_walk_le_sum {μ : V → ℝ} (hμ : IsDist μ) {P : ℕ → Matrix V V ℝ} {Q : Matrix V V ℝ}
    (hQ : IsKernel Q) {R : ℕ} (hP : ∀ s < R, IsKernel (P s)) {ε : ℕ → ℝ}
    (hε : ∀ s < R, ∀ x, tv (P s x) (Q x) ≤ ε s) :
    tv (walk P μ R) (Matrix.vecMul μ (Q ^ R)) ≤ ∑ s ∈ range R, ε s := by
  induction R with
  | zero => simp [walk, tv]
  | succ R ih =>
    have ih' := ih (fun s hs => hP s (by omega)) (fun s hs => hε s (by omega))
    have hdist := hμ.walk hP R (by omega)
    have step := tv_vecMul_kernel_le hdist (hε R (by omega))
    have contract := tv_vecMul_le hQ (walk P μ R) (Matrix.vecMul μ (Q ^ R))
    have hpow : Matrix.vecMul μ (Q ^ (R + 1)) = Matrix.vecMul (Matrix.vecMul μ (Q ^ R)) Q := by
      rw [pow_succ, Matrix.vecMul_vecMul]
    rw [Finset.sum_range_succ, hpow]
    calc tv (walk P μ (R + 1)) (Matrix.vecMul (Matrix.vecMul μ (Q ^ R)) Q)
        ≤ tv (walk P μ (R + 1)) (Matrix.vecMul (walk P μ R) Q)
          + tv (Matrix.vecMul (walk P μ R) Q) (Matrix.vecMul (Matrix.vecMul μ (Q ^ R)) Q) :=
          tv_triangle _ _ _
      _ ≤ ε R + ∑ s ∈ range R, ε s := by
          have : tv (walk P μ (R + 1)) (Matrix.vecMul (walk P μ R) Q) ≤ ε R := step
          linarith
      _ = ∑ s ∈ range R, ε s + ε R := add_comm _ _

/-- **Telescoping.**  If every step is within `ε` of `Q`, then after `R` steps the walker is within
`R * ε` of the walker that always uses `Q`. -/
theorem tv_walk_le {μ : V → ℝ} (hμ : IsDist μ) {P : ℕ → Matrix V V ℝ} {Q : Matrix V V ℝ}
    (hQ : IsKernel Q) {R : ℕ} (hP : ∀ s < R, IsKernel (P s)) {ε : ℝ}
    (hε : ∀ s < R, ∀ x, tv (P s x) (Q x) ≤ ε) :
    tv (walk P μ R) (Matrix.vecMul μ (Q ^ R)) ≤ R * ε := by
  have := tv_walk_le_sum hμ hQ hP (ε := fun _ => ε) hε
  simpa using this

/-! ### The lazy walk of a graph -/

lemma pointMass_vecMul (x : V) (M : Matrix V V ℝ) : Matrix.vecMul (pointMass x) M = M x := by
  funext y
  simp [pointMass, Matrix.vecMul, dotProduct, Pi.single_apply]

lemma pointMass_isDist (x : V) : IsDist (pointMass x) := by
  refine ⟨fun y => ?_, by simp [pointMass]⟩
  by_cases h : y = x <;> simp [pointMass, h]

namespace WeightedGraph

variable (G : WeightedGraph V)

/-- The lazy matrix of a graph is a kernel. -/
lemma isKernel_lazyMatrix : IsKernel G.lazyMatrix := by
  have hdeg := G.deg_pos'
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have := G.nonneg x y
    have := hdeg x
    simp only [lazyMatrix, Matrix.of_apply, lazyKernel]
    split_ifs <;> positivity
  · simp only [lazyMatrix, Matrix.of_apply, lazyKernel, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_div]
    have : ∑ y, G.w x y = G.deg x := rfl
    rw [this, div_self (hdeg x).ne']
    norm_num

/-- **The form we use.**  A walker whose steps are all within `ε` of the lazy walk of a graph with
conductance `Φ` is, after `R ≥ 8/Φ² * ln (1/(δ √(π x)))` steps, within `δ + R * ε` of the
stationary distribution. -/
theorem tv_walk_stationary_le {Φ : ℝ} (hΦ : G.HasConductance Φ) (hΦ1 : Φ ≤ 1) (x : V)
    {δ ε : ℝ} (hδ : 0 < δ) (P : ℕ → Matrix V V ℝ) (R : ℕ)
    (hR : 8 / Φ ^ 2 * Real.log (1 / (δ * Real.sqrt (G.stationary x))) ≤ R)
    (hP : ∀ s < R, IsKernel (P s)) (hε : ∀ s < R, ∀ y, tv (P s y) (G.lazyMatrix y) ≤ ε) :
    tv (walk P (pointMass x) R) G.stationary ≤ δ + R * ε := by
  have h1 := tv_walk_le (pointMass_isDist x) G.isKernel_lazyMatrix hP hε
  have h2 := G.lazy_walk_tv_le hΦ hΦ1 x hδ R hR
  rw [pointMass_vecMul] at h1
  have h3 : tv ((G.lazyMatrix ^ R) x) G.stationary ≤ δ := h2
  have := tv_triangle (walk P (pointMass x) R) ((G.lazyMatrix ^ R) x) G.stationary
  linarith

end WeightedGraph

end MeshBricks
