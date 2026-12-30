import Mathlib

/-!
# Geometric mixing of the lazy random walk on a graph with conductance at least `Φ`

Setting: a finite weighted graph (symmetric non-negative weights, loops allowed, every vertex
has positive degree).  The lazy walk stays put with probability `1/2` and otherwise moves
along an edge with probability proportional to its weight.

Main results:
* `lazy_walk_mixing_sqrt`: `|Pᵗ x y - π y| ≤ √(π y / π x) * (√(1 - Φ²/4))ᵗ`.
* `lazy_walk_mixing`: the same with the weaker factor `(1 - Φ²/8)ᵗ`.
* `lazy_walk_tv_le`: total variation distance at most `ε` after `t ≥ (8/Φ²) ln (1/(ε √(π x)))`.

Proof idea (all in the weighted `L²` norm `‖f‖² = Σ deg x * f x ^ 2`):
1. The lazy operator `P = (I + K)/2` satisfies `‖P f‖² ≤ ⟨f, P f⟩`, because `K` is a contraction.
2. `⟨f, K f⟩ = ‖f‖² - E(f)/2`, with the Dirichlet form `E`.
3. Cheeger (easy direction): for `f` of mean zero, `E(f) ≥ Φ² ‖f‖²`.  This uses a median shift,
   the positive and negative parts, and a co-area inequality proved by induction on the support.
4. Hence `‖P f‖² ≤ (1 - Φ²/4) ‖f‖²` on mean-zero functions, and the density of `Pᵗ x ·` with
   respect to `π`, minus one, is such a function.
-/

open Finset

set_option linter.unusedSectionVars false

namespace MeshBricks

/-- A finite weighted graph: symmetric non-negative weights (loops allowed) and every vertex
has positive degree. -/
structure WeightedGraph (V : Type*) [Fintype V] where
  /-- the weight of the edge between two vertices -/
  w : V → V → ℝ
  symm : ∀ x y, w x y = w y x
  nonneg : ∀ x y, 0 ≤ w x y
  deg_pos : ∀ x, 0 < ∑ y, w x y

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)

/-! ### Definitions -/

/-- The degree of a vertex. -/
def deg (x : V) : ℝ := ∑ y, G.w x y

/-- The total degree. -/
def vol : ℝ := ∑ x, G.deg x

/-- The total degree of a set of vertices. -/
def volOf (S : Finset V) : ℝ := ∑ x ∈ S, G.deg x

/-- The total weight of the edges leaving a set. -/
def cut (S : Finset V) : ℝ := ∑ x ∈ S, ∑ y ∈ Sᶜ, G.w x y

/-- The stationary distribution `π x = deg x / vol`. -/
noncomputable def stationary (x : V) : ℝ := G.deg x / G.vol

/-- The transition probabilities of the lazy walk. -/
noncomputable def lazyKernel (x y : V) : ℝ :=
  (1 / 2) * (if x = y then 1 else 0) + (1 / 2) * (G.w x y / G.deg x)

/-- The lazy kernel as a matrix, so that `(G.lazyMatrix ^ t) x y` is the `t`-step probability. -/
noncomputable def lazyMatrix : Matrix V V ℝ := Matrix.of G.lazyKernel

/-- Every set with `0 < vol S ≤ vol / 2` has `cut S ≥ Φ * vol S`, and `Φ > 0`. -/
def HasConductance (Φ : ℝ) : Prop :=
  0 < Φ ∧ ∀ S : Finset V, 0 < G.volOf S → G.volOf S ≤ G.vol / 2 → Φ * G.volOf S ≤ G.cut S

/-! ### Basic facts -/

lemma deg_pos' (x : V) : 0 < G.deg x := G.deg_pos x

lemma deg_nonneg (x : V) : 0 ≤ G.deg x := (G.deg_pos' x).le

lemma vol_pos [Nonempty V] : 0 < G.vol :=
  Finset.sum_pos (fun x _ => G.deg_pos' x) Finset.univ_nonempty

lemma volOf_nonneg (S : Finset V) : 0 ≤ G.volOf S :=
  Finset.sum_nonneg (fun x _ => G.deg_nonneg x)

lemma volOf_mono {S T : Finset V} (h : S ⊆ T) : G.volOf S ≤ G.volOf T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => G.deg_nonneg x)

lemma volOf_pos {S : Finset V} (h : S.Nonempty) : 0 < G.volOf S :=
  Finset.sum_pos (fun x _ => G.deg_pos' x) h

lemma volOf_compl (S : Finset V) : G.volOf S + G.volOf Sᶜ = G.vol := by
  unfold volOf vol
  rw [Finset.sum_add_sum_compl]

lemma volOf_univ : G.volOf Finset.univ = G.vol := rfl

/-- Summing `w x y * h y` over `y` first, then `x`, gives `Σ deg y * h y`. -/
lemma sum_sum_w_right (h : V → ℝ) :
    ∑ x, ∑ y, G.w x y * h y = ∑ y, G.deg y * h y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [deg, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ => by rw [G.symm x y])

/-- Summing `w x y * h x` over `y` first, then `x`, gives `Σ deg x * h x`. -/
lemma sum_sum_w_left (h : V → ℝ) :
    ∑ x, ∑ y, G.w x y * h x = ∑ x, G.deg x * h x := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [deg, Finset.sum_mul]

lemma deg_mul_div (x y : V) : G.deg x * (G.w x y / G.deg x) = G.w x y := by
  have := (G.deg_pos' x).ne'
  field_simp

/-! ### Stationarity and reversibility -/

lemma deg_mul_lazyKernel (x y : V) :
    G.deg x * G.lazyKernel x y = (1 / 2) * G.deg x * (if x = y then 1 else 0) + (1 / 2) * G.w x y := by
  unfold lazyKernel
  have := G.deg_mul_div x y
  calc _ = (1 / 2) * G.deg x * (if x = y then 1 else 0) + (1 / 2) * (G.deg x * (G.w x y / G.deg x)) := by
        ring
    _ = _ := by rw [this]

/-- Reversibility: `π x * P x y = π y * P y x`. -/
theorem stationary_reversible (x y : V) :
    G.stationary x * G.lazyKernel x y = G.stationary y * G.lazyKernel y x := by
  unfold stationary
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, G.deg_mul_lazyKernel, G.deg_mul_lazyKernel,
    G.symm x y]
  congr 2
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

lemma sum_lazyKernel_row (x : V) : ∑ y, G.lazyKernel x y = 1 := by
  have hx := (G.deg_pos' x).ne'
  unfold lazyKernel
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
  have : ∑ y, G.w x y = G.deg x := rfl
  rw [this, div_self hx]
  simp
  norm_num

lemma sum_stationary [Nonempty V] : ∑ x, G.stationary x = 1 := by
  unfold stationary
  rw [← Finset.sum_div]
  exact div_self (G.vol_pos).ne'

/-- Stationarity: `Σ_x π x * P x y = π y`. -/
theorem stationary_stationary (y : V) :
    ∑ x, G.stationary x * G.lazyKernel x y = G.stationary y := by
  calc ∑ x, G.stationary x * G.lazyKernel x y
      = ∑ x, G.stationary y * G.lazyKernel y x :=
        Finset.sum_congr rfl (fun x _ => G.stationary_reversible x y)
    _ = G.stationary y * ∑ x, G.lazyKernel y x := by rw [Finset.mul_sum]
    _ = G.stationary y := by rw [G.sum_lazyKernel_row, mul_one]

/-! ### The operators on functions and the weighted `L²` norm -/

/-- One step of the plain walk acting on a function: the average of `f` over the neighbours. -/
noncomputable def walkOp (f : V → ℝ) (x : V) : ℝ := ∑ y, (G.w x y / G.deg x) * f y

/-- One step of the lazy walk acting on a function. -/
noncomputable def lazyOp (f : V → ℝ) (x : V) : ℝ := ∑ y, G.lazyKernel x y * f y

/-- The inner product weighted by the degrees. -/
def pair (f g : V → ℝ) : ℝ := ∑ x, G.deg x * (f x * g x)

/-- The squared weighted norm. -/
def nsq (f : V → ℝ) : ℝ := ∑ x, G.deg x * f x ^ 2

/-- The Dirichlet form (twice the usual one, not normalised): `Σ w x y (f x - f y)²`. -/
def energy (f : V → ℝ) : ℝ := ∑ x, ∑ y, G.w x y * (f x - f y) ^ 2

lemma lazyOp_eq (f : V → ℝ) (x : V) : G.lazyOp f x = (f x + G.walkOp f x) / 2 := by
  unfold lazyOp walkOp lazyKernel
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

lemma sum_deg_mul_walkOp (f : V → ℝ) :
    ∑ x, G.deg x * G.walkOp f x = ∑ y, G.deg y * f y := by
  rw [← G.sum_sum_w_right f]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold walkOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← mul_assoc, G.deg_mul_div]

/-- The lazy walk keeps the degree-weighted total of a function. -/
lemma sum_deg_mul_lazyOp (f : V → ℝ) :
    ∑ x, G.deg x * G.lazyOp f x = ∑ x, G.deg x * f x := by
  have : ∀ x, G.deg x * G.lazyOp f x = (G.deg x * f x + G.deg x * G.walkOp f x) / 2 := by
    intro x
    rw [G.lazyOp_eq]
    ring
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_add_distrib, G.sum_deg_mul_walkOp]
  ring

/-- The plain walk is a contraction of the weighted `L²` norm (Jensen). -/
lemma nsq_walkOp_le (f : V → ℝ) : G.nsq (G.walkOp f) ≤ G.nsq f := by
  have jensen : ∀ x, G.walkOp f x ^ 2 ≤ ∑ y, (G.w x y / G.deg x) * f y ^ 2 := by
    intro x
    have hp : ∀ y, 0 ≤ G.w x y / G.deg x :=
      fun y => div_nonneg (G.nonneg x y) (G.deg_nonneg x)
    have hsum : ∑ y, G.w x y / G.deg x = 1 := by
      rw [← Finset.sum_div]
      exact div_self (G.deg_pos' x).ne'
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun y => (G.w x y / G.deg x) * f y) (f := fun y => G.w x y / G.deg x)
      (g := fun y => (G.w x y / G.deg x) * f y ^ 2) (fun y _ => hp y)
      (fun y _ => mul_nonneg (hp y) (sq_nonneg _)) (fun y _ => by ring_nf; exact le_rfl)
    rw [hsum, one_mul] at this
    exact this
  calc G.nsq (G.walkOp f) = ∑ x, G.deg x * G.walkOp f x ^ 2 := rfl
    _ ≤ ∑ x, G.deg x * ∑ y, (G.w x y / G.deg x) * f y ^ 2 :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (jensen x) (G.deg_nonneg x))
    _ = ∑ x, ∑ y, G.w x y * f y ^ 2 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← mul_assoc, G.deg_mul_div]
    _ = G.nsq f := G.sum_sum_w_right (fun y => f y ^ 2)

lemma pair_walkOp (f : V → ℝ) :
    G.pair f (G.walkOp f) = ∑ x, ∑ y, G.w x y * (f x * f y) := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold walkOp
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  calc G.deg x * (f x * (G.w x y / G.deg x * f y))
      = (G.deg x * (G.w x y / G.deg x)) * (f x * f y) := by ring
    _ = G.w x y * (f x * f y) := by rw [G.deg_mul_div]

/-- The Dirichlet form measures how far `K` is from the identity. -/
lemma energy_eq (f : V → ℝ) : G.energy f = 2 * G.nsq f - 2 * G.pair f (G.walkOp f) := by
  have expand : ∀ x y, G.w x y * (f x - f y) ^ 2 =
      G.w x y * f x ^ 2 + G.w x y * f y ^ 2 - 2 * (G.w x y * (f x * f y)) := by
    intro x y
    ring
  unfold energy
  simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [G.sum_sum_w_left (fun x => f x ^ 2), G.sum_sum_w_right (fun x => f x ^ 2),
    G.pair_walkOp]
  unfold nsq
  ring

lemma pair_lazyOp (f : V → ℝ) :
    G.pair f (G.lazyOp f) = (G.nsq f + G.pair f (G.walkOp f)) / 2 := by
  have : ∀ x, G.deg x * (f x * G.lazyOp f x) =
      (G.deg x * f x ^ 2 + G.deg x * (f x * G.walkOp f x)) / 2 := by
    intro x
    rw [G.lazyOp_eq]
    ring
  unfold pair nsq
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

lemma nsq_lazyOp (f : V → ℝ) :
    G.nsq (G.lazyOp f) = (G.nsq f + 2 * G.pair f (G.walkOp f) + G.nsq (G.walkOp f)) / 4 := by
  have : ∀ x, G.deg x * G.lazyOp f x ^ 2 =
      (G.deg x * f x ^ 2 + 2 * (G.deg x * (f x * G.walkOp f x)) + G.deg x * G.walkOp f x ^ 2)
        / 4 := by
    intro x
    rw [G.lazyOp_eq]
    ring
  unfold pair nsq
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The lazy walk is positive semi-definite and contractive: `‖P f‖² ≤ ⟨f, P f⟩`. -/
lemma nsq_lazyOp_le_pair (f : V → ℝ) : G.nsq (G.lazyOp f) ≤ G.pair f (G.lazyOp f) := by
  rw [G.nsq_lazyOp, G.pair_lazyOp]
  have := G.nsq_walkOp_le f
  linarith

/-! ### The co-area inequality -/

/-- The indicator function of a set of vertices. -/
def ind (T : Finset V) (x : V) : ℝ := if x ∈ T then 1 else 0

lemma sum_mem_eq (T : Finset V) (F : V → ℝ) :
    ∑ x ∈ T, F x = ∑ x, if x ∈ T then F x else 0 := by
  rw [Finset.sum_ite_mem]
  simp

/-- The edge sum of `|ind T x - ind T y|` counts every cut edge twice. -/
lemma sum_abs_ind (T : Finset V) :
    ∑ x, ∑ y, G.w x y * |ind T x - ind T y| = 2 * G.cut T := by
  have hcut : G.cut T = ∑ x, ∑ y, if x ∈ T then (if y ∈ T then 0 else G.w x y) else 0 := by
    unfold cut
    rw [sum_mem_eq]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x ∈ T
    · simp only [hx, ite_true]
      rw [sum_mem_eq]
      simp
    · simp [hx]
  have pointwise : ∀ x y, G.w x y * |ind T x - ind T y| =
      (if x ∈ T then (if y ∈ T then 0 else G.w x y) else 0) +
        (if y ∈ T then (if x ∈ T then 0 else G.w y x) else 0) := by
    intro x y
    rw [G.symm y x]
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [ind, hx, hy]
  simp_rw [pointwise, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if y ∈ T then (if x ∈ T then (0 : ℝ) else G.w y x) else 0),
    ← hcut]
  ring

/-- A real-number identity behind the co-area induction: lowering a function by its smallest
positive value `a` splits the difference `|u - v|` into the lowered part and a 0/1 part. -/
lemma abs_sub_split (a u v i j : ℝ) (ha : 0 < a)
    (hu : (u = 0 ∧ i = 0) ∨ (a ≤ u ∧ i = 1)) (hv : (v = 0 ∧ j = 0) ∨ (a ≤ v ∧ j = 1)) :
    |u - v| = |max (u - a) 0 - max (v - a) 0| + a * |i - j| := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨hu, rfl⟩ <;> rcases hv with ⟨rfl, rfl⟩ | ⟨hv, rfl⟩
  · simp
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left (by linarith), max_eq_left (by linarith),
      show u - a - (v - a) = u - v by ring]
    simp

/-- The co-area inequality: if every non-empty set inside `A` has `cut ≥ Φ * vol`, then for a
non-negative function supported in `A`,
`2 Φ Σ deg x * g x ≤ Σ_{x,y} w x y * |g x - g y|`. -/
lemma coarea (A : Finset V) (Φ : ℝ)
    (hA : ∀ S ⊆ A, S.Nonempty → Φ * G.volOf S ≤ G.cut S) :
    ∀ (n : ℕ) (g : V → ℝ), (∀ x, 0 ≤ g x) → (∀ x, 0 < g x → x ∈ A) →
      (univ.filter (fun x => 0 < g x)).card = n →
      2 * Φ * ∑ x, G.deg x * g x ≤ ∑ x, ∑ y, G.w x y * |g x - g y| := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hgA hcard
    set T : Finset V := univ.filter (fun x => 0 < g x) with hT
    have hmem : ∀ x, x ∈ T ↔ 0 < g x := by intro x; simp [hT]
    have hrhs_nonneg : ∀ h : V → ℝ, 0 ≤ ∑ x, ∑ y, G.w x y * |h x - h y| := fun h =>
      Finset.sum_nonneg (fun x _ => Finset.sum_nonneg
        (fun y _ => mul_nonneg (G.nonneg x y) (abs_nonneg _)))
    rcases T.eq_empty_or_nonempty with hempty | hne
    · have hzero : ∀ x, g x = 0 := by
        intro x
        by_contra hx
        have : x ∈ T := (hmem x).2 (lt_of_le_of_ne (hg x) (Ne.symm hx))
        simp [hempty] at this
      have : ∑ x, G.deg x * g x = 0 := Finset.sum_eq_zero (fun x _ => by rw [hzero x, mul_zero])
      rw [this, mul_zero]
      exact hrhs_nonneg g
    · obtain ⟨x₀, hx₀T, hx₀min⟩ := Finset.exists_min_image T g hne
      set a : ℝ := g x₀ with ha_def
      have ha : 0 < a := (hmem x₀).1 hx₀T
      set g' : V → ℝ := fun x => max (g x - a) 0 with hg'_def
      have hg'_nonneg : ∀ x, 0 ≤ g' x := fun x => le_max_right _ _
      have hg'_pos : ∀ x, 0 < g' x → a < g x := by
        intro x hx
        by_contra hle
        replace hle := not_lt.mp hle
        have : g' x = 0 := max_eq_right (by linarith)
        linarith
      have hg'A : ∀ x, 0 < g' x → x ∈ A := fun x hx => hgA x (by linarith [hg'_pos x hx])
      -- the support of `g'` is a strictly smaller subset of the support of `g`
      have hsubset : (univ.filter (fun x => 0 < g' x)) ⊂ T := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x₀, hx₀T, ?_⟩
          simp [hg'_def, ha_def]
        · intro x hx
          rw [mem_filter] at hx
          exact (hmem x).2 (by linarith [hg'_pos x hx.2])
      have hcard' : (univ.filter (fun x => 0 < g' x)).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsubset
      have IH := ih _ hcard' g' hg'_nonneg hg'A rfl
      -- decomposition `g = g' + a * ind T`
      have hdecomp : ∀ x, g x = g' x + a * ind T x := by
        intro x
        by_cases hx : x ∈ T
        · have h1 : a ≤ g x := hx₀min x hx
          simp [hg'_def, ind, hx, max_eq_left (by linarith : (0 : ℝ) ≤ g x - a)]
        · have h0 : g x = 0 := by
            have : ¬ 0 < g x := fun h => hx ((hmem x).2 h)
            linarith [hg x]
          simp [hg'_def, ind, hx, h0, max_eq_right (by linarith : -a ≤ (0 : ℝ))]
      have hcase : ∀ x, (g x = 0 ∧ ind T x = 0) ∨ (a ≤ g x ∧ ind T x = 1) := by
        intro x
        by_cases hx : x ∈ T
        · exact Or.inr ⟨hx₀min x hx, by simp [ind, hx]⟩
        · left
          refine ⟨?_, by simp [ind, hx]⟩
          have : ¬ 0 < g x := fun h => hx ((hmem x).2 h)
          linarith [hg x]
      have hedge : ∑ x, ∑ y, G.w x y * |g x - g y| =
          ∑ x, ∑ y, G.w x y * |g' x - g' y| + a * (2 * G.cut T) := by
        rw [← G.sum_abs_ind T, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [abs_sub_split a (g x) (g y) (ind T x) (ind T y) ha (hcase x) (hcase y)]
        ring
      have hvol : ∑ x, G.deg x * g x = ∑ x, G.deg x * g' x + a * G.volOf T := by
        have : ∀ x, G.deg x * g x = G.deg x * g' x + a * (G.deg x * ind T x) := by
          intro x
          rw [hdecomp x]
          ring
        have hind : ∑ x, G.deg x * ind T x = G.volOf T := by
          unfold volOf
          rw [sum_mem_eq T (fun x => G.deg x)]
          exact Finset.sum_congr rfl (fun x _ => by simp [ind])
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hind]
      have hTA : T ⊆ A := fun x hx => hgA x ((hmem x).1 hx)
      have hcutT := hA T hTA hne
      rw [hedge, hvol]
      nlinarith [mul_le_mul_of_nonneg_left hcutT ha.le]

/-! ### Cheeger's inequality (the easy direction) -/

lemma energy_nonneg (f : V → ℝ) : 0 ≤ G.energy f :=
  Finset.sum_nonneg (fun x _ => Finset.sum_nonneg
    (fun y _ => mul_nonneg (G.nonneg x y) (sq_nonneg _)))

/-- For a non-negative function supported on at most half of the volume,
`Φ² Σ deg x * g x ^ 2 ≤ energy g`. -/
lemma nsq_le_energy_of_small_support {Φ : ℝ} (hΦ : G.HasConductance Φ) (g : V → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hvol : 2 * G.volOf (univ.filter (fun x => 0 < g x)) ≤ G.vol) :
    Φ ^ 2 * G.nsq g ≤ G.energy g := by
  set A : Finset V := univ.filter (fun x => 0 < g x) with hA_def
  have hA : ∀ S ⊆ A, S.Nonempty → Φ * G.volOf S ≤ G.cut S := by
    intro S hS hne
    refine hΦ.2 S (G.volOf_pos hne) ?_
    linarith [G.volOf_mono hS]
  -- co-area for the function `g ^ 2`
  have hco := G.coarea A Φ hA _ (fun x => g x ^ 2) (fun x => sq_nonneg _)
    (by
      intro x hx
      have : 0 < g x := by
        rcases (hg x).lt_or_eq with h | h
        · exact h
        · rw [← h] at hx; simp at hx
      simp [hA_def, this]) rfl
  -- Cauchy–Schwarz on the edge sum
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (V × V))
    (r := fun p => G.w p.1 p.2 * |g p.1 ^ 2 - g p.2 ^ 2|)
    (f := fun p => G.w p.1 p.2 * (g p.1 - g p.2) ^ 2)
    (g := fun p => G.w p.1 p.2 * (g p.1 + g p.2) ^ 2)
    (fun p _ => mul_nonneg (G.nonneg _ _) (sq_nonneg _))
    (fun p _ => mul_nonneg (G.nonneg _ _) (sq_nonneg _))
    (fun p _ => by
      apply le_of_eq
      rw [mul_pow, sq_abs]
      ring)
  simp only [Fintype.sum_prod_type] at hcs
  -- the sum of squares `Σ w (g x + g y)²` is at most `4 ‖g‖²`
  have hsum : ∑ x, ∑ y, G.w x y * (g x + g y) ^ 2 ≤ 4 * G.nsq g := by
    have : ∀ x y, G.w x y * (g x + g y) ^ 2 ≤
        2 * (G.w x y * g x ^ 2) + 2 * (G.w x y * g y ^ 2) := by
      intro x y
      nlinarith [G.nonneg x y, mul_nonneg (G.nonneg x y) (sq_nonneg (g x - g y))]
    calc ∑ x, ∑ y, G.w x y * (g x + g y) ^ 2
        ≤ ∑ x, ∑ y, (2 * (G.w x y * g x ^ 2) + 2 * (G.w x y * g y ^ 2)) :=
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => this x y))
      _ = 2 * ∑ x, ∑ y, G.w x y * g x ^ 2 + 2 * ∑ x, ∑ y, G.w x y * g y ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * G.nsq g := by
          rw [G.sum_sum_w_left (fun x => g x ^ 2), G.sum_sum_w_right (fun x => g x ^ 2)]
          unfold nsq
          ring
  have hN : 0 ≤ G.nsq g := Finset.sum_nonneg (fun x _ => mul_nonneg (G.deg_nonneg x) (sq_nonneg _))
  have hE := G.energy_nonneg g
  have hsq : (2 * Φ * G.nsq g) ^ 2 ≤ G.energy g * (4 * G.nsq g) := by
    have h1 : 0 ≤ 2 * Φ * G.nsq g := mul_nonneg (by linarith [hΦ.1]) hN
    calc (2 * Φ * G.nsq g) ^ 2
        ≤ (∑ x, ∑ y, G.w x y * |g x ^ 2 - g y ^ 2|) ^ 2 := by
          apply pow_le_pow_left₀ h1
          exact hco
      _ ≤ G.energy g * ∑ x, ∑ y, G.w x y * (g x + g y) ^ 2 := hcs
      _ ≤ G.energy g * (4 * G.nsq g) := mul_le_mul_of_nonneg_left hsum hE
  rcases hN.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]
    simpa using hE

/-- Splitting `f - m` into positive and negative parts does not increase the Dirichlet form. -/
lemma energy_pos_neg_le (f : V → ℝ) (m : ℝ) :
    G.energy (fun x => max (f x - m) 0) + G.energy (fun x => max (m - f x) 0) ≤ G.energy f := by
  unfold energy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun y _ => ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (G.nonneg x y)
  beta_reduce
  simp only [max_def]
  split_ifs <;> nlinarith

/-- A median of `f` for the degree measure: at most half of the volume lies strictly above it
and at most half strictly below it. -/
lemma exists_median [Nonempty V] (f : V → ℝ) :
    ∃ m : ℝ, 2 * G.volOf (univ.filter (fun x => m < f x)) ≤ G.vol ∧
      2 * G.volOf (univ.filter (fun x => f x < m)) ≤ G.vol := by
  set C : Finset V :=
    univ.filter (fun z => G.vol ≤ 2 * G.volOf (univ.filter (fun y => f y ≤ f z))) with hC
  have hCne : C.Nonempty := by
    obtain ⟨z, -, hz⟩ := Finset.exists_max_image univ f Finset.univ_nonempty
    refine ⟨z, ?_⟩
    simp only [hC, mem_filter, mem_univ, true_and]
    have : (univ.filter (fun y => f y ≤ f z)) = univ := by
      ext y
      simp [hz y (mem_univ y)]
    rw [this, volOf_univ]
    linarith [G.vol_pos]
  obtain ⟨z₀, hz₀C, hz₀min⟩ := Finset.exists_min_image C f hCne
  refine ⟨f z₀, ?_, ?_⟩
  · have hcompl : (univ.filter (fun x => f z₀ < f x)) =
        (univ.filter (fun y => f y ≤ f z₀))ᶜ := by
      ext y
      simp
    rw [hcompl]
    have := G.volOf_compl (univ.filter (fun y => f y ≤ f z₀))
    have h2 := (mem_filter.mp hz₀C).2
    linarith
  · by_contra hlt
    replace hlt := not_le.mp hlt
    set L : Finset V := univ.filter (fun x => f x < f z₀) with hL
    have hLne : L.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : G.volOf L = 0 := by rw [hne]; simp [volOf]
      linarith [G.vol_pos]
    obtain ⟨z₁, hz₁L, hz₁max⟩ := Finset.exists_max_image L f hLne
    have hz₁C : z₁ ∈ C := by
      simp only [hC, mem_filter, mem_univ, true_and]
      have hsub : L ⊆ univ.filter (fun y => f y ≤ f z₁) := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and]
        exact hz₁max y hy
      have := G.volOf_mono hsub
      linarith
    have h1 := hz₀min z₁ hz₁C
    have h2 : f z₁ < f z₀ := (mem_filter.mp hz₁L).2
    linarith

/-- **Cheeger's inequality (easy direction).**  A function of mean zero has
`Φ² ‖f‖² ≤ energy f`. -/
theorem nsq_le_energy [Nonempty V] {Φ : ℝ} (hΦ : G.HasConductance Φ) (f : V → ℝ)
    (hf : ∑ x, G.deg x * f x = 0) : Φ ^ 2 * G.nsq f ≤ G.energy f := by
  obtain ⟨m, hm1, hm2⟩ := G.exists_median f
  have hpos : Φ ^ 2 * G.nsq (fun x => max (f x - m) 0) ≤ G.energy (fun x => max (f x - m) 0) := by
    refine G.nsq_le_energy_of_small_support hΦ _ (fun x => le_max_right _ _) ?_
    have : univ.filter (fun x => 0 < max (f x - m) 0) = univ.filter (fun x => m < f x) := by
      ext x
      simp
    rw [this]
    exact hm1
  have hneg : Φ ^ 2 * G.nsq (fun x => max (m - f x) 0) ≤ G.energy (fun x => max (m - f x) 0) := by
    refine G.nsq_le_energy_of_small_support hΦ _ (fun x => le_max_right _ _) ?_
    have : univ.filter (fun x => 0 < max (m - f x) 0) = univ.filter (fun x => f x < m) := by
      ext x
      simp
    rw [this]
    exact hm2
  have hnorm : G.nsq f ≤ G.nsq (fun x => max (f x - m) 0) + G.nsq (fun x => max (m - f x) 0) := by
    have : ∀ x, G.deg x * (max (f x - m) 0) ^ 2 + G.deg x * (max (m - f x) 0) ^ 2 =
        G.deg x * f x ^ 2 - 2 * m * (G.deg x * f x) + m ^ 2 * G.deg x := by
      intro x
      rcases le_total (f x) m with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    unfold nsq
    rw [← Finset.sum_add_distrib]
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf]
    have : ∑ x, G.deg x = G.vol := rfl
    rw [this]
    nlinarith [sq_nonneg m, G.vol_pos]
  have := G.energy_pos_neg_le f m
  nlinarith [sq_nonneg Φ]

/-! ### Contraction on mean-zero functions -/

/-- One lazy step shrinks the squared norm of a mean-zero function by the factor `1 - Φ²/4`. -/
lemma nsq_lazyOp_le [Nonempty V] {Φ : ℝ} (hΦ : G.HasConductance Φ) (f : V → ℝ)
    (hf : ∑ x, G.deg x * f x = 0) : G.nsq (G.lazyOp f) ≤ (1 - Φ ^ 2 / 4) * G.nsq f := by
  have h1 := G.nsq_lazyOp_le_pair f
  have h2 := G.pair_lazyOp f
  have h3 := G.energy_eq f
  have h4 := G.nsq_le_energy hΦ f hf
  nlinarith

/-- The `t`-step probabilities `Pᵗ x y` divided by `π y`, minus one, as a function of `y`. -/
noncomputable def density (x : V) (t : ℕ) (y : V) : ℝ :=
  (G.lazyMatrix ^ t) x y / G.stationary y - 1

lemma lazyMatrix_pow_succ (t : ℕ) (x y : V) :
    (G.lazyMatrix ^ (t + 1)) x y = ∑ z, (G.lazyMatrix ^ t) x z * G.lazyKernel z y := by
  rw [pow_succ, Matrix.mul_apply]
  rfl

lemma stationary_pos [Nonempty V] (x : V) : 0 < G.stationary x :=
  div_pos (G.deg_pos' x) G.vol_pos

/-- The density evolves by the lazy operator (this is where reversibility is used). -/
lemma density_succ [Nonempty V] (x : V) (t : ℕ) :
    G.density x (t + 1) = G.lazyOp (G.density x t) := by
  funext y
  have hπ := G.stationary_pos y
  have hterm : ∀ z, (G.lazyMatrix ^ t) x z * G.lazyKernel z y / G.stationary y =
      G.lazyKernel y z * ((G.lazyMatrix ^ t) x z / G.stationary z) := by
    intro z
    have hz := G.stationary_pos z
    have hrev := G.stationary_reversible z y
    field_simp
    linear_combination ((G.lazyMatrix ^ t) x z) * hrev
  unfold density lazyOp
  have : ∀ z, G.lazyKernel y z * ((G.lazyMatrix ^ t) x z / G.stationary z - 1) =
      G.lazyKernel y z * ((G.lazyMatrix ^ t) x z / G.stationary z) - G.lazyKernel y z := by
    intro z
    ring
  simp_rw [this, Finset.sum_sub_distrib, G.sum_lazyKernel_row, ← hterm,
    G.lazyMatrix_pow_succ, ← Finset.sum_div]

lemma sum_deg_mul_density_zero [Nonempty V] (x : V) (t : ℕ) :
    ∑ y, G.deg y * G.density x t y = 0 := by
  induction t with
  | zero =>
    have : ∀ y, G.deg y * G.density x 0 y = (if x = y then G.vol else 0) - G.deg y := by
      intro y
      have hd := (G.deg_pos' y).ne'
      have hv := G.vol_pos.ne'
      unfold density stationary
      rw [pow_zero, Matrix.one_apply]
      by_cases h : x = y
      · subst h
        simp
        field_simp
      · simp [h]
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [vol]
  | succ t ih =>
    rw [G.density_succ, G.sum_deg_mul_lazyOp]
    exact ih

lemma nsq_density_le [Nonempty V] {Φ : ℝ} (hΦ : G.HasConductance Φ)
    (hρ : 0 ≤ 1 - Φ ^ 2 / 4) (x : V) (t : ℕ) :
    G.nsq (G.density x t) ≤ (1 - Φ ^ 2 / 4) ^ t * G.nsq (G.density x 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [G.density_succ, pow_succ]
    calc G.nsq (G.lazyOp (G.density x t))
        ≤ (1 - Φ ^ 2 / 4) * G.nsq (G.density x t) :=
          G.nsq_lazyOp_le hΦ _ (G.sum_deg_mul_density_zero x t)
      _ ≤ (1 - Φ ^ 2 / 4) * ((1 - Φ ^ 2 / 4) ^ t * G.nsq (G.density x 0)) :=
          mul_le_mul_of_nonneg_left ih hρ
      _ = _ := by ring

/-- At time zero the density is concentrated at the start vertex. -/
lemma nsq_density_zero_le [Nonempty V] (x : V) :
    G.nsq (G.density x 0) ≤ G.vol ^ 2 / G.deg x := by
  have hd := (G.deg_pos' x).ne'
  have hv := G.vol_pos.ne'
  have pointwise : ∀ y, G.deg y * G.density x 0 y ^ 2 =
      (if x = y then G.vol ^ 2 / G.deg x - 2 * G.vol else 0) + G.deg y := by
    intro y
    have hy := (G.deg_pos' y).ne'
    unfold density stationary
    rw [pow_zero, Matrix.one_apply]
    by_cases h : x = y
    · subst h
      simp
      field_simp
      ring
    · simp [h]
  have : G.nsq (G.density x 0) = G.vol ^ 2 / G.deg x - G.vol := by
    unfold nsq
    simp_rw [pointwise, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have : ∑ y, G.deg y = G.vol := rfl
    rw [this]
    ring
  rw [this]
  linarith [G.vol_pos]

lemma sqrt_pow_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℕ) : Real.sqrt (ρ ^ t) = Real.sqrt ρ ^ t := by
  have : ρ ^ t = (Real.sqrt ρ ^ t) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hρ]
  rw [this, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]

/-- The squared distance to stationarity is at most `(π y / π x) * (1 - Φ²/4)ᵗ`. -/
lemma sq_dist_le [Nonempty V] {Φ : ℝ} (hΦ : G.HasConductance Φ) (hρ : 0 ≤ 1 - Φ ^ 2 / 4)
    (x y : V) (t : ℕ) :
    ((G.lazyMatrix ^ t) x y - G.stationary y) ^ 2 ≤
      G.stationary y / G.stationary x * (1 - Φ ^ 2 / 4) ^ t := by
  have hπ := (G.stationary_pos y).ne'
  have hdx := (G.deg_pos' x).ne'
  have hdy := (G.deg_pos' y).ne'
  have hv := G.vol_pos.ne'
  have hD : (G.lazyMatrix ^ t) x y - G.stationary y = G.stationary y * G.density x t y := by
    unfold density
    field_simp
  -- one term of the sum defining the norm
  have hterm : G.deg y * G.density x t y ^ 2 ≤ G.nsq (G.density x t) :=
    Finset.single_le_sum (f := fun y => G.deg y * G.density x t y ^ 2)
      (fun z _ => mul_nonneg (G.deg_nonneg z) (sq_nonneg _)) (Finset.mem_univ y)
  have hnorm : G.deg y * G.density x t y ^ 2 ≤ (1 - Φ ^ 2 / 4) ^ t * (G.vol ^ 2 / G.deg x) :=
    hterm.trans ((G.nsq_density_le hΦ hρ x t).trans
      (mul_le_mul_of_nonneg_left (G.nsq_density_zero_le x) (pow_nonneg hρ t)))
  calc ((G.lazyMatrix ^ t) x y - G.stationary y) ^ 2
      = G.stationary y ^ 2 * G.density x t y ^ 2 := by rw [hD]; ring
    _ = G.deg y / G.vol ^ 2 * (G.deg y * G.density x t y ^ 2) := by
        unfold stationary
        field_simp
    _ ≤ G.deg y / G.vol ^ 2 * ((1 - Φ ^ 2 / 4) ^ t * (G.vol ^ 2 / G.deg x)) :=
        mul_le_mul_of_nonneg_left hnorm (by have := G.deg_nonneg y; positivity)
    _ = G.stationary y / G.stationary x * (1 - Φ ^ 2 / 4) ^ t := by
        unfold stationary
        field_simp

/-- **Geometric mixing, sharp form.**  For a graph of conductance at least `Φ`,
`|Pᵗ x y - π y| ≤ √(π y / π x) * (√(1 - Φ²/4))ᵗ`. -/
theorem lazy_walk_mixing_sqrt {Φ : ℝ} (hΦ : G.HasConductance Φ) (hΦ1 : Φ ≤ 1) (x y : V)
    (t : ℕ) :
    |(G.lazyMatrix ^ t) x y - G.stationary y| ≤
      Real.sqrt (G.stationary y / G.stationary x) * Real.sqrt (1 - Φ ^ 2 / 4) ^ t := by
  have : Nonempty V := ⟨x⟩
  have hρ : 0 ≤ 1 - Φ ^ 2 / 4 := by nlinarith [hΦ.1]
  have hnonneg : 0 ≤ G.stationary y / G.stationary x :=
    div_nonneg (G.stationary_pos y).le (G.stationary_pos x).le
  calc |(G.lazyMatrix ^ t) x y - G.stationary y|
      ≤ Real.sqrt (G.stationary y / G.stationary x * (1 - Φ ^ 2 / 4) ^ t) :=
        Real.abs_le_sqrt (G.sq_dist_le hΦ hρ x y t)
    _ = _ := by rw [Real.sqrt_mul hnonneg, sqrt_pow_eq hρ]

/-- **Geometric mixing.**  For a graph of conductance at least `Φ ≤ 1`,
`|Pᵗ x y - π y| ≤ √(π y / π x) * (1 - Φ²/8)ᵗ`. -/
theorem lazy_walk_mixing {Φ : ℝ} (hΦ : G.HasConductance Φ) (hΦ1 : Φ ≤ 1) (x y : V)
    (t : ℕ) :
    |(G.lazyMatrix ^ t) x y - G.stationary y| ≤
      Real.sqrt (G.stationary y / G.stationary x) * (1 - Φ ^ 2 / 8) ^ t := by
  have hsqrt : Real.sqrt (1 - Φ ^ 2 / 4) ≤ 1 - Φ ^ 2 / 8 := by
    rw [Real.sqrt_le_iff]
    constructor
    · nlinarith [hΦ.1]
    · nlinarith [sq_nonneg (Φ ^ 2)]
  refine (G.lazy_walk_mixing_sqrt hΦ hΦ1 x y t).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt t)
    (Real.sqrt_nonneg _)

/-- The squared `ℓ¹` distance to stationarity is at most `(1 - Φ²/4)ᵗ / π x`. -/
lemma sq_tv_le [Nonempty V] {Φ : ℝ} (hΦ : G.HasConductance Φ) (hρ : 0 ≤ 1 - Φ ^ 2 / 4)
    (x : V) (t : ℕ) :
    (∑ y, |(G.lazyMatrix ^ t) x y - G.stationary y|) ^ 2 ≤
      (1 - Φ ^ 2 / 4) ^ t / G.stationary x := by
  have hv := G.vol_pos
  have hdx := G.deg_pos' x
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset V)
    (r := fun y => |(G.lazyMatrix ^ t) x y - G.stationary y|)
    (f := fun y => G.stationary y)
    (g := fun y => G.stationary y * G.density x t y ^ 2)
    (fun y _ => (G.stationary_pos y).le)
    (fun y _ => mul_nonneg (G.stationary_pos y).le (sq_nonneg _))
    (fun y _ => by
      apply le_of_eq
      have hπ := (G.stationary_pos y).ne'
      have hD : (G.lazyMatrix ^ t) x y - G.stationary y = G.stationary y * G.density x t y := by
        unfold density
        field_simp
      rw [sq_abs, hD]
      ring)
  rw [G.sum_stationary, one_mul] at hCS
  have hsum : ∑ y, G.stationary y * G.density x t y ^ 2 = G.nsq (G.density x t) / G.vol := by
    unfold stationary nsq
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  have hnorm : G.nsq (G.density x t) ≤ (1 - Φ ^ 2 / 4) ^ t * (G.vol ^ 2 / G.deg x) :=
    (G.nsq_density_le hΦ hρ x t).trans
      (mul_le_mul_of_nonneg_left (G.nsq_density_zero_le x) (pow_nonneg hρ t))
  refine hCS.trans ?_
  rw [hsum]
  calc G.nsq (G.density x t) / G.vol
      ≤ (1 - Φ ^ 2 / 4) ^ t * (G.vol ^ 2 / G.deg x) / G.vol :=
        div_le_div_of_nonneg_right hnorm hv.le
    _ = (1 - Φ ^ 2 / 4) ^ t / G.stationary x := by
        unfold stationary
        field_simp

/-- **Total variation after `t` steps.**  If
`t ≥ (8 / Φ²) * ln (1 / (ε * √(π x)))`, the total variation distance `½ Σ_y |Pᵗ x y - π y|`
is at most `ε`. -/
theorem lazy_walk_tv_le {Φ : ℝ} (hΦ : G.HasConductance Φ) (hΦ1 : Φ ≤ 1) (x : V)
    {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (ht : 8 / Φ ^ 2 * Real.log (1 / (ε * Real.sqrt (G.stationary x))) ≤ t) :
    (1 / 2) * ∑ y, |(G.lazyMatrix ^ t) x y - G.stationary y| ≤ ε := by
  have : Nonempty V := ⟨x⟩
  have hΦpos := hΦ.1
  have hρ : 0 ≤ 1 - Φ ^ 2 / 4 := by nlinarith
  have hπx := G.stationary_pos x
  have hs : 0 < Real.sqrt (G.stationary x) := Real.sqrt_pos.2 hπx
  have hεs : 0 < ε * Real.sqrt (G.stationary x) := mul_pos hε hs
  -- the geometric factor is at most `ε √(π x)`
  have hexp : (1 - Φ ^ 2 / 8) ^ t ≤ ε * Real.sqrt (G.stationary x) := by
    have h1 : (1 - Φ ^ 2 / 8) ^ t ≤ Real.exp (-(Φ ^ 2 / 8)) ^ t :=
      pow_le_pow_left₀ (by nlinarith) (by simpa using Real.one_sub_le_exp_neg (Φ ^ 2 / 8)) t
    have h2 : Real.exp (-(Φ ^ 2 / 8)) ^ t = Real.exp (-(Φ ^ 2 / 8 * t)) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    have h3 : -(Φ ^ 2 / 8 * t) ≤ Real.log (ε * Real.sqrt (G.stationary x)) := by
      have hlog : Real.log (1 / (ε * Real.sqrt (G.stationary x))) =
          - Real.log (ε * Real.sqrt (G.stationary x)) := by
        rw [one_div, Real.log_inv]
      rw [hlog] at ht
      have hΦ2 : 0 < Φ ^ 2 := by positivity
      set L := Real.log (ε * Real.sqrt (G.stationary x))
      have hscaled := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Φ ^ 2 / 8)
      have hcancel : Φ ^ 2 / 8 * (8 / Φ ^ 2 * -L) = -L := by
        field_simp
      linarith
    calc (1 - Φ ^ 2 / 8) ^ t ≤ Real.exp (-(Φ ^ 2 / 8)) ^ t := h1
      _ = Real.exp (-(Φ ^ 2 / 8 * t)) := h2
      _ ≤ Real.exp (Real.log (ε * Real.sqrt (G.stationary x))) := Real.exp_le_exp.2 h3
      _ = ε * Real.sqrt (G.stationary x) := Real.exp_log hεs
  have hρle : (1 - Φ ^ 2 / 4) ^ t ≤ ((1 - Φ ^ 2 / 8) ^ t) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ hρ (by nlinarith [sq_nonneg (Φ ^ 2)]) t
  have hS : (∑ y, |(G.lazyMatrix ^ t) x y - G.stationary y|) ^ 2 ≤ ε ^ 2 := by
    calc (∑ y, |(G.lazyMatrix ^ t) x y - G.stationary y|) ^ 2
        ≤ (1 - Φ ^ 2 / 4) ^ t / G.stationary x := G.sq_tv_le hΦ hρ x t
      _ ≤ (ε * Real.sqrt (G.stationary x)) ^ 2 / G.stationary x := by
          refine div_le_div_of_nonneg_right ?_ hπx.le
          refine hρle.trans (pow_le_pow_left₀ (pow_nonneg (by nlinarith) t) hexp 2)
      _ = ε ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hπx.le]
          field_simp
  have hnonneg : 0 ≤ ∑ y, |(G.lazyMatrix ^ t) x y - G.stationary y| :=
    Finset.sum_nonneg (fun y _ => abs_nonneg _)
  have := abs_le_of_sq_le_sq' hS hε.le
  linarith [this.2]

end WeightedGraph

end MeshBricks
