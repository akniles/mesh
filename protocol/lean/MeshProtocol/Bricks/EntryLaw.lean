import Mathlib
import MeshProtocol.Bricks.Mixing

/-!
# The endpoint of a long lazy walk, and the same endpoint conditioned on an allowed set

Setting: a weighted graph `G` on `N` vertices whose degrees lie in `[dmin, dmax]`, with
conductance at least `Φ`.  Write `p x y = (Pᵗ) x y` for the `t`-step law of the lazy walk.

* `lazy_walk_multiplicative`: after `t ≥ (8/Φ²) * log ((dmax/dmin) * N / δ)` steps,
  `(1 - δ) * π y ≤ p x y ≤ (1 + δ) * π y` for all `x y`.
* `conditioned_forbidden_mass`: if the endpoint is conditioned to lie in `A`, the chance of
  landing in `F` is at most `((1+δ)/(1-δ)) * (dmax/dmin) * b / a`.
* `conditioned_escape_mass`: the chance of landing in `A \ S` is at least
  `((1-δ)/(1+δ)) * (dmin/dmax) * |A \ S| / |A|`.
* `allowed_mass_lower`: the mass of `A` itself is at least `(1-δ) * a * dmin / vol`.
-/

open Finset

namespace MeshBricks

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)

/-! ### Bounds on the stationary law from degree bounds -/

section Degrees

variable {dmin dmax : ℝ}

lemma stationary_ge [Nonempty V] (hmin : ∀ x, dmin ≤ G.deg x) (y : V) :
    dmin / G.vol ≤ G.stationary y := by
  have := G.vol_pos
  unfold stationary
  gcongr
  exact hmin y

lemma stationary_le [Nonempty V] (hmax : ∀ x, G.deg x ≤ dmax) (y : V) :
    G.stationary y ≤ dmax / G.vol := by
  have := G.vol_pos
  unfold stationary
  gcongr
  exact hmax y

omit [DecidableEq V] in
lemma vol_le [Nonempty V] (hmax : ∀ x, G.deg x ≤ dmax) :
    G.vol ≤ Fintype.card V * dmax := by
  unfold vol
  calc ∑ x, G.deg x ≤ ∑ _x : V, dmax := Finset.sum_le_sum (fun x _ => hmax x)
    _ = _ := by simp

/-- Every vertex has stationary mass at least `1 / ((dmax/dmin) * N)`. -/
lemma stationary_ge_inv [Nonempty V] (hdmin : 0 < dmin) (hmin : ∀ x, dmin ≤ G.deg x)
    (hmax : ∀ x, G.deg x ≤ dmax) (y : V) :
    1 / (dmax / dmin * Fintype.card V) ≤ G.stationary y := by
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdmax : 0 < dmax := lt_of_lt_of_le hdmin ((hmin y).trans (hmax y))
  have hvol := G.vol_pos
  refine le_trans ?_ (G.stationary_ge hmin y)
  rw [div_le_div_iff₀ (by positivity) hvol]
  have := G.vol_le hmax
  field_simp
  nlinarith

end Degrees

/-! ### Multiplicative closeness -/

/-- `(1 - u)ᵗ ≤ exp (-u t)`. -/
lemma one_sub_pow_le_exp {u : ℝ} (hu : u ≤ 1) (t : ℕ) :
    (1 - u) ^ t ≤ Real.exp (-(u * t)) := by
  have h1 : 1 - u ≤ Real.exp (-u) := Real.one_sub_le_exp_neg u
  have h0 : 0 ≤ 1 - u := by linarith
  calc (1 - u) ^ t ≤ Real.exp (-u) ^ t := pow_le_pow_left₀ h0 h1 t
    _ = Real.exp (-(u * t)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- If both `π x` and `π y` are at least `c > 0`, then `√(π y / π x) ≤ π y / c`. -/
lemma sqrt_ratio_le {c a b : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    Real.sqrt (b / a) ≤ b / c := by
  have ha0 : 0 < a := lt_of_lt_of_le hc ha
  have hb0 : 0 < b := lt_of_lt_of_le hc hb
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : b / a ≤ b / c := by gcongr
  have h2 : 1 ≤ b / c := by rw [le_div_iff₀ hc]; linarith
  nlinarith

/-- **Multiplicative closeness.**  After `t ≥ (8/Φ²) * log ((dmax/dmin) * N / δ)` steps the
`t`-step law is within a factor `1 ± δ` of the stationary law. -/
theorem lazy_walk_multiplicative [Nonempty V] {dmin dmax Φ δ : ℝ}
    (hdmin : 0 < dmin) (hmin : ∀ x, dmin ≤ G.deg x) (hmax : ∀ x, G.deg x ≤ dmax)
    (hΦ : G.HasConductance Φ) (hΦ1 : Φ ≤ 1) (hδ : 0 < δ) (t : ℕ)
    (ht : 8 / Φ ^ 2 * Real.log (dmax / dmin * Fintype.card V / δ) ≤ t) (x y : V) :
    (1 - δ) * G.stationary y ≤ (G.lazyMatrix ^ t) x y ∧
      (G.lazyMatrix ^ t) x y ≤ (1 + δ) * G.stationary y := by
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdmax : 0 < dmax := lt_of_lt_of_le hdmin ((hmin x).trans (hmax x))
  have hΦ0 := hΦ.1
  set L : ℝ := dmax / dmin * Fintype.card V with hL
  have hL0 : 0 < L := by positivity
  -- the decay factor is at most `δ / L`
  have hu : Φ ^ 2 / 8 ≤ 1 := by nlinarith
  have hexp : (1 - Φ ^ 2 / 8) ^ t ≤ δ / L := by
    refine (one_sub_pow_le_exp hu t).trans ?_
    have hlog : Real.log (L / δ) ≤ Φ ^ 2 / 8 * t := by
      have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Φ ^ 2 / 8)
      have e : Φ ^ 2 / 8 * (8 / Φ ^ 2 * Real.log (L / δ)) = Real.log (L / δ) := by
        field_simp
      linarith
    calc Real.exp (-(Φ ^ 2 / 8 * t)) ≤ Real.exp (-Real.log (L / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = δ / L := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- the stationary law is at least `1 / L`
  have hc : 0 < 1 / L := by positivity
  have hx := G.stationary_ge_inv hdmin hmin hmax x
  have hy := G.stationary_ge_inv hdmin hmin hmax y
  have hsq := sqrt_ratio_le hc hx hy
  have hmix := G.lazy_walk_mixing hΦ hΦ1 x y t
  have hbound : |(G.lazyMatrix ^ t) x y - G.stationary y| ≤ δ * G.stationary y := by
    refine hmix.trans ?_
    have hr0 : 0 ≤ (1 - Φ ^ 2 / 8) ^ t := pow_nonneg (by linarith) t
    calc Real.sqrt (G.stationary y / G.stationary x) * (1 - Φ ^ 2 / 8) ^ t
        ≤ (G.stationary y / (1 / L)) * (δ / L) :=
          mul_le_mul hsq hexp hr0 (div_nonneg (G.stationary_pos y).le hc.le)
      _ = δ * G.stationary y := by field_simp
  have := abs_le.mp hbound
  constructor <;> linarith [this.1, this.2]

/-! ### Conditioning on an allowed set -/

section Conditioning

variable {dmin dmax δ : ℝ}

/-- A function that is within a factor `1 ± δ` of `π` has mass at least
`(1 - δ) * |B| * dmin / vol` on a set `B`. -/
lemma sum_ge [Nonempty V] (hmin : ∀ x, dmin ≤ G.deg x) (hδ1 : δ < 1) {q : V → ℝ}
    (hq : ∀ y, (1 - δ) * G.stationary y ≤ q y) (B : Finset V) :
    (1 - δ) * B.card * dmin / G.vol ≤ ∑ y ∈ B, q y := by
  calc (1 - δ) * B.card * dmin / G.vol = ∑ _y ∈ B, (1 - δ) * (dmin / G.vol) := by
        simp [Finset.sum_const]; ring
    _ ≤ ∑ y ∈ B, q y := by
        refine Finset.sum_le_sum (fun y _ => (le_trans ?_ (hq y)))
        exact mul_le_mul_of_nonneg_left (G.stationary_ge hmin y) (by linarith)

/-- Upper counterpart of `sum_ge`. -/
lemma sum_le [Nonempty V] (hmax : ∀ x, G.deg x ≤ dmax) (hδ : 0 < δ) {q : V → ℝ}
    (hq : ∀ y, q y ≤ (1 + δ) * G.stationary y) (B : Finset V) :
    ∑ y ∈ B, q y ≤ (1 + δ) * B.card * dmax / G.vol := by
  calc ∑ y ∈ B, q y ≤ ∑ _y ∈ B, (1 + δ) * (dmax / G.vol) := by
        refine Finset.sum_le_sum (fun y _ => (le_trans (hq y) ?_))
        exact mul_le_mul_of_nonneg_left (G.stationary_le hmax y) (by linarith)
    _ = _ := by simp [Finset.sum_const]; ring

/-- **Total mass lower bound** (the allowed set is reached with positive probability). -/
theorem allowed_mass_lower [Nonempty V] {Φ : ℝ} (hdmin : 0 < dmin) (hmin : ∀ x, dmin ≤ G.deg x)
    (hmax : ∀ x, G.deg x ≤ dmax) (hΦ : G.HasConductance Φ) (hΦ1 : Φ ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (t : ℕ)
    (ht : 8 / Φ ^ 2 * Real.log (dmax / dmin * Fintype.card V / δ) ≤ t)
    (x : V) (A : Finset V) {a : ℝ} (ha : 1 ≤ a) (haA : a ≤ A.card) :
    0 < (1 - δ) * a * dmin / G.vol ∧
      (1 - δ) * a * dmin / G.vol ≤ ∑ y ∈ A, (G.lazyMatrix ^ t) x y := by
  have hvol := G.vol_pos
  refine ⟨by have : 0 < 1 - δ := by linarith
             positivity, ?_⟩
  have hq := fun y => (G.lazy_walk_multiplicative hdmin hmin hmax hΦ hΦ1 hδ t ht x y).1
  refine le_trans ?_ (G.sum_ge hmin hδ1 hq A)
  have h1 : 0 < 1 - δ := by linarith
  have : (1 - δ) * a * dmin ≤ (1 - δ) * A.card * dmin := by gcongr
  exact div_le_div_of_nonneg_right this hvol.le

/-- **Forbidden mass after conditioning.**  Conditioned on landing in `A`, the endpoint lands
in `F` with probability at most `((1+δ)/(1-δ)) * (dmax/dmin) * b / a`. -/
theorem conditioned_forbidden_mass [Nonempty V] {Φ : ℝ} (hdmin : 0 < dmin)
    (hmin : ∀ x, dmin ≤ G.deg x) (hmax : ∀ x, G.deg x ≤ dmax)
    (hΦ : G.HasConductance Φ) (hΦ1 : Φ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (t : ℕ)
    (ht : 8 / Φ ^ 2 * Real.log (dmax / dmin * Fintype.card V / δ) ≤ t)
    (x : V) (A F : Finset V) {a b : ℝ} (ha : 0 < a) (haA : a ≤ A.card) (hF : (F.card : ℝ) ≤ b) :
    (∑ y ∈ F ∩ A, (G.lazyMatrix ^ t) x y) / (∑ y ∈ A, (G.lazyMatrix ^ t) x y) ≤
      (1 + δ) / (1 - δ) * (dmax / dmin) * b / a := by
  have hvol := G.vol_pos
  have h1 : 0 < 1 - δ := by linarith
  have hdmax : 0 < dmax := lt_of_lt_of_le hdmin ((hmin x).trans (hmax x))
  have hclose := fun y => G.lazy_walk_multiplicative hdmin hmin hmax hΦ hΦ1 hδ t ht x y
  have hnum := G.sum_le hmax hδ (fun y => (hclose y).2) (F ∩ A)
  have hden := G.sum_ge hmin hδ1 (fun y => (hclose y).1) A
  have hcard : ((F ∩ A).card : ℝ) ≤ b :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans hF
  have hden_pos : 0 < (1 - δ) * a * dmin / G.vol := by positivity
  have hden' : (1 - δ) * a * dmin / G.vol ≤ ∑ y ∈ A, (G.lazyMatrix ^ t) x y :=
    le_trans (by
      have : (1 - δ) * a * dmin ≤ (1 - δ) * A.card * dmin := by gcongr
      exact div_le_div_of_nonneg_right this hvol.le) hden
  have hb : 0 ≤ b := (Nat.cast_nonneg _).trans hF
  have hnum' : ∑ y ∈ F ∩ A, (G.lazyMatrix ^ t) x y ≤ (1 + δ) * b * dmax / G.vol :=
    hnum.trans (by
      have : (1 + δ) * ((F ∩ A).card : ℝ) * dmax ≤ (1 + δ) * b * dmax := by gcongr
      exact div_le_div_of_nonneg_right this hvol.le)
  calc (∑ y ∈ F ∩ A, (G.lazyMatrix ^ t) x y) / (∑ y ∈ A, (G.lazyMatrix ^ t) x y)
      ≤ ((1 + δ) * b * dmax / G.vol) / ((1 - δ) * a * dmin / G.vol) := by
        gcongr
    _ = _ := by field_simp

/-- **Escape mass after conditioning.**  Conditioned on landing in `A`, the endpoint lands in
`A \ S` with probability at least `((1-δ)/(1+δ)) * (dmin/dmax) * |A \ S| / |A|`. -/
theorem conditioned_escape_mass [Nonempty V] {Φ : ℝ} (hdmin : 0 < dmin)
    (hmin : ∀ x, dmin ≤ G.deg x) (hmax : ∀ x, G.deg x ≤ dmax)
    (hΦ : G.HasConductance Φ) (hΦ1 : Φ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (t : ℕ)
    (ht : 8 / Φ ^ 2 * Real.log (dmax / dmin * Fintype.card V / δ) ≤ t)
    (x : V) (A S : Finset V) (hA : A.Nonempty) :
    (1 - δ) / (1 + δ) * (dmin / dmax) * ((A \ S).card / A.card) ≤
      (∑ y ∈ A \ S, (G.lazyMatrix ^ t) x y) / (∑ y ∈ A, (G.lazyMatrix ^ t) x y) := by
  have hvol := G.vol_pos
  have h1 : 0 < 1 - δ := by linarith
  have h2 : 0 < 1 + δ := by linarith
  have hdmax : 0 < dmax := lt_of_lt_of_le hdmin ((hmin x).trans (hmax x))
  have hAc : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hclose := fun y => G.lazy_walk_multiplicative hdmin hmin hmax hΦ hΦ1 hδ t ht x y
  have hnum := G.sum_ge hmin hδ1 (fun y => (hclose y).1) (A \ S)
  have hden := G.sum_le hmax hδ (fun y => (hclose y).2) A
  have hden_pos : 0 < ∑ y ∈ A, (G.lazyMatrix ^ t) x y := by
    refine Finset.sum_pos (fun y _ => ?_) hA
    have := (hclose y).1
    have := G.stationary_pos y
    nlinarith
  calc (1 - δ) / (1 + δ) * (dmin / dmax) * ((A \ S).card / A.card)
      = ((1 - δ) * (A \ S).card * dmin / G.vol) / ((1 + δ) * A.card * dmax / G.vol) := by
        field_simp
    _ ≤ _ := by
        refine div_le_div₀ (Finset.sum_nonneg (fun y _ => ?_)) hnum hden_pos hden
        have := (hclose y).1
        have := G.stationary_pos y
        nlinarith

end Conditioning

end WeightedGraph

end MeshBricks
