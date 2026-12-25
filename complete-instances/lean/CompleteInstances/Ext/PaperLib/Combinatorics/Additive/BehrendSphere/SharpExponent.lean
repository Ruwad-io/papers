-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/Additive/BehrendSphere/SharpExponent.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`
-- (11 Dec 2026). License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt).
-- Modifications for Lean 4.37.0 / Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`;
-- any other change is marked `-- PORT:` on the line. Original declarations (namespace `PaperLib`) unchanged.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Behrend's Sharp Asymptotic Exponent, Centered Spheres, and Small Roth Numbers

This module refines Mathlib's formalization of Behrend's 1946 lower bound on three-term
arithmetic-progression-free subsets of `{1, ..., N}` (F. A. Behrend, *Proc. Nat. Acad. Sci.
U.S.A.* **32** (1946), 331–332, T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge
University Press, 2006, Section 10.2, Theorem 10.6).

Whereas `Behrend.roth_lower_bound` in Mathlib sets `n = ⌈√(log N)⌉₊` and obtains the constant `4`
in `N * exp (-4 * √(log N)) ≤ rothNumberNat N`, balancing the base-`(2 * d - 1)` digit-loss
exponent `n * log 2` against the sphere-radius pigeonhole loss `(2 / n) * log N` at
`optimalDim N = ⌈√(2 * log N / log 2)⌉₊` achieves Behrend's sharp exponent
`behrendExponent = 2 * √(2 * log 2) ≈ 2.35482 < 5 / 2 < 4`.

## Main declarations

* Sharp Behrend exponent and variational optimality (`\label{def:behrend_exponent}`,
  `\label{prop:behrend_exponent_enclosure}`, `\label{thm:behrend_exponent_variational}`):
  `behrendExponent`, `behrendExponent_def`, `behrendExponent_pos`, `behrendExponent_sq`,
  `two_lt_behrendExponent`, `behrendExponent_lt_five_halves`, `behrendExponent_lt_four`,
  `behrendExponent_tight_enclosure`, `behrendExponent_variational_lower_bound`,
  `behrendExponent_variational_log`, `behrendExponent_variational_eq_iff`,
  `not_exists_smaller_variational_constant`.
* Optimal dimension and digit schedules (`\label{def:behrend_optimal_schedules}`,
  `\label{prop:behrend_optimal_schedules_basic}`):
  `optimalDim`, `optimalDim_def`, `optimalDim_zero`, `optimalDim_one`, `optimalDim_two`,
  `optimalDim_four`, `optimalDim_pos`, `optimalDim_mono`, `optimalDigit`, `optimalDigit_def`,
  `optimalDigit_zero`, `optimalDigit_one`, `optimalDigit_four`, `two_mul_optimalDigit_pow_le`,
  `two_mul_optimalDigit_sub_one_pow_le`.
* Tao–Vu Theorem 10.6 and subpolynomial dominance (`\label{thm:behrend_sharp_asymptotic}`,
  `\label{cor:behrend_power_saving}`):
  `eventually_behrend_sharp_subset_Icc`, `eventually_behrend_sharp_lower_bound`,
  `tendsto_rothNumberNat_div_rpow_atTop`, `eventually_rpow_le_rothNumberNat`.
* Centered spheres and `4×` pigeonhole improvement (`\label{def:centered_sphere}`,
  `\label{prop:centered_sq_dist_congruence}`, `\label{thm:centered_sphere_bound}`):
  `centeredSqDist`, `centeredSqDist_def`, `centeredSqDist_zero_dim`, `centeredSqDist_nonneg`,
  `centeredSqDist_le_of_mem_box`, `centeredSqDist_emod_four`,
  `centeredSqDist_emod_eight_of_odd`, `card_image_centeredSqDist_box_le`, `centeredSphere`,
  `centeredSphere_def`, `mem_centeredSphere`, `centeredSphere_subset_box`,
  `centeredSphere_zero_right`, `threeAPFree_centeredSphere`,
  `threeAPFree_image_centeredSphere`, `card_centeredSphere_le_rothNumberNat`,
  `exists_large_centeredSphere`, `centered_bound_aux`.
* Exact small Roth numbers, `(2, 2)` centered witness, and sphere-encoding sharpness
  (`\label{thm:small_roth_numbers}`, `\label{thm:uncentered_sphere_sharpness}`):
  `rothNumberNat_one`, `rothNumberNat_two`, `rothNumberNat_three`, `rothNumberNat_four`,
  `rothNumberNat_five`, `rothNumberNat_six`, `rothNumberNat_seven`, `rothNumberNat_eight`,
  `rothNumberNat_nine`, `card_centeredSphere_two_two_two`,
  `image_map_centeredSphere_two_two_two`, `card_uncentered_sphere_two_two_le`,
  `card_sphere_le_pow_pred`, `card_sphere_box_encoding_bound`,
  `card_sphere_lt_rpow_of_fixed_digit`.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators Pointwise

namespace Additive.SharpExponent

/-! ### 1. Behrend's Sharp Constant and AM-GM Variational Sharpness -/

/-- Behrend's sharp asymptotic exponent `2 * √(2 * log 2) ≈ 2.35482` governing the lower bound
`N * exp (-(behrendExponent + o(1)) * √(log N)) ≤ rothNumberNat N` (Behrend 1946, Tao–Vu
Theorem 10.6). -/
noncomputable def behrendExponent : ℝ := 2 * Real.sqrt (2 * Real.log 2)

/-- Definitional unfolding of `behrendExponent`. -/
theorem behrendExponent_def : behrendExponent = 2 * Real.sqrt (2 * Real.log 2) := rfl

/-- `behrendExponent` is strictly positive. -/
theorem behrendExponent_pos : 0 < behrendExponent := by
  rw [behrendExponent_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- The square of `behrendExponent` equals `8 * log 2`. -/
theorem behrendExponent_sq : behrendExponent ^ 2 = 8 * Real.log 2 := by
  rw [behrendExponent_def, mul_pow,
    Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)]
  ring

/-- Lower rational enclosure `2 < behrendExponent`. -/
theorem two_lt_behrendExponent : 2 < behrendExponent := by
  have hpos : 0 ≤ behrendExponent := behrendExponent_pos.le
  have hsq : (2 : ℝ) ^ 2 < behrendExponent ^ 2 := by
    linarith [behrendExponent_sq, Real.log_two_gt_d9]
  nlinarith [sq_nonneg (behrendExponent - 2)]

/-- Upper rational enclosure `behrendExponent < 5 / 2`. -/
theorem behrendExponent_lt_five_halves : behrendExponent < 5 / 2 := by
  have hpos : 0 < behrendExponent := behrendExponent_pos
  have hsq : behrendExponent ^ 2 < (5 / 2 : ℝ) ^ 2 := by
    linarith [behrendExponent_sq, Real.log_two_lt_d9]
  nlinarith [sq_nonneg (5 / 2 - behrendExponent)]

/-- `behrendExponent` is strictly smaller than the constant `4` appearing in Mathlib's
`Behrend.roth_lower_bound`. -/
theorem behrendExponent_lt_four : behrendExponent < 4 := by
  linarith [behrendExponent_lt_five_halves]

/-- Two-decimal tight rational enclosure `2.35 < behrendExponent < 2.36`. -/
theorem behrendExponent_tight_enclosure :
    235 / 100 < behrendExponent ∧ behrendExponent < 236 / 100 := by
  have hpos : 0 < behrendExponent := behrendExponent_pos
  have hsq_gt : (235 / 100 : ℝ) ^ 2 < behrendExponent ^ 2 := by
    linarith [behrendExponent_sq, Real.log_two_gt_d9]
  have hsq_lt : behrendExponent ^ 2 < (236 / 100 : ℝ) ^ 2 := by
    linarith [behrendExponent_sq, Real.log_two_lt_d9]
  exact ⟨by nlinarith [sq_nonneg (behrendExponent - 235 / 100)],
    by nlinarith [sq_nonneg (236 / 100 - behrendExponent)]⟩

/-- **AM-GM variational lower bound for `behrendExponent`**: balancing the digit-encoding cost
`t * log 2` against the sphere-radius pigeonhole cost `2 * y / t` over `t > 0` is bounded below
by `behrendExponent * √y` for every `y ≥ 0`. -/
theorem behrendExponent_variational_lower_bound {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    behrendExponent * Real.sqrt y ≤ t * Real.log 2 + 2 * y / t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq_a : (Real.sqrt (t * Real.log 2)) ^ 2 = t * Real.log 2 := Real.sq_sqrt (by positivity)
  have hsq_b : (Real.sqrt (2 * y / t)) ^ 2 = 2 * y / t := Real.sq_sqrt (by positivity)
  have hprod :
      2 * (Real.sqrt (t * Real.log 2) * Real.sqrt (2 * y / t)) =
        behrendExponent * Real.sqrt y := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : t * Real.log 2 * (2 * y / t) = (2 * Real.log 2) * y := by field_simp [ht.ne']
    rw [hmul, Real.sqrt_mul (by positivity), ← mul_assoc, ← behrendExponent_def]
  have hdiff : 0 ≤ (Real.sqrt (t * Real.log 2) - Real.sqrt (2 * y / t)) ^ 2 := sq_nonneg _
  linarith [show (Real.sqrt (t * Real.log 2) - Real.sqrt (2 * y / t)) ^ 2 =
    (Real.sqrt (t * Real.log 2)) ^ 2 + (Real.sqrt (2 * y / t)) ^ 2 -
      2 * (Real.sqrt (t * Real.log 2) * Real.sqrt (2 * y / t)) by ring]

/-- Specialization of the variational lower bound to `y = log N` for arbitrary `N : ℕ`. -/
theorem behrendExponent_variational_log (N : ℕ) {t : ℝ} (ht : 0 < t) :
    behrendExponent * Real.sqrt (Real.log N) ≤ t * Real.log 2 + 2 * Real.log N / t := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [Nat.cast_zero, Real.log_zero, Real.sqrt_zero, mul_zero, zero_div, add_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
    exact behrendExponent_variational_lower_bound ht (Real.log_nonneg hN1)

/-- Equality holds in `behrendExponent_variational_lower_bound` if and only if
`t = √(2 * y / log 2)`, motivating `optimalDim`. -/
theorem behrendExponent_variational_eq_iff {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    t * Real.log 2 + 2 * y / t = behrendExponent * Real.sqrt y ↔
      t = Real.sqrt (2 * y / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : 0 ≤ t * Real.log 2 := by positivity
  have hb : 0 ≤ 2 * y / t := by positivity
  have hprod :
      2 * (Real.sqrt (t * Real.log 2) * Real.sqrt (2 * y / t)) =
        behrendExponent * Real.sqrt y := by
    rw [← Real.sqrt_mul ha]
    have hmul : t * Real.log 2 * (2 * y / t) = (2 * Real.log 2) * y := by field_simp [ht.ne']
    rw [hmul, Real.sqrt_mul (by positivity), ← mul_assoc, ← behrendExponent_def]
  have hident :
      t * Real.log 2 + 2 * y / t - behrendExponent * Real.sqrt y =
        (Real.sqrt (t * Real.log 2) - Real.sqrt (2 * y / t)) ^ 2 := by
    rw [← hprod, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  constructor
  · intro heq
    have hsq0 : (Real.sqrt (t * Real.log 2) - Real.sqrt (2 * y / t)) ^ 2 = 0 := by linarith
    have hsqrt_eq : Real.sqrt (t * Real.log 2) = Real.sqrt (2 * y / t) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hinner_eq : t * Real.log 2 = 2 * y / t := by
      rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb, hsqrt_eq]
    have htsq : t ^ 2 = 2 * y / Real.log 2 := by
      field_simp [ht.ne', hlog2.ne'] at hinner_eq ⊢
      linarith
    rw [← htsq, Real.sqrt_sq ht.le]
  · intro ht_eq
    have htsq : t ^ 2 = 2 * y / Real.log 2 := by rw [ht_eq, Real.sq_sqrt (by positivity)]
    have hinner_eq : t * Real.log 2 = 2 * y / t := by
      field_simp [ht.ne', hlog2.ne'] at htsq ⊢
      linarith
    have hdiff0 : Real.sqrt (t * Real.log 2) - Real.sqrt (2 * y / t) = 0 := by
      rw [hinner_eq, sub_self]
    linarith [show (Real.sqrt (t * Real.log 2) - Real.sqrt (2 * y / t)) ^ 2 = 0 by
      rw [hdiff0, sq, mul_zero]]

/-- **Variational sharpness counterexample**: for every `C < behrendExponent` and every integer
`N ≥ 2`, no positive scale `t > 0` satisfies `t * log 2 + 2 * log N / t ≤ C * √(log N)`. -/
theorem not_exists_smaller_variational_constant (C : ℝ) (hC : C < behrendExponent)
    {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ t : ℝ, 0 < t ∧ t * Real.log 2 + 2 * Real.log N / t ≤ C * Real.sqrt (Real.log N) := by
  rintro ⟨t, ht, hle⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hN)
  linarith [behrendExponent_variational_log N ht,
    mul_lt_mul_of_pos_right hC (Real.sqrt_pos.mpr (Real.log_pos hN1))]

/-! ### 2. Optimal Dimension and Digit Schedules -/

/-- Optimal Euclidean dimension `n(N) = ⌈√(2 * log N / log 2)⌉₊` minimizing the combined digit
and sphere-pigeonhole loss in Behrend's construction. -/
noncomputable def optimalDim (N : ℕ) : ℕ := ⌈Real.sqrt (2 * Real.log N / Real.log 2)⌉₊

/-- Definitional unfolding of `optimalDim`. -/
theorem optimalDim_def (N : ℕ) : optimalDim N = ⌈Real.sqrt (2 * Real.log N / Real.log 2)⌉₊ := rfl

/-- At `N = 0`, `optimalDim 0 = 0`. -/
@[simp] theorem optimalDim_zero : optimalDim 0 = 0 := by simp [optimalDim_def]

/-- At `N = 1`, `optimalDim 1 = 0`. -/
@[simp] theorem optimalDim_one : optimalDim 1 = 0 := by simp [optimalDim_def]

/-- At `N = 2`, `optimalDim 2 = 2` since `√(2 * log 2 / log 2) = √2 ∈ (1, 2]`. -/
@[simp] theorem optimalDim_two : optimalDim 2 = 2 := by
  rw [optimalDim_def, Nat.cast_two, mul_div_cancel_right₀ 2 (Real.log_pos one_lt_two).ne']
  refine (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr ⟨?_, ?_⟩
  · push_cast
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · push_cast
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- At `N = 4`, `optimalDim 4 = 2` since `√(2 * log 4 / log 2) = √4 = 2`. -/
@[simp] theorem optimalDim_four : optimalDim 4 = 2 := by
  rw [optimalDim_def, Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
    Real.log_pow, Nat.cast_two]
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hdiv : 2 * (2 * Real.log 2) / Real.log 2 = (2 : ℝ) ^ 2 := by field_simp [hlog2]
  rw [hdiv, Real.sqrt_sq (by norm_num)]
  exact Nat.ceil_natCast 2

/-- For every `N ≥ 2`, `optimalDim N` is strictly positive. -/
theorem optimalDim_pos {N : ℕ} (hN : 2 ≤ N) : 0 < optimalDim N := by
  rw [optimalDim_def, Nat.ceil_pos, Real.sqrt_pos]
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hN)
  exact div_pos (mul_pos zero_lt_two (Real.log_pos hN1)) (Real.log_pos one_lt_two)

/-- `optimalDim` is monotone on `ℕ`. -/
theorem optimalDim_mono : Monotone optimalDim := by
  intro M N hMN
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · rw [optimalDim_def, optimalDim_def]
    have hlog_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)) (Nat.cast_le.mpr hMN)
    exact Nat.ceil_mono (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le zero_le_two) (Real.log_pos one_lt_two).le))

/-- Optimal box side-length `d(N) = ⌊N ^ (1 / optimalDim N) / 2⌋₊` paired with `optimalDim N`. -/
noncomputable def optimalDigit (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (optimalDim N : ℝ)⁻¹ / 2⌋₊

/-- Definitional unfolding of `optimalDigit`. -/
theorem optimalDigit_def (N : ℕ) : optimalDigit N = ⌊(N : ℝ) ^ (optimalDim N : ℝ)⁻¹ / 2⌋₊ := rfl

/-- At `N = 0`, `optimalDigit 0 = 0`. -/
@[simp] theorem optimalDigit_zero : optimalDigit 0 = 0 := by
  rw [optimalDigit_def, optimalDim_zero, Nat.cast_zero, inv_zero, Real.rpow_zero]
  exact Nat.floor_eq_zero.mpr (by norm_num)

/-- At `N = 1`, `optimalDigit 1 = 0`. -/
@[simp] theorem optimalDigit_one : optimalDigit 1 = 0 := by
  rw [optimalDigit_def, optimalDim_one, Nat.cast_zero, inv_zero, Real.rpow_zero]
  exact Nat.floor_eq_zero.mpr (by norm_num)

/-- At `N = 4`, `optimalDigit 4 = 1`. -/
@[simp] theorem optimalDigit_four : optimalDigit 4 = 1 := by
  rw [optimalDigit_def, optimalDim_four, Nat.cast_ofNat, Nat.cast_two]
  have hrpow : (4 : ℝ) ^ (2 : ℝ)⁻¹ = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrpow, div_self two_ne_zero]
  exact Nat.floor_one

/-- For `N ≥ 2`, `(2 * optimalDigit N) ^ optimalDim N ≤ N`. -/
theorem two_mul_optimalDigit_pow_le {N : ℕ} (hN : 2 ≤ N) :
    (2 * optimalDigit N) ^ optimalDim N ≤ N := by
  have hn_ne : (optimalDim N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (optimalDim_pos hN).ne'
  suffices hreal : (((2 * optimalDigit N) ^ optimalDim N : ℕ) : ℝ) ≤ (N : ℝ) from
    Nat.cast_le.mp hreal
  push_cast
  have h2d : 2 * (optimalDigit N : ℝ) ≤ (N : ℝ) ^ (optimalDim N : ℝ)⁻¹ := by
    rw [← le_div_iff₀' zero_lt_two, optimalDigit_def]
    exact Nat.floor_le (by positivity)
  rw [← Real.rpow_natCast]
  calc (2 * (optimalDigit N : ℝ)) ^ (optimalDim N : ℝ)
      ≤ ((N : ℝ) ^ (optimalDim N : ℝ)⁻¹) ^ (optimalDim N : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2d (Nat.cast_nonneg _)
    _ = (N : ℝ) ^ ((optimalDim N : ℝ)⁻¹ * (optimalDim N : ℝ)) :=
        (Real.rpow_mul (Nat.cast_nonneg _) _ _).symm
    _ = (N : ℝ) := by rw [inv_mul_cancel₀ hn_ne, Real.rpow_one]

/-- Base-`(2 * optimalDigit N - 1)` encoding bound `(2 * optimalDigit N - 1) ^ optimalDim N ≤ N`
for every `N ≥ 2`. -/
theorem two_mul_optimalDigit_sub_one_pow_le {N : ℕ} (hN : 2 ≤ N) :
    (2 * optimalDigit N - 1) ^ optimalDim N ≤ N :=
  (Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans (two_mul_optimalDigit_pow_le hN)

/-! ### 3. Tao–Vu Theorem 10.6: Sharp Asymptotic Behrend Bound and Subpolynomial Decay -/

private lemma log_le_two_mul_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  linarith

private lemma exp_neg_mul_half_lt_floor {x δ : ℝ} (hδ : 0 < δ)
    (hx : 2 / (1 - Real.exp (-δ)) ≤ x) :
    x * Real.exp (-(Real.log 2 + δ)) < (⌊x / 2⌋₊ : ℝ) := by
  have hexp_lt_one : Real.exp (-δ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hprod : 2 ≤ x * (1 - Real.exp (-δ)) := (div_le_iff₀ (sub_pos.mpr hexp_lt_one)).mp hx
  have hrew : x * Real.exp (-(Real.log 2 + δ)) = Real.exp (-δ) * (x / 2) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two]
    ring
  have hle_sub : Real.exp (-δ) * (x / 2) ≤ x / 2 - 1 := by linarith
  exact hrew.trans_lt (hle_sub.trans_lt (Nat.sub_one_lt_floor (x / 2)))

private lemma two_div_c_add_log_two_mul_c :
    2 / Real.sqrt (2 / Real.log 2) + Real.log 2 * Real.sqrt (2 / Real.log 2) =
      behrendExponent := by
  set c := Real.sqrt (2 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hcsq : c ^ 2 = 2 / Real.log 2 := Real.sq_sqrt (by positivity)
  have hlhs_pos : 0 < 2 / c + Real.log 2 * c := by positivity
  have hrhs_pos : 0 < behrendExponent := behrendExponent_pos
  have hsq_eq : (2 / c + Real.log 2 * c) ^ 2 = behrendExponent ^ 2 := by
    rw [behrendExponent_sq]
    have h1 : (2 / c + Real.log 2 * c) ^ 2 =
        4 / c ^ 2 + 4 * Real.log 2 + Real.log 2 ^ 2 * c ^ 2 := by
      field_simp [hc_pos.ne']
      ring
    rw [h1, hcsq]
    field_simp [hlog2.ne']
    ring
  nlinarith [sq_nonneg (2 / c + Real.log 2 * c - behrendExponent)]

private lemma threeAPFree_image_succ (T : Finset ℕ) (hT : ThreeAPFree (T : Set ℕ)) :
    ThreeAPFree ((T.image (· + 1)) : Set ℕ) := by
  rw [coe_image]
  rintro _ ⟨a₀, ha₀, rfl⟩ _ ⟨b₀, hb₀, rfl⟩ _ ⟨c₀, hc₀, rfl⟩ habc
  dsimp at habc ⊢
  have hsum : a₀ + c₀ = b₀ + b₀ := by omega
  rw [hT ha₀ hb₀ hc₀ hsum]

/-- Constructive sharp Behrend sphere witness on `{1, ..., N}`: for every `ε > 0`, all
sufficiently large `N` contain a `3`-AP-free subset `S ⊆ Finset.Icc 1 N` constructed by shifting a
Behrend sphere image at `(optimalDim N, optimalDigit N)` with
`N * exp (-(behrendExponent + ε) * √(log N)) ≤ #S`. -/
theorem eventually_behrend_sharp_subset_Icc {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ ThreeAPFree (S : Set ℕ) ∧
        (N : ℝ) * Real.exp (-(behrendExponent + ε) * Real.sqrt (Real.log N)) ≤ (#S : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := Real.sqrt (2 / Real.log 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let δ : ℝ := ε / (3 * c)
  have hδ_pos : 0 < δ := by positivity
  have hexp_lt_one : Real.exp (-δ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  let Kd : ℝ := 2 / (1 - Real.exp (-δ))
  have hKd_pos : 0 < Kd := div_pos zero_lt_two (sub_pos.mpr hexp_lt_one)
  let L₀ : ℝ :=
    max 1 (max (3 / c)
      (max (2 * c * max 1 (Real.log Kd))
        (max (3 * (Real.log 2 + δ) / ε) (72 * c / ε ^ 2))))
  have hL₀_ge_one : 1 ≤ L₀ := le_max_left _ _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀_ge_one
  refine ⟨⌈Real.exp (L₀ ^ 2)⌉₊, fun N hN ↦ ?_⟩
  have hN_ge_exp : Real.exp (L₀ ^ 2) ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have hexp_gt_two : 2 < Real.exp (L₀ ^ 2) := by
    have hexp1 : Real.exp 1 ≤ Real.exp (L₀ ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_one_gt_d9]
  have hN_gt_two_real : (2 : ℝ) < (N : ℝ) := lt_of_lt_of_le hexp_gt_two hN_ge_exp
  have hN_ge_two : 2 ≤ N := by
    have hlt : 2 < N := by exact_mod_cast hN_gt_two_real
    omega
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hlogN_ge_sq : L₀ ^ 2 ≤ Real.log (N : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at hlog
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) hlogN_ge_sq
  let L : ℝ := Real.sqrt (Real.log (N : ℝ))
  have hL_ge_L₀ : L₀ ≤ L := by
    have hs := Real.sqrt_le_sqrt hlogN_ge_sq
    rwa [Real.sqrt_sq hL₀_pos.le] at hs
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL_ge_L₀
  have hLsq : L ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt hlogN_pos.le
  have htail1 : max (3 / c)
      (max (2 * c * max 1 (Real.log Kd))
        (max (3 * (Real.log 2 + δ) / ε) (72 * c / ε ^ 2))) ≤ L :=
    (le_max_right 1 _).trans hL_ge_L₀
  have hL_ge1 : 3 / c ≤ L := (le_max_left _ _).trans htail1
  have htail2 := (le_max_right (3 / c) _).trans htail1
  have hL_ge2 : 2 * c * max 1 (Real.log Kd) ≤ L := (le_max_left _ _).trans htail2
  have htail3 := (le_max_right (2 * c * max 1 (Real.log Kd)) _).trans htail2
  have hL_ge3 : 3 * (Real.log 2 + δ) / ε ≤ L := (le_max_left _ _).trans htail3
  have hL_ge4 : 72 * c / ε ^ 2 ≤ L := (le_max_right _ _).trans htail3
  let n : ℕ := optimalDim N
  let d : ℕ := optimalDigit N
  have hsqrt_arg : Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) = c * L := by
    rw [show 2 * Real.log (N : ℝ) / Real.log 2 = (2 / Real.log 2) * Real.log (N : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  have hcL_ge_three : 3 ≤ c * L := by linarith [(div_le_iff₀ hc_pos).mp hL_ge1]
  have hn_ge_cL : c * L ≤ (n : ℝ) := by
    simpa [n, optimalDim_def, hsqrt_arg] using Nat.le_ceil (Real.sqrt (2 * Real.log N / Real.log 2))
  have hn_lt_cL_one : (n : ℝ) < c * L + 1 := by
    simpa [n, optimalDim_def, hsqrt_arg] using
      Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * Real.log N / Real.log 2))
  have hn_ge_three : 3 ≤ n := by exact_mod_cast (le_trans hcL_ge_three hn_ge_cL)
  have hn_pos_real : 0 < (n : ℝ) := by linarith
  have hn_le_2cL : (n : ℝ) ≤ 2 * c * L := by linarith
  let x : ℝ := (N : ℝ) ^ (n : ℝ)⁻¹
  have hx_eq_exp : x = Real.exp (Real.log (N : ℝ) / (n : ℝ)) := by
    dsimp [x]
    rw [Real.rpow_def_of_pos hN_pos, div_eq_mul_inv]
  have hlog_x_ge : Real.log Kd ≤ Real.log (N : ℝ) / (n : ℝ) := by
    have hstep1 : L / (2 * c) ≤ Real.log (N : ℝ) / (n : ℝ) := by
      rw [← hLsq, div_le_div_iff₀ (by positivity) hn_pos_real]
      linarith [mul_le_mul_of_nonneg_left hn_le_2cL hL_pos.le]
    have hmax : max 1 (Real.log Kd) ≤ L / (2 * c) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact ((le_max_right 1 (Real.log Kd)).trans hmax).trans hstep1
  have hx_ge_Kd : Kd ≤ x := by
    rw [hx_eq_exp, ← Real.exp_log hKd_pos]
    exact Real.exp_le_exp.mpr hlog_x_ge
  have hd_gt : x * Real.exp (-(Real.log 2 + δ)) < (d : ℝ) :=
    exp_neg_mul_half_lt_floor hδ_pos hx_ge_Kd
  have hd_pos_real : 0 < (d : ℝ) := lt_of_le_of_lt (by positivity) hd_gt
  have hd_pos : 0 < d := Nat.cast_pos.mp hd_pos_real
  obtain ⟨k, hk_card⟩ := Behrend.exists_large_sphere n d
  let T : Finset ℕ := (Behrend.sphere n d k).image (Behrend.map (2 * d - 1))
  let S : Finset ℕ := T.image (· + 1)
  have hT_inj : Set.InjOn (Behrend.map (2 * d - 1)) (Behrend.sphere n d k : Set (Fin n → ℕ)) := by
    refine Behrend.map_injOn.mono (fun u hu ↦ ?_)
    intro i
    have hui : u i < d := Behrend.mem_box.mp (Behrend.sphere_subset_box hu) i
    change u i < 2 * d - 1
    omega
  have hS_card : #S = #(Behrend.sphere n d k) :=
    (card_image_of_injOn (fun _ _ _ _ hab ↦ Nat.succ.inj hab)).trans (card_image_of_injOn hT_inj)
  have hS_sub : S ⊆ Finset.Icc 1 N := by
    intro z hz
    rcases mem_image.mp hz with ⟨y, hy, rfl⟩
    rcases mem_image.mp hy with ⟨u, hu, rfl⟩
    have hle := Behrend.map_le_of_mem_box (Behrend.sphere_subset_box hu)
    obtain ⟨d', hd'_eq⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    have hlt_pow : Behrend.map (2 * d - 1) u < (2 * d - 1) ^ n := by
      rw [hd'_eq, show 2 * (d' + 1) - 1 = 2 * d' + 1 by omega] at hle ⊢
      exact hle.trans_lt (Behrend.sum_lt (n := n) (d := d'))
    have hyN : Behrend.map (2 * d - 1) u < N :=
      hlt_pow.trans_le (two_mul_optimalDigit_sub_one_pow_le hN_ge_two)
    rw [Finset.mem_Icc]
    omega
  refine ⟨S, hS_sub, threeAPFree_image_succ T Behrend.threeAPFree_image_sphere, ?_⟩
  rw [hS_card]
  have hcard_ge_aux : ((d : ℝ) ^ (n - 2)) / (n : ℝ) ≤ (#(Behrend.sphere n d k) : ℝ) := by
    have hd_pow_eq :
        ((d ^ n : ℕ) : ℝ) / ((n * d ^ 2 : ℕ) : ℝ) = ((d : ℝ) ^ (n - 2)) / (n : ℝ) := by
      push_cast
      rw [mul_comm (n : ℝ), ← div_div, pow_sub₀ (d : ℝ) hd_pos_real.ne' (by omega),
        ← div_eq_mul_inv]
    rwa [← hd_pow_eq]
  have hbase_exp_eq :
      (x * Real.exp (-(Real.log 2 + δ))) ^ (n - 2) / (n : ℝ) =
        Real.exp (((n - 2 : ℕ) : ℝ) * (Real.log (N : ℝ) / (n : ℝ) - (Real.log 2 + δ)) -
          Real.log (n : ℝ)) := by
    symm
    rw [Real.exp_sub, Real.exp_log hn_pos_real, Real.exp_nat_mul, sub_eq_add_neg,
      Real.exp_add, ← hx_eq_exp]
  have h2log_term : 2 * Real.log (N : ℝ) / (n : ℝ) ≤ (2 / c) * L := by
    rw [← hLsq, div_le_iff₀ hn_pos_real]
    have hmul : (2 / c) * L * (c * L) ≤ (2 / c) * L * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn_ge_cL (by positivity)
    have hcancel : (2 / c) * L * (c * L) = 2 * L ^ 2 := by field_simp [hc_pos.ne']
    linarith
  have herr1 : δ * c * L = (ε / 3) * L := by
    dsimp [δ]
    field_simp [hc_pos.ne']
  have herr2 : Real.log 2 + δ ≤ (ε / 3) * L := by linarith [(div_le_iff₀ hε).mp hL_ge3]
  have herr3 : Real.log (n : ℝ) ≤ (ε / 3) * L := by
    have hlog_n : Real.log (n : ℝ) ≤ 2 * Real.sqrt (2 * c * L) :=
      (log_le_two_mul_sqrt_of_pos hn_pos_real).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn_le_2cL) zero_le_two)
    have hsq_bound : (2 * Real.sqrt (2 * c * L)) ^ 2 ≤ ((ε / 3) * L) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (sq_pos_of_pos hε)).mp hL_ge4) hL_pos.le
      linarith
    nlinarith [sq_nonneg ((ε / 3) * L - 2 * Real.sqrt (2 * c * L))]
  have hsum_loss :
      2 * Real.log (N : ℝ) / (n : ℝ) + (Real.log 2 + δ) * (n : ℝ) + Real.log (n : ℝ) ≤
        (behrendExponent + ε) * L := by
    have hn_term : (Real.log 2 + δ) * (n : ℝ) ≤
        (Real.log 2 * c) * L + (δ * c * L) + (Real.log 2 + δ) := by
      have hmul := mul_le_mul_of_nonneg_left hn_lt_cL_one.le (by positivity : 0 ≤ Real.log 2 + δ)
      linarith [show (Real.log 2 + δ) * (c * L + 1) =
        (Real.log 2 * c) * L + (δ * c * L) + (Real.log 2 + δ) by ring]
    have hmain_c : (2 / c + Real.log 2 * c) * L = behrendExponent * L := by
      rw [show c = Real.sqrt (2 / Real.log 2) from rfl, two_div_c_add_log_two_mul_c]
    linarith
  have hexp_arg_ge :
      Real.log (N : ℝ) - (behrendExponent + ε) * L ≤
        ((n - 2 : ℕ) : ℝ) * (Real.log (N : ℝ) / (n : ℝ) - (Real.log 2 + δ)) -
          Real.log (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    have hsplit :
        ((n : ℝ) - 2) * (Real.log (N : ℝ) / (n : ℝ) - (Real.log 2 + δ)) =
          Real.log (N : ℝ) - 2 * Real.log (N : ℝ) / (n : ℝ) -
            (Real.log 2 + δ) * (n : ℝ) + 2 * (Real.log 2 + δ) := by
      field_simp [hn_pos_real.ne']
      ring
    linarith [show 0 ≤ 2 * (Real.log 2 + δ) by positivity]
  have htarget_eq :
      (N : ℝ) * Real.exp (-(behrendExponent + ε) * L) =
        Real.exp (Real.log (N : ℝ) - (behrendExponent + ε) * L) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hN_pos, neg_mul]
  calc (N : ℝ) * Real.exp (-(behrendExponent + ε) * L)
      = Real.exp (Real.log (N : ℝ) - (behrendExponent + ε) * L) := htarget_eq
    _ ≤ Real.exp (((n - 2 : ℕ) : ℝ) * (Real.log (N : ℝ) / (n : ℝ) - (Real.log 2 + δ)) -
          Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_arg_ge
    _ = (x * Real.exp (-(Real.log 2 + δ))) ^ (n - 2) / (n : ℝ) := hbase_exp_eq.symm
    _ ≤ ((d : ℝ) ^ (n - 2)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd_gt.le _) hn_pos_real.le
    _ ≤ (#(Behrend.sphere n d k) : ℝ) := hcard_ge_aux

/-- **Tao–Vu Theorem 10.6 (Sharp Asymptotic Behrend Theorem)**: for every `ε > 0`, there exists
`N₀ : ℕ` such that for every `N ≥ N₀`, both
`N * exp (-(behrendExponent + ε) * √(log N)) ≤ rothNumberNat N` and there exists a constructive
subset `S ⊆ Finset.Icc 1 N` that is `ThreeAPFree` of cardinality at least
`N * exp (-(behrendExponent + ε) * √(log N))`. -/
theorem eventually_behrend_sharp_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (N : ℝ) * Real.exp (-(behrendExponent + ε) * Real.sqrt (Real.log N)) ≤
        (rothNumberNat N : ℝ) ∧
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ ThreeAPFree (S : Set ℕ) ∧
        (N : ℝ) * Real.exp (-(behrendExponent + ε) * Real.sqrt (Real.log N)) ≤ (#S : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_behrend_sharp_subset_Icc hε
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ := hN₀ N ((le_max_right 1 N₀).trans hN)
  have hshift_sub : S.image (· - 1) ⊆ Finset.range N := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨z, hz, rfl⟩
    have hz_Icc := Finset.mem_Icc.mp (hS_sub hz)
    rw [Finset.mem_range]
    omega
  have hshift_inj : Set.InjOn (· - 1) (S : Set ℕ) := fun a ha b hb hab ↦ by
    have ha1 := (Finset.mem_Icc.mp (hS_sub ha)).1
    have hb1 := (Finset.mem_Icc.mp (hS_sub hb)).1
    dsimp at hab
    omega
  have hshift_free : ThreeAPFree ((S.image (· - 1)) : Set ℕ) := by
    rw [coe_image]
    rintro _ ⟨a₀, ha₀, rfl⟩ _ ⟨b₀, hb₀, rfl⟩ _ ⟨c₀, hc₀, rfl⟩ habc
    have ha1 := (Finset.mem_Icc.mp (hS_sub ha₀)).1
    have hb1 := (Finset.mem_Icc.mp (hS_sub hb₀)).1
    have hc1 := (Finset.mem_Icc.mp (hS_sub hc₀)).1
    dsimp at habc ⊢
    rw [hS_free ha₀ hb₀ hc₀ (by omega)]
  have hcard_le_roth : #S ≤ rothNumberNat N := by
    rw [← card_image_of_injOn hshift_inj]
    exact hshift_free.le_addRothNumber hshift_sub
  exact ⟨hS_card.trans (Nat.cast_le.mpr hcard_le_roth), S, hS_sub, hS_free, hS_card⟩

/-- **Power-saving dominance**: for every `η > 0`, `rothNumberNat N / N ^ (1 - η) → ∞` as
`N → ∞`, ruling out every polynomial saving `O(N ^ (1 - η))` in Roth's theorem. -/
theorem tendsto_rothNumberNat_div_rpow_atTop {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ (rothNumberNat N : ℝ) / (N : ℝ) ^ (1 - η)) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  let L₀ : ℝ := max 1 (max (8 / η) (2 * max 0 B / η))
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [eventually_atTop]
  refine ⟨⌈Real.exp (L₀ ^ 2)⌉₊, fun N hN ↦ ?_⟩
  have hN_ge_exp : Real.exp (L₀ ^ 2) ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have hN_pos : 0 < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_ge_exp
  have hlog_ge : L₀ ^ 2 ≤ Real.log (N : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos _) hN_ge_exp
  let L : ℝ := Real.sqrt (Real.log (N : ℝ))
  have hL_ge : L₀ ≤ L := by simpa [Real.sqrt_sq hL₀_pos.le] using Real.sqrt_le_sqrt hlog_ge
  have hL_ge_one : 1 ≤ L := (le_max_left 1 _).trans hL_ge
  have hL_ge_8 : 8 / η ≤ L := (le_max_left _ _).trans ((le_max_right 1 _).trans hL_ge)
  have hL_ge_B : 2 * max 0 B / η ≤ L := (le_max_right _ _).trans ((le_max_right 1 _).trans hL_ge)
  have hLsq : L ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (le_trans (sq_nonneg _) hlog_ge)
  have hquot_eq :
      (N : ℝ) * Real.exp (-4 * L) / (N : ℝ) ^ (1 - η) = Real.exp (η * L ^ 2 - 4 * L) := by
    rw [show (N : ℝ) * Real.exp (-4 * L) = Real.exp (Real.log (N : ℝ) + -4 * L) by
      rw [Real.exp_add, Real.exp_log hN_pos], Real.rpow_def_of_pos hN_pos, ← Real.exp_sub, ← hLsq]
    congr 1
    ring
  have hexp_ge_B : B ≤ Real.exp (η * L ^ 2 - 4 * L) := by
    have hhalf : η * L / 2 ≤ η * L - 4 := by linarith [(div_le_iff₀ hη).mp hL_ge_8]
    have hmaxB : max 0 B ≤ η * L / 2 := by linarith [(div_le_iff₀ hη).mp hL_ge_B]
    have h1 : 1 * (η * L / 2) ≤ L * (η * L - 4) :=
      mul_le_mul hL_ge_one hhalf (by positivity) (by linarith)
    linarith [le_max_right 0 B, show L * (η * L - 4) = η * L ^ 2 - 4 * L by ring,
      Real.add_one_le_exp (η * L ^ 2 - 4 * L)]
  exact hexp_ge_B.trans (hquot_eq.symm.trans_le
    (div_le_div_of_nonneg_right Behrend.roth_lower_bound
      (Real.rpow_pos_of_pos hN_pos (1 - η)).le))

/-- For every `η > 0`, `(N : ℝ) ^ (1 - η) ≤ rothNumberNat N` holds for all sufficiently large
`N : ℕ`. -/
theorem eventually_rpow_le_rothNumberNat {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) ^ (1 - η) ≤ (rothNumberNat N : ℝ) := by
  have hev := (tendsto_atTop.mp (tendsto_rothNumberNat_div_rpow_atTop hη)) 1
  rw [eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  refine ⟨max 1 N₁, fun N hN ↦ ?_⟩
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 N₁).trans hN)
  have hrpow_pos : 0 < (N : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos hN_pos _
  simpa using (le_div_iff₀ hrpow_pos).mp (hN₁ N ((le_max_right 1 N₁).trans hN))

/-! ### 4. Centered Sphere Improvement and `4×` Pigeonhole Reduction -/

/-- Centered doubled squared Euclidean distance `∑ i : Fin n, (2 * x_i - (d - 1)) ^ 2` from the
center `((d - 1) / 2, ..., (d - 1) / 2)` of `Behrend.box n d`. -/
def centeredSqDist (n d : ℕ) (x : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, (2 * (x i : ℤ) - ((d : ℤ) - 1)) ^ 2

/-- Definitional unfolding of `centeredSqDist`. -/
theorem centeredSqDist_def (n d : ℕ) (x : Fin n → ℕ) :
    centeredSqDist n d x = ∑ i : Fin n, (2 * (x i : ℤ) - ((d : ℤ) - 1)) ^ 2 := rfl

/-- In dimension `0`, `centeredSqDist 0 d x = 0`. -/
@[simp] theorem centeredSqDist_zero_dim (d : ℕ) (x : Fin 0 → ℕ) : centeredSqDist 0 d x = 0 := by
  simp [centeredSqDist_def]

/-- `centeredSqDist n d x` is always nonnegative. -/
theorem centeredSqDist_nonneg (n d : ℕ) (x : Fin n → ℕ) : 0 ≤ centeredSqDist n d x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

private def centeredQuotient (n d : ℕ) (x : Fin n → ℕ) : ℕ := ∑ i : Fin n, x i * (d - 1 - x i)

private lemma centeredSqDist_add_four_mul_quotient {n d : ℕ} (hd : 1 ≤ d)
    {x : Fin n → ℕ} (hx : x ∈ Behrend.box n d) :
    centeredSqDist n d x + 4 * (centeredQuotient n d x : ℤ) = ((n * (d - 1) ^ 2 : ℕ) : ℤ) := by
  rw [centeredSqDist_def, centeredQuotient]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hd_cast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub hd
  have hterm : ∀ i ∈ (univ : Finset (Fin n)),
      (2 * (x i : ℤ) - ((d : ℤ) - 1)) ^ 2 + 4 * ((x i : ℤ) * (((d - 1 - x i : ℕ) : ℤ))) =
        ((d - 1 : ℕ) : ℤ) ^ 2 := fun i _ ↦ by
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Behrend.mem_box.mp hx i)), hd_cast]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

/-- On `Behrend.box n d` (`1 ≤ d`), `centeredSqDist n d x ≤ n * (d - 1) ^ 2`. -/
theorem centeredSqDist_le_of_mem_box {n d : ℕ} (hd : 1 ≤ d) {x : Fin n → ℕ}
    (hx : x ∈ Behrend.box n d) : centeredSqDist n d x ≤ ((n * (d - 1) ^ 2 : ℕ) : ℤ) := by
  linarith [centeredSqDist_add_four_mul_quotient hd hx,
    show (0 : ℤ) ≤ 4 * (centeredQuotient n d x : ℤ) by positivity]

/-- Every point `x : Fin n → ℕ` has the same modulo-`4` residue
`centeredSqDist n d x % 4 = (n * ((d - 1) % 2)) % 4` when `1 ≤ d`. -/
theorem centeredSqDist_emod_four {n d : ℕ} (hd : 1 ≤ d) (x : Fin n → ℕ) :
    centeredSqDist n d x % 4 = (((n * ((d - 1) % 2)) % 4 : ℕ) : ℤ) := by
  have hd_cast : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := (Nat.cast_sub hd).symm
  have hdiff_dvd : (4 : ℤ) ∣ centeredSqDist n d x - ((n * (d - 1) ^ 2 : ℕ) : ℤ) := by
    refine ⟨∑ i : Fin n, (x i : ℤ) * ((x i : ℤ) - ((d - 1 : ℕ) : ℤ)), ?_⟩
    have hconst : ((n * (d - 1) ^ 2 : ℕ) : ℤ) = ∑ _i : Fin n, (((d - 1 : ℕ) : ℤ)) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      simp
    rw [centeredSqDist_def, Finset.mul_sum, hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd_cast]
    ring
  have hsq_mod4 : (d - 1) ^ 2 % 4 = (d - 1) % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (d - 1) with h0 | h1
    · rw [h0, show d - 1 = 2 * ((d - 1) / 2) by omega]
      ring_nf
      omega
    · rw [h1, show d - 1 = 2 * ((d - 1) / 2) + 1 by omega]
      rw [show (2 * ((d - 1) / 2) + 1) ^ 2 = 4 * (((d - 1) / 2) ^ 2 + (d - 1) / 2) + 1 by ring]
      omega
  have hnat_mod : (n * (d - 1) ^ 2) % 4 = (n * ((d - 1) % 2)) % 4 := by
    rw [Nat.mul_mod, hsq_mod4]
    rcases Nat.mod_two_eq_zero_or_one (d - 1) with h0 | h1
    · rw [h0]
      omega
    · rw [h1]
      omega
  rcases hdiff_dvd with ⟨k, hk⟩
  omega

/-- When `d - 1` is odd, every odd square `(2 * x_i - (d - 1)) ^ 2 ≡ 1 (mod 8)`, so
`centeredSqDist n d x % 8 = n % 8`. -/
theorem centeredSqDist_emod_eight_of_odd {n d : ℕ} (hd : 1 ≤ d) (hodd : Odd (d - 1))
    (x : Fin n → ℕ) : centeredSqDist n d x % 8 = ((n % 8 : ℕ) : ℤ) := by
  rcases hodd with ⟨m, hm⟩
  have hd_cast : (d : ℤ) - 1 = 2 * (m : ℤ) + 1 := by omega
  have hdiff_dvd : (8 : ℤ) ∣ centeredSqDist n d x - (n : ℤ) := by
    have hconst : (n : ℤ) = ∑ _i : Fin n, (1 : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    rw [centeredSqDist_def, hconst, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [hd_cast, show (2 * (x i : ℤ) - (2 * (m : ℤ) + 1)) ^ 2 - 1 =
      4 * (((x i : ℤ) - (m : ℤ)) * (((x i : ℤ) - (m : ℤ)) - 1)) by ring]
    rcases Int.even_or_odd ((x i : ℤ) - (m : ℤ)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (2 * k - 1), ?_⟩
      rw [hk]
      ring
    · refine ⟨(2 * k + 1) * k, ?_⟩
      rw [hk]
      ring
  rcases hdiff_dvd with ⟨k, hk⟩
  omega

/-- **`4×` Pigeonhole Value-Count Bound**: on `Behrend.box n d` (`1 ≤ d`), `centeredSqDist n d`
takes at most `n * (d - 1) ^ 2 / 4 + 1` distinct values (compared to `n * (d - 1) ^ 2 + 1` for
the uncentered sphere in `Behrend.exists_large_sphere_aux`). -/
theorem card_image_centeredSqDist_box_le {n d : ℕ} (hd : 1 ≤ d) :
    #((Behrend.box n d).image (centeredSqDist n d)) ≤ n * (d - 1) ^ 2 / 4 + 1 := by
  let S_rad : Finset ℤ :=
    (Finset.range (n * (d - 1) ^ 2 / 4 + 1)).image
      (fun q : ℕ ↦ ((n * (d - 1) ^ 2 : ℕ) : ℤ) - 4 * (q : ℤ))
  have hsub : (Behrend.box n d).image (centeredSqDist n d) ⊆ S_rad := by
    intro v hv
    rcases mem_image.mp hv with ⟨x, hx, rfl⟩
    have hident := centeredSqDist_add_four_mul_quotient hd hx
    have hnonneg := centeredSqDist_nonneg n d x
    have hq_mem : centeredQuotient n d x ∈ Finset.range (n * (d - 1) ^ 2 / 4 + 1) := by
      rw [Finset.mem_range]
      omega
    exact mem_image.mpr ⟨centeredQuotient n d x, hq_mem, by linarith⟩
  exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)

/-- The centered lattice sphere of doubled squared radius `R` inside `Behrend.box n d`. -/
def centeredSphere (n d : ℕ) (R : ℕ) : Finset (Fin n → ℕ) :=
  (Behrend.box n d).filter (fun x ↦ centeredSqDist n d x = (R : ℤ))

/-- Definitional unfolding of `centeredSphere`. -/
theorem centeredSphere_def (n d R : ℕ) :
    centeredSphere n d R = (Behrend.box n d).filter (fun x ↦ centeredSqDist n d x = (R : ℤ)) := rfl

/-- Membership characterization for `centeredSphere`. -/
@[simp] theorem mem_centeredSphere {n d R : ℕ} {x : Fin n → ℕ} :
    x ∈ centeredSphere n d R ↔ x ∈ Behrend.box n d ∧ centeredSqDist n d x = (R : ℤ) := mem_filter

/-- Every `centeredSphere n d R` is contained in `Behrend.box n d`. -/
theorem centeredSphere_subset_box (n d R : ℕ) : centeredSphere n d R ⊆ Behrend.box n d :=
  filter_subset _ _

/-- When `d = 0` and dimension is `n + 1`, `centeredSphere (n + 1) 0 R` is empty. -/
@[simp] theorem centeredSphere_zero_right (n R : ℕ) : centeredSphere (n + 1) 0 R = ∅ := by
  simp [centeredSphere_def]

/-- **Strict convexity / parallelogram-law `3`-AP-freeness of `centeredSphere`**: for all
`n, d, R : ℕ`, `centeredSphere n d R` contains no nontrivial three-term arithmetic progression. -/
theorem threeAPFree_centeredSphere (n d R : ℕ) :
    ThreeAPFree (centeredSphere n d R : Set (Fin n → ℕ)) := by
  intro a ha b hb c hc habc
  have hpara : ∑ i : Fin n, (2 * (a i : ℤ) - 2 * (c i : ℤ)) ^ 2 =
      2 * (centeredSqDist n d a + centeredSqDist n d c) - 4 * centeredSqDist n d b := by
    rw [centeredSqDist_def, centeredSqDist_def, centeredSqDist_def,
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_z : (a i : ℤ) + (c i : ℤ) = 2 * (b i : ℤ) := by
      have hi : a i + c i = b i + b i := congr_fun habc i
      omega
    calc (2 * (a i : ℤ) - 2 * (c i : ℤ)) ^ 2
        = 2 * ((2 * (a i : ℤ) - ((d : ℤ) - 1)) ^ 2 + (2 * (c i : ℤ) - ((d : ℤ) - 1)) ^ 2) -
            (2 * ((a i : ℤ) + (c i : ℤ)) - 2 * ((d : ℤ) - 1)) ^ 2 := by ring
      _ = 2 * ((2 * (a i : ℤ) - ((d : ℤ) - 1)) ^ 2 + (2 * (c i : ℤ) - ((d : ℤ) - 1)) ^ 2) -
            4 * (2 * (b i : ℤ) - ((d : ℤ) - 1)) ^ 2 := by
            rw [hi_z]
            ring
  have hsum_zero : ∑ i : Fin n, (2 * (a i : ℤ) - 2 * (c i : ℤ)) ^ 2 = 0 := by
    rw [hpara, (mem_centeredSphere.mp ha).2, (mem_centeredSphere.mp hb).2,
      (mem_centeredSphere.mp hc).2]
    ring
  funext i
  have hi_sq : (2 * (a i : ℤ) - 2 * (c i : ℤ)) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i (mem_univ i)
  have hi_diff : 2 * (a i : ℤ) - 2 * (c i : ℤ) = 0 := sq_eq_zero_iff.mp hi_sq
  have hi_sum : a i + c i = b i + b i := congr_fun habc i
  omega

/-- Base-`(2 * d - 1)` projection of `centeredSphere n d R` into `ℕ` is `3`-AP-free. -/
theorem threeAPFree_image_centeredSphere (n d R : ℕ) :
    ThreeAPFree ((centeredSphere n d R).image (Behrend.map (2 * d - 1)) : Set ℕ) := by
  rw [coe_image]
  refine ThreeAPFree.image' (α := Fin n → ℕ) (β := ℕ) (s := centeredSphere n d R)
    (Behrend.map (2 * d - 1)) (Behrend.map_injOn.mono ?_) (threeAPFree_centeredSphere n d R)
  rw [Set.add_subset_iff]
  intro a ha b hb i
  have hai : a i < d := Behrend.mem_box.mp (centeredSphere_subset_box n d R ha) i
  have hbi : b i < d := Behrend.mem_box.mp (centeredSphere_subset_box n d R hb) i
  change a i + b i < 2 * d - 1
  omega

/-- Every centered sphere `centeredSphere n d R` injects into `range ((2 * d - 1) ^ n)` as a
`3`-AP-free subset, giving `#(centeredSphere n d R) ≤ rothNumberNat ((2 * d - 1) ^ n)`. -/
theorem card_centeredSphere_le_rothNumberNat (n d R : ℕ) :
    #(centeredSphere n d R) ≤ rothNumberNat ((2 * d - 1) ^ n) := by
  cases n with
  | zero =>
    have hle : #(centeredSphere 0 d R) ≤ #(Behrend.box 0 d) :=
      card_le_card (centeredSphere_subset_box 0 d R)
    rw [Behrend.card_box, pow_zero] at hle
    rwa [pow_zero, rothNumberNat_def, show Finset.range 1 = ({0} : Finset ℕ) by decide,
      addRothNumber_singleton]
  | succ m =>
    cases d with
    | zero => simp
    | succ e =>
      have hinj : Set.InjOn (Behrend.map (2 * (e + 1) - 1))
          (centeredSphere (m + 1) (e + 1) R : Set (Fin (m + 1) → ℕ)) := by
        refine Behrend.map_injOn.mono (fun x hx ↦ ?_)
        intro i
        have hxi := Behrend.mem_box.mp (centeredSphere_subset_box (m + 1) (e + 1) R hx) i
        change x i < 2 * (e + 1) - 1
        omega
      refine (threeAPFree_image_centeredSphere (m + 1) (e + 1) R).le_rothNumberNat _
        (fun y hy ↦ ?_) (card_image_of_injOn hinj)
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      have hle := Behrend.map_le_of_mem_box (centeredSphere_subset_box (m + 1) (e + 1) R hx)
      simpa [show 2 * (e + 1) - 1 = 2 * e + 1 by omega] using
        hle.trans_lt (Behrend.sum_lt (n := m + 1) (d := e))

/-- **Existence of a Large Centered Sphere (`4×` Pigeonhole Improvement)**: for `1 ≤ d`, there
exists `R : ℕ` such that
`d ^ n / (n * (d - 1) ^ 2 / 4 + 1) ≤ #(centeredSphere n d R) ≤ rothNumberNat ((2 * d - 1) ^ n)`. -/
theorem exists_large_centeredSphere {n d : ℕ} (hd : 1 ≤ d) :
    ∃ R : ℕ, ((d ^ n : ℝ) / ((n * (d - 1) ^ 2 / 4 : ℕ) + 1 : ℝ)) ≤ #(centeredSphere n d R) ∧
      #(centeredSphere n d R) ≤ rothNumberNat ((2 * d - 1) ^ n) := by
  let Q : ℕ := n * (d - 1) ^ 2 / 4
  have hmaps : ∀ x ∈ Behrend.box n d, centeredQuotient n d x ∈ Finset.range (Q + 1) := fun x hx ↦ by
    have hident := centeredSqDist_add_four_mul_quotient hd hx
    have hnonneg := centeredSqDist_nonneg n d x
    rw [Finset.mem_range]
    dsimp [Q]
    omega
  have hcard_mul :
      #(Finset.range (Q + 1)) • ((d ^ n : ℝ) / ((Q : ℝ) + 1)) ≤ #(Behrend.box n d) := by
    rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel₀, Behrend.card_box]
    · push_cast
      exact le_rfl
    · positivity
  obtain ⟨q, hq_mem, hq_card⟩ :=
    exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps nonempty_range_add_one hcard_mul
  have h4q_le : 4 * q ≤ n * (d - 1) ^ 2 := by
    have hq_lt : q < Q + 1 := Finset.mem_range.mp hq_mem
    dsimp [Q] at hq_lt
    omega
  let R : ℕ := n * (d - 1) ^ 2 - 4 * q
  have hfiber_eq :
      {x ∈ Behrend.box n d | centeredQuotient n d x = q} = centeredSphere n d R := by
    ext x
    rw [mem_filter, mem_centeredSphere]
    refine and_congr_right fun hx ↦ ?_
    have hident := centeredSqDist_add_four_mul_quotient hd hx
    have hR_cast : (R : ℤ) = ((n * (d - 1) ^ 2 : ℕ) : ℤ) - 4 * (q : ℤ) := by
      dsimp [R]
      rw [Nat.cast_sub h4q_le]
      push_cast
      rfl
    rw [hR_cast]
    omega
  rw [hfiber_eq] at hq_card
  exact ⟨R, hq_card, card_centeredSphere_le_rothNumberNat n d R⟩

/-- Explicit factor-of-`4` strengthening of `Behrend.bound_aux`: for `2 ≤ n` and `2 ≤ d`,
`4 * d ^ (n - 2) / n ≤ rothNumberNat ((2 * d - 1) ^ n)`. -/
theorem centered_bound_aux {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    4 * (d : ℝ) ^ (n - 2) / (n : ℝ) ≤ (rothNumberNat ((2 * d - 1) ^ n) : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨R, hR_low, hR_roth⟩ := exists_large_centeredSphere (n := n) hd1
  refine le_trans ?_ (hR_low.trans (Nat.cast_le.mpr hR_roth))
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hden_le : ((n * (d - 1) ^ 2 / 4 : ℕ) + 1 : ℝ) ≤ (n : ℝ) * (d : ℝ) ^ 2 / 4 := by
    have hcast : (4 : ℝ) * ((n * (d - 1) ^ 2 / 4 : ℕ) : ℝ) ≤ ((n * (d - 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_le (n * (d - 1) ^ 2) 4
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hd1, Nat.cast_one] at hcast
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  rw [show 4 * (d : ℝ) ^ (n - 2) / (n : ℝ) = (d ^ n : ℝ) / ((n : ℝ) * (d : ℝ) ^ 2 / 4) by
    rw [pow_sub₀ (d : ℝ) hd_pos.ne' hn]
    field_simp [hd_pos.ne', hn_pos.ne']]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

/-! ### 5. Exact Small Roth Numbers, Concrete `(2, 2)` Witness, and Sphere Sharpness -/

/-- `rothNumberNat 1 = 1`. -/
@[scoped simp] theorem rothNumberNat_one : rothNumberNat 1 = 1 := by
  rw [rothNumberNat_def, show Finset.range 1 = ({0} : Finset ℕ) by decide, addRothNumber_singleton]

/-- `rothNumberNat 2 = 2`. -/
@[scoped simp] theorem rothNumberNat_two : rothNumberNat 2 = 2 :=
  le_antisymm (rothNumberNat_le 2)
    (ThreeAPFree.le_rothNumberNat ({0, 1} : Finset ℕ) (by decide) (by decide) (by decide))

/-- `rothNumberNat 3 = 2` since `{0, 1, 2}` is a `3`-term arithmetic progression. -/
@[scoped simp] theorem rothNumberNat_three : rothNumberNat 3 = 2 := by
  refine le_antisymm ?_ (by simpa [rothNumberNat_two] using rothNumberNat.mono (by decide : 2 ≤ 3))
  have hlt : rothNumberNat 3 < 3 := addRothNumber_lt_of_forall_not_threeAPFree (by decide)
  omega

/-- `rothNumberNat 4 = 3`, attained by `{0, 1, 3}`. -/
@[scoped simp] theorem rothNumberNat_four : rothNumberNat 4 = 3 := by
  refine le_antisymm ?_
    (ThreeAPFree.le_rothNumberNat ({0, 1, 3} : Finset ℕ) (by decide) (by decide) (by decide))
  have hlt : rothNumberNat 4 < 4 := addRothNumber_lt_of_forall_not_threeAPFree (by decide)
  omega

/-- `rothNumberNat 5 = 4`, attained by `{0, 1, 3, 4}`. -/
@[scoped simp] theorem rothNumberNat_five : rothNumberNat 5 = 4 := by
  refine le_antisymm ?_
    (ThreeAPFree.le_rothNumberNat ({0, 1, 3, 4} : Finset ℕ) (by decide) (by decide) (by decide))
  have hsub := rothNumberNat_add_le 4 1
  rwa [rothNumberNat_four, rothNumberNat_one] at hsub

private lemma indicator_ap_le_two {t : Finset ℕ} (ht : ThreeAPFree (t : Set ℕ))
    {a b c : ℕ} (hab : a ≠ b) (hsum : a + c = b + b) :
    (if a ∈ t then 1 else 0) + (if b ∈ t then 1 else 0) + (if c ∈ t then 1 else 0) ≤ 2 := by
  by_cases ha : a ∈ t
  · by_cases hb : b ∈ t
    · have hc : c ∉ t := fun hc_mem ↦ hab (ht ha hb hc_mem hsum)
      simp [ha, hb, hc]
    · by_cases hc : c ∈ t
      · simp [ha, hb, hc]
      · simp [ha, hb, hc]
  · by_cases hb : b ∈ t
    · by_cases hc : c ∈ t
      · simp [ha, hb, hc]
      · simp [ha, hb, hc]
    · by_cases hc : c ∈ t
      · simp [ha, hb, hc]
      · simp [ha, hb, hc]

/-- `rothNumberNat 8 = 4`: `{0, 1, 3, 4} ⊆ range 8` has size `4`, whereas the `12` length-`3`
arithmetic progressions inside `{0, ..., 7}` force every `3`-AP-free subset to have size at most
`4`. -/
@[scoped simp] theorem rothNumberNat_eight : rothNumberNat 8 = 4 := by
  refine le_antisymm ?_ (by simpa [rothNumberNat_five] using rothNumberNat.mono (by decide : 5 ≤ 8))
  obtain ⟨t, ht_sub, ht_card, ht_free⟩ := rothNumberNat_spec 8
  rw [← ht_card, show #t = ∑ i ∈ Finset.range 8, (if i ∈ t then 1 else 0) by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ht_sub]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have p012 := indicator_ap_le_two ht_free (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have p123 := indicator_ap_le_two ht_free (a := 1) (b := 2) (c := 3) (by decide) (by decide)
  have p234 := indicator_ap_le_two ht_free (a := 2) (b := 3) (c := 4) (by decide) (by decide)
  have p345 := indicator_ap_le_two ht_free (a := 3) (b := 4) (c := 5) (by decide) (by decide)
  have p456 := indicator_ap_le_two ht_free (a := 4) (b := 5) (c := 6) (by decide) (by decide)
  have p567 := indicator_ap_le_two ht_free (a := 5) (b := 6) (c := 7) (by decide) (by decide)
  have p024 := indicator_ap_le_two ht_free (a := 0) (b := 2) (c := 4) (by decide) (by decide)
  have p135 := indicator_ap_le_two ht_free (a := 1) (b := 3) (c := 5) (by decide) (by decide)
  have p246 := indicator_ap_le_two ht_free (a := 2) (b := 4) (c := 6) (by decide) (by decide)
  have p357 := indicator_ap_le_two ht_free (a := 3) (b := 5) (c := 7) (by decide) (by decide)
  have p036 := indicator_ap_le_two ht_free (a := 0) (b := 3) (c := 6) (by decide) (by decide)
  have p147 := indicator_ap_le_two ht_free (a := 1) (b := 4) (c := 7) (by decide) (by decide)
  omega

/-- `rothNumberNat 6 = 4`, sandwiched by monotonicity between `5` and `8`. -/
@[scoped simp] theorem rothNumberNat_six : rothNumberNat 6 = 4 := by
  have hlow : 4 ≤ rothNumberNat 6 := by
    simpa [rothNumberNat_five] using rothNumberNat.mono (by decide : 5 ≤ 6)
  have hhigh : rothNumberNat 6 ≤ 4 := by
    simpa [rothNumberNat_eight] using rothNumberNat.mono (by decide : 6 ≤ 8)
  omega

/-- `rothNumberNat 7 = 4`, sandwiched by monotonicity between `5` and `8`. -/
@[scoped simp] theorem rothNumberNat_seven : rothNumberNat 7 = 4 := by
  have hlow : 4 ≤ rothNumberNat 7 := by
    simpa [rothNumberNat_five] using rothNumberNat.mono (by decide : 5 ≤ 7)
  have hhigh : rothNumberNat 7 ≤ 4 := by
    simpa [rothNumberNat_eight] using rothNumberNat.mono (by decide : 7 ≤ 8)
  omega

/-- `rothNumberNat 9 = 5`, attained by `{0, 1, 3, 7, 8} ⊆ range 9` and bounded above via
subadditivity `rothNumberNat 9 ≤ rothNumberNat 8 + rothNumberNat 1 = 5`. -/
@[scoped simp] theorem rothNumberNat_nine : rothNumberNat 9 = 5 := by
  refine le_antisymm ?_
    (ThreeAPFree.le_rothNumberNat ({0, 1, 3, 7, 8} : Finset ℕ) (by decide) (by decide) (by decide))
  have hsub := rothNumberNat_add_le 8 1
  rwa [rothNumberNat_eight, rothNumberNat_one] at hsub

/-- Concrete centered-sphere witness at `(n, d, R) = (2, 2, 2)`: all four corners of `{0, 1} ^ 2`
satisfy `(2 * x_0 - 1) ^ 2 + (2 * x_1 - 1) ^ 2 = 2`, so `#(centeredSphere 2 2 2) = 4`. -/
theorem card_centeredSphere_two_two_two : #(centeredSphere 2 2 2) = 4 := by
  have heq : centeredSphere 2 2 2 = Behrend.box 2 2 := by
    ext x
    rw [mem_centeredSphere]
    refine and_iff_left_of_imp fun hx ↦ ?_
    rw [centeredSqDist_def, Fin.sum_univ_two]
    have hx0 : x 0 < 2 := Behrend.mem_box.mp hx 0
    have hx1 : x 1 < 2 := Behrend.mem_box.mp hx 1
    rcases (show x 0 = 0 ∨ x 0 = 1 by omega) with h0 | h0
    · rcases (show x 1 = 0 ∨ x 1 = 1 by omega) with h1 | h1
      · norm_num [h0, h1]
      · norm_num [h0, h1]
    · rcases (show x 1 = 0 ∨ x 1 = 1 by omega) with h1 | h1
      · norm_num [h0, h1]
      · norm_num [h0, h1]
  rw [heq, Behrend.card_box]
  norm_num

/-- Mapping `centeredSphere 2 2 2` in base `3` produces `{0, 1, 3, 4} ⊆ range 8`. -/
theorem image_map_centeredSphere_two_two_two :
    (centeredSphere 2 2 2).image (Behrend.map 3) = ({0, 1, 3, 4} : Finset ℕ) := by
  have hsub : (centeredSphere 2 2 2).image (Behrend.map 3) ⊆ ({0, 1, 3, 4} : Finset ℕ) := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    have hbox : x ∈ Behrend.box 2 2 := centeredSphere_subset_box 2 2 2 hx
    have hx0 : x 0 < 2 := Behrend.mem_box.mp hbox 0
    have hx1 : x 1 < 2 := Behrend.mem_box.mp hbox 1
    rw [Behrend.map_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mem_insert, mem_singleton]
    omega
  have hinj : Set.InjOn (Behrend.map 3) (centeredSphere 2 2 2 : Set (Fin 2 → ℕ)) := by
    refine Behrend.map_injOn.mono (fun x hx ↦ ?_)
    intro i
    have hxi : x i < 2 := Behrend.mem_box.mp (centeredSphere_subset_box 2 2 2 hx) i
    change x i < 3
    omega
  have hcard : #((centeredSphere 2 2 2).image (Behrend.map 3)) = #({0, 1, 3, 4} : Finset ℕ) := by
    rw [card_image_of_injOn hinj, card_centeredSphere_two_two_two]
    decide
  exact eq_of_subset_of_card_le hsub hcard.ge

/-- Counterexample showing strict superiority of centering at `(n, d) = (2, 2)`: every uncentered
sphere `Behrend.sphere 2 2 k` has cardinality at most `2 < 4 = #(centeredSphere 2 2 2)`. -/
theorem card_uncentered_sphere_two_two_le (k : ℕ) : #(Behrend.sphere 2 2 k) ≤ 2 := by
  let proj : (Fin 2 → ℕ) → ℕ := fun x ↦ x 1
  have hmaps : (Behrend.sphere 2 2 k).image proj ⊆ Finset.range 2 := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) 1)
  have hinj : Set.InjOn proj (Behrend.sphere 2 2 k : Set (Fin 2 → ℕ)) := fun x hx y hy hxy ↦ by
    have hxeq : ∑ i : Fin 2, x i ^ 2 = k := (mem_filter.mp hx).2
    have hyeq : ∑ i : Fin 2, y i ^ 2 = k := (mem_filter.mp hy).2
    rw [Fin.sum_univ_two] at hxeq hyeq
    have h1 : x 1 = y 1 := hxy
    rw [h1] at hxeq
    have hsq0 : x 0 ^ 2 = y 0 ^ 2 := by omega
    have h0 : x 0 = y 0 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsq0
    funext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact h0
    · exact h1
  exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card hmaps).trans_eq (card_range 2))

/-- **Coordinate-projection upper bound on uncentered spheres**: for every `n ≥ 1` and all
`d, k : ℕ`, `#(Behrend.sphere n d k) ≤ d ^ (n - 1)`. -/
theorem card_sphere_le_pow_pred {n : ℕ} (hn : 1 ≤ n) (d k : ℕ) :
    #(Behrend.sphere n d k) ≤ d ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  let tail : (Fin (m + 1) → ℕ) → (Fin m → ℕ) := fun x i ↦ x i.succ
  have hmaps : (Behrend.sphere (m + 1) d k).image tail ⊆ Behrend.box m d := fun y hy ↦ by
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Behrend.mem_box.mpr fun i ↦ Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i.succ
  have hinj : Set.InjOn tail (Behrend.sphere (m + 1) d k : Set (Fin (m + 1) → ℕ)) := by
    intro x hx y hy hxy
    have hxeq : ∑ i : Fin (m + 1), x i ^ 2 = k := (mem_filter.mp hx).2
    have hyeq : ∑ i : Fin (m + 1), y i ^ 2 = k := (mem_filter.mp hy).2
    rw [Fin.sum_univ_succ] at hxeq hyeq
    have htail_sum : ∑ i : Fin m, x i.succ ^ 2 = ∑ i : Fin m, y i.succ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : x i.succ = y i.succ := congr_fun hxy i
      rw [hi]
    rw [htail_sum] at hxeq
    have hsq0 : x 0 ^ 2 = y 0 ^ 2 := by omega
    have h0 : x 0 = y 0 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsq0
    ext i
    exact Fin.cases h0 (fun j ↦ congr_fun hxy j) i
  exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card hmaps).trans_eq Behrend.card_box)

/-- **Digit-Ratio Obstruction for Base-`(2 * d - 1)` Sphere Encodings**: for all `n ≥ 1`, `d ≥ 2`,
and `k : ℕ`, at ambient scale `N = (2 * d - 1) ^ n`, every `Behrend.sphere n d k` has cardinality
at most `N * (d / (2 * d - 1)) ^ n ≤ N * (2 / 3) ^ n` and strictly less than
`N * (1 / 2 + 1 / (2 * d)) ^ n`. -/
theorem card_sphere_box_encoding_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (k : ℕ) :
    (#(Behrend.sphere n d k) : ℝ) ≤
        (((2 * d - 1) ^ n : ℕ) : ℝ) * ((d : ℝ) / ((2 * d - 1 : ℕ) : ℝ)) ^ n ∧
      (#(Behrend.sphere n d k) : ℝ) ≤ (((2 * d - 1) ^ n : ℕ) : ℝ) * (2 / 3 : ℝ) ^ n ∧
      (#(Behrend.sphere n d k) : ℝ) <
        (((2 * d - 1) ^ n : ℕ) : ℝ) * (1 / 2 + 1 / (2 * (d : ℝ))) ^ n := by
  have h2d_pos : 0 < ((2 * d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hcard_le_dn : (#(Behrend.sphere n d k) : ℝ) ≤ (d : ℝ) ^ n := by
    have hsub := card_le_card (Behrend.sphere_subset_box (n := n) (d := d) (k := k))
    rw [Behrend.card_box] at hsub
    exact_mod_cast hsub
  have hdn_eq :
      (d : ℝ) ^ n = (((2 * d - 1) ^ n : ℕ) : ℝ) * ((d : ℝ) / ((2 * d - 1 : ℕ) : ℝ)) ^ n := by
    rw [Nat.cast_pow, div_pow, mul_div_cancel₀ _ (pow_ne_zero n h2d_pos.ne')]
  have h2d_cast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hratio_le : (d : ℝ) / ((2 * d - 1 : ℕ) : ℝ) ≤ 2 / 3 := by
    rw [h2d_cast, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hratio_lt : (d : ℝ) / ((2 * d - 1 : ℕ) : ℝ) < 1 / 2 + 1 / (2 * (d : ℝ)) := by
    rw [h2d_cast, show 1 / 2 + 1 / (2 * (d : ℝ)) = ((d : ℝ) + 1) / (2 * (d : ℝ)) by
      field_simp [hd_pos.ne'], div_lt_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have hN_pos : 0 < (((2 * d - 1) ^ n : ℕ) : ℝ) := by
    simpa [Nat.cast_pow] using pow_pos h2d_pos n
  exact ⟨hcard_le_dn.trans_eq hdn_eq,
    (hcard_le_dn.trans_eq hdn_eq).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_le n) hN_pos.le),
    (hcard_le_dn.trans_eq hdn_eq).trans_lt
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hratio_lt (by positivity) (by omega)) hN_pos)⟩

/-- **Failure of Fixed-Digit Sphere Constructions for Subpolynomial Exponents**: for any fixed
digit bound `d ≥ 2` and every exponent loss `η < 1 - log d / log (2 * d - 1)`, every `n ≥ 1` and
`k : ℕ` satisfy `#(Behrend.sphere n d k) < ((2 * d - 1) ^ n) ^ (1 - η)`, proving that `d(N) → ∞`
is necessary to obtain `eventually_rpow_le_rothNumberNat`. -/
theorem card_sphere_lt_rpow_of_fixed_digit {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (k : ℕ)
    {η : ℝ} (hη : η < 1 - Real.log d / Real.log ((2 * d - 1 : ℕ) : ℝ)) :
    (#(Behrend.sphere n d k) : ℝ) < (((2 * d - 1) ^ n : ℕ) : ℝ) ^ (1 - η) := by
  have hd_gt_one : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hd)
  have h2d_gt_one : (1 : ℝ) < ((2 * d - 1 : ℕ) : ℝ) :=
    lt_trans hd_gt_one (Nat.cast_lt.mpr (by omega))
  have hmul_lt :
      (n : ℝ) * Real.log (d : ℝ) < (n : ℝ) * ((1 - η) * Real.log ((2 * d - 1 : ℕ) : ℝ)) :=
    mul_lt_mul_of_pos_left ((div_lt_iff₀ (Real.log_pos h2d_gt_one)).mp (by linarith))
      (by exact_mod_cast hn)
  have hdn_eq : (d : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (d : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_trans zero_lt_one hd_gt_one), mul_comm]
  have hrhs_eq : (((2 * d - 1) ^ n : ℕ) : ℝ) ^ (1 - η) =
      Real.exp ((n : ℝ) * ((1 - η) * Real.log ((2 * d - 1 : ℕ) : ℝ))) := by
    have hbase_pos : 0 < (((2 * d - 1) ^ n : ℕ) : ℝ) := by
      simpa [Nat.cast_pow] using pow_pos (lt_trans zero_lt_one h2d_gt_one) n
    rw [Real.rpow_def_of_pos hbase_pos, Nat.cast_pow, Real.log_pow]
    congr 1
    ring
  have hcard_le : (#(Behrend.sphere n d k) : ℝ) ≤ (d : ℝ) ^ n := by
    have hsub := card_le_card (Behrend.sphere_subset_box (n := n) (d := d) (k := k))
    rw [Behrend.card_box] at hsub
    exact_mod_cast hsub
  exact (hcard_le.trans_eq hdn_eq).trans_lt ((Real.exp_lt_exp.mpr hmul_lt).trans_eq hrhs_eq.symm)

end Additive.SharpExponent
