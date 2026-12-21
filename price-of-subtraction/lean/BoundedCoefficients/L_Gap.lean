/-
# Part I — `thm:gap` (matchings with a gap), proved from `app:gap`
-/
import BoundedCoefficients.L_GapParam

open Finset Real Filter

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

theorem eventually_log_le (a b c : ℝ) (hc : 0 < c) : ∀ᶠ y : ℝ in atTop, a * log y + b ≤ c * y := by
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < c / (2 * (|a| + 1)) by positivity)
  filter_upwards [h, eventually_ge_atTop (2 * |b| / c + 1), eventually_ge_atTop (0 : ℝ)] with y h1 h2 h3
  simp only [norm_eq_abs, id, abs_of_nonneg h3] at h1
  have e1 : a * log y ≤ |a| * |log y| := by
    calc a * log y ≤ |a * log y| := le_abs_self _
      _ = |a| * |log y| := abs_mul _ _
  have e2 : |a| * |log y| ≤ |a| * (c / (2 * (|a| + 1)) * y) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have e3 : |a| * (c / (2 * (|a| + 1)) * y) ≤ c * y / 2 := by
    rw [show |a| * (c / (2 * (|a| + 1)) * y) = (|a| / (|a| + 1)) * (c * y / 2) by field_simp]
    have : |a| / (|a| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : 0 ≤ c * y / 2 := by positivity
    nlinarith
  have e4 : b ≤ c * y / 2 := by
    have : 2 * |b| / c ≤ y := by linarith
    rw [div_le_iff₀ hc] at this
    linarith [le_abs_self b]
  linarith

theorem eventually_log_le_rpow (a b c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ y : ℝ in atTop, a * log y + b ≤ c * y ^ α := by
  have h := (isLittleO_log_rpow_atTop hα).bound (show 0 < c / (2 * (|a| + 1)) by positivity)
  have hb : ∀ᶠ y : ℝ in atTop, 2 * |b| / c ≤ y ^ α :=
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop _)
  filter_upwards [h, hb, eventually_ge_atTop (0 : ℝ)] with y h1 h2 h3
  have hyα : 0 ≤ y ^ α := rpow_nonneg h3 _
  simp only [norm_eq_abs, abs_of_nonneg hyα] at h1
  have e1 : a * log y ≤ |a| * |log y| := by
    calc a * log y ≤ |a * log y| := le_abs_self _
      _ = |a| * |log y| := abs_mul _ _
  have e2 : |a| * |log y| ≤ |a| * (c / (2 * (|a| + 1)) * y ^ α) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have e3 : |a| * (c / (2 * (|a| + 1)) * y ^ α) ≤ c * y ^ α / 2 := by
    rw [show |a| * (c / (2 * (|a| + 1)) * y ^ α) = (|a| / (|a| + 1)) * (c * y ^ α / 2) by field_simp]
    have : |a| / (|a| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : 0 ≤ c * y ^ α / 2 := by positivity
    nlinarith
  have e4 : b ≤ c * y ^ α / 2 := by
    rw [div_le_iff₀ hc] at h2
    linarith [le_abs_self b]
  linarith

/-- The largeness conditions used in `gap_bound` hold for all large `n`. -/
theorem eventually_conditions : ∀ᶠ n : ℕ in atTop,
    64 * (log (log n) + log 4 + log n / 65) ≤ log n ∧
    7 * log (log n) + 2 * log 2 + 2 * log 8 ≤ log n / 16 ∧
    4 * log 2 ≤ log n ∧ 2 ≤ log n ∧
    log n / 64 + log 2 ≤ (n : ℝ) ^ (64 / 65 : ℝ) / 8 := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hlog.eventually (eventually_log_le 64 (64 * log 4) (1 / 65) (by norm_num))
  have h2 := hlog.eventually (eventually_log_le 7 (2 * log 2 + 2 * log 8) (1 / 16) (by norm_num))
  have h3 := hlog.eventually (eventually_ge_atTop (4 * log 2))
  have h4 := hlog.eventually (eventually_ge_atTop 2)
  have h5 := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_le_rpow (1 / 64) (log 2) (1 / 8) (64 / 65) (by norm_num) (by norm_num))
  filter_upwards [h1, h2, h3, h4, h5] with n e1 e2 e3 e4 e5
  refine ⟨by linarith, by linarith, e3, e4, by linarith⟩

/-- **`thm:gap`** (gap matching).  There is `c > 0` such that for `n` large and `ε ∈ [n^{-1/65}, 1]`,
every monotone Boolean circuit that accepts all bipartite graphs on `n+n` vertices with a perfect
matching and rejects all those with `ν(G) ≤ εn` has at least
`g(n,ε) = exp(c log²n / (log log n + log(4/ε)))` gates (here `c = 1/256`).
Fully proved (approximation method of `app:gap`, Erdős–Rado proved in `L_Sunflower`). -/
theorem thm_gap : ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ ε : ℝ, (n : ℝ) ^ (-(1 / 65 : ℝ)) ≤ ε → ε ≤ 1 →
    ∀ C : BCirc (Fin n × Fin n), (∀ G, HasPM G → C.eval G = true) →
      (∀ G, (nu G : ℝ) ≤ ε * n → C.eval G = false) →
      exp (c * log n ^ 2 / (log (log n) + log (4 / ε))) ≤ BCirc.gates C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 eventually_conditions
  refine ⟨1 / 256, by norm_num, N, fun n hn ε hεn hε1 C hpos hneg => ?_⟩
  obtain ⟨E1, E2, E3, E3', E4⟩ := hN n hn
  have := gap_bound n ε hε1 hεn E1 E2 E3 E3' E4 C hpos hneg
  convert this using 2
  rw [one_div, ← div_eq_inv_mul, div_div]

end BoundedCoefficients

#print axioms BoundedCoefficients.thm_gap
