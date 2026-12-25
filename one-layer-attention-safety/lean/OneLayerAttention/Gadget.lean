import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The product gadget of the twelve-head construction

A pair of letters `p` (outside every set) and `q` (in the set `S_j`, whose size is `W`) is
compared through the uniform head (denominator `N`) and the set head `H_j`
(denominator `N + (e - 1) W`), with the tolerance `1/N - 1/(N - 1 + e^{1/4})` given by the
tolerance head.  The strict inequality holds exactly when `(p + q) W = q N`.
-/

open Real

namespace OneLayerAttention

lemma exp_quarter_lt : exp (1 / 4 : ℝ) < 4 / 3 := by
  have h4 : exp (1 / 4 : ℝ) ^ 4 = exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  by_contra h
  push_neg at h
  have : (4 / 3 : ℝ) ^ 4 ≤ exp (1 / 4 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h 4
  rw [h4] at this
  norm_num at this
  linarith

theorem gadget (p q W N : ℕ) (hN : 0 < N) (hW : W ≤ N) :
    |(((p + q : ℕ) : ℝ) / N - ((p : ℝ) + exp 1 * q) / (N + (exp 1 - 1) * W))|
        < 1 / (N : ℝ) - 1 / ((N : ℝ) - 1 + exp (1 / 4))
      ↔ (p + q) * W = q * N := by
  have he1 : (1 : ℝ) < exp 1 := by
    have := Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num); linarith
  have he2 : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he3 : 2.7182818283 < exp 1 := Real.exp_one_gt_d9
  have hq1 : (1 : ℝ) < exp (1 / 4) := by
    have := Real.add_one_lt_exp (x := (1 / 4 : ℝ)) (by norm_num); linarith
  have hq2 := exp_quarter_lt
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hWr : (W : ℝ) ≤ N := by exact_mod_cast hW
  have hW0 : (0 : ℝ) ≤ W := by positivity
  set D : ℝ := N + (exp 1 - 1) * W with hD
  set D' : ℝ := (N : ℝ) - 1 + exp (1 / 4) with hD'
  have hDpos : 0 < D := by rw [hD]; nlinarith
  have hDle : D ≤ exp 1 * N := by rw [hD]; nlinarith
  have hD'pos : 0 < D' := by rw [hD']; linarith
  have hD'ge : (N : ℝ) ≤ D' := by rw [hD']; linarith
  have hNpos : (0 : ℝ) < N := by linarith
  -- the comparison as one integer
  set Y : ℤ := ((p + q : ℕ) : ℤ) * W - (q : ℤ) * N with hY
  have hcomp : ((p + q : ℕ) : ℝ) / N - ((p : ℝ) + exp 1 * q) / D
      = (exp 1 - 1) * (Y : ℝ) / (N * D) := by
    rw [hY, div_sub_div _ _ hNpos.ne' hDpos.ne']; push_cast
    congr 1; rw [hD]; ring
  have htol : 1 / (N : ℝ) - 1 / D' = (exp (1 / 4) - 1) / (N * D') := by
    rw [div_sub_div _ _ hNpos.ne' hD'pos.ne', hD']; congr 1; ring
  rw [hcomp, htol]
  have hiff : (p + q) * W = q * N ↔ Y = 0 := by
    rw [hY, sub_eq_zero]; constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  rw [hiff]
  constructor
  · intro h
    by_contra hY0
    have hY1 : (1 : ℝ) ≤ |(Y : ℝ)| := by
      have : (1 : ℤ) ≤ |Y| := Int.one_le_abs hY0
      exact_mod_cast this
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < exp 1 - 1),
      abs_of_pos (by positivity : (0 : ℝ) < N * D)] at h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
    -- (e - 1)|Y| N D' < (e^{1/4} - 1) N D, impossible
    have h1 : (exp 1 - 1) * 1 * (N * D') ≤ (exp 1 - 1) * |(Y : ℝ)| * (N * D') := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hY1 (by linarith)
    have h2 : (exp (1 / 4) - 1) * (N * D) ≤ (exp (1 / 4) - 1) * (N * (exp 1 * N)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact mul_le_mul_of_nonneg_left hDle hNpos.le
    have h3 : (exp 1 - 1) * (N * N) ≤ (exp 1 - 1) * 1 * (N * D') := by
      have : (N : ℝ) * N ≤ N * D' := mul_le_mul_of_nonneg_left hD'ge hNpos.le
      nlinarith
    have h4 : (exp (1 / 4) - 1) * (N * (exp 1 * N)) < (exp 1 - 1) * (N * N) := by
      have hNN : (0 : ℝ) < N * N := by positivity
      have : (exp (1 / 4) - 1) * exp 1 < exp 1 - 1 := by
        nlinarith [mul_lt_mul_of_pos_right hq2 (by linarith : (0 : ℝ) < exp 1)]
      nlinarith
    linarith
  · intro h
    rw [h]; simp
    exact mul_pos hNpos hD'pos

/-- The arithmetic of the chains in the `k + 3`-head construction: once the unit gives
`K * K = N`, a multiplier pair gives `W = K * z`, a lift pair gives `α = m * K`, and the next
product pair gives the count `m * z`. -/
theorem chain_step (K N W z m α q : ℕ) (hK : 0 < K) (hunit : K * K = N)
    (hmul : K * W = z * N) (hlift : α * K = m * N) (hprod : α * W = q * N) :
    W = K * z ∧ α = m * K ∧ q = m * z := by
  subst hunit
  have hW : W = K * z := by
    have : K * W = K * (K * z) := by rw [hmul]; ring
    exact Nat.eq_of_mul_eq_mul_left hK this
  have hα : α = m * K := by
    have : K * α = K * (m * K) := by rw [mul_comm K α, hlift]; ring
    exact Nat.eq_of_mul_eq_mul_left hK this
  refine ⟨hW, hα, ?_⟩
  have hKK : 0 < K * K := Nat.mul_pos hK hK
  have : (K * K) * q = (K * K) * (m * z) := by
    rw [mul_comm (K * K) q, ← hprod, hW, hα]; ring
  exact Nat.eq_of_mul_eq_mul_left hKK this

end OneLayerAttention
