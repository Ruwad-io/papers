import Mathlib

/-!
# Algebra of parabolas

This file proves the statements (a), (b), (c) of Section 8.3, "Algebra of parabolas" (label
`ss:para`). For an interval `W = [α, β]`, `α > 0`, and a point `e` at the abscissa `q ∉ W`, let
`ρ(e) = |W| / dist(e, W)`. The map `s ↦ s²` sends `W` to `[α², β²]` and `e` to `q²`; let `ρ'` be
the new value and `L = ln(β/α)`.
-/

open Set

namespace HenonNewhouse.Parabola

/-- `ρ(e) = |W| / dist(e, W)` for `W = [α, β]` and a point `e` of abscissa `q`. -/
noncomputable def rho (α β q : ℝ) : ℝ := (β - α) / Metric.infDist q (Icc α β)

variable {α β q : ℝ}

lemma infDist_left (hαβ : α ≤ β) (hq : q < α) : Metric.infDist q (Icc α β) = α - q := by
  apply le_antisymm
  · have := Metric.infDist_le_dist_of_mem (x := q) (left_mem_Icc.2 hαβ)
    rwa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hq)] at this
  · refine (Metric.le_infDist ⟨α, left_mem_Icc.2 hαβ⟩).2 fun y hy => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact (sub_le_sub_right hy.1 q).trans (le_abs_self _)

lemma infDist_right (hαβ : α ≤ β) (hq : β < q) : Metric.infDist q (Icc α β) = q - β := by
  apply le_antisymm
  · have := Metric.infDist_le_dist_of_mem (x := q) (right_mem_Icc.2 hαβ)
    rwa [Real.dist_eq, abs_of_pos (sub_pos.2 hq)] at this
  · refine (Metric.le_infDist ⟨α, left_mem_Icc.2 hαβ⟩).2 fun y hy => ?_
    rw [Real.dist_eq]
    exact (sub_le_sub_left hy.2 q).trans (le_abs_self _)

lemma rho_left (hαβ : α ≤ β) (hq : q < α) : rho α β q = (β - α) / (α - q) := by
  rw [rho, infDist_left hαβ hq]

lemma rho_right (hαβ : α ≤ β) (hq : β < q) : rho α β q = (β - α) / (q - β) := by
  rw [rho, infDist_right hαβ hq]

lemma rho_nonneg (hαβ : α ≤ β) : 0 ≤ rho α β q :=
  div_nonneg (sub_nonneg.2 hαβ) Metric.infDist_nonneg

/-- (a), first part: "If `0 ≤ q < α`, then `ρ' = ρ (α+β)/(α+q) ≥ ρ`." -/
theorem rho_sq_left (hα : 0 < α) (hαβ : α ≤ β) (hq0 : 0 ≤ q) (hq : q < α) :
    rho (α ^ 2) (β ^ 2) (q ^ 2) = rho α β q * ((α + β) / (α + q)) ∧
      rho α β q ≤ rho (α ^ 2) (β ^ 2) (q ^ 2) := by
  have h1 : α ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hα.le hαβ 2
  have h2 : q ^ 2 < α ^ 2 := pow_lt_pow_left₀ hq hq0 two_ne_zero
  have h3 : 0 < α - q := sub_pos.2 hq
  have h4 : 0 < α + q := by linarith
  have h5 : 0 < α ^ 2 - q ^ 2 := sub_pos.2 h2
  have e : rho (α ^ 2) (β ^ 2) (q ^ 2) = rho α β q * ((α + β) / (α + q)) := by
    rw [rho_left h1 h2, rho_left hαβ hq]
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e]
  exact le_mul_of_one_le_right (rho_nonneg hαβ) ((one_le_div h4).2 (by linarith))

/-- (a), second part: "Moreover `1 + ρ' = (β²-q²)/(α²-q²) ≥ β²/α²`, so `2L ≤ ln(1+ρ')`." -/
theorem two_log_le (hα : 0 < α) (hαβ : α ≤ β) (hq0 : 0 ≤ q) (hq : q < α) :
    1 + rho (α ^ 2) (β ^ 2) (q ^ 2) = (β ^ 2 - q ^ 2) / (α ^ 2 - q ^ 2) ∧
      β ^ 2 / α ^ 2 ≤ 1 + rho (α ^ 2) (β ^ 2) (q ^ 2) ∧
      2 * Real.log (β / α) ≤ Real.log (1 + rho (α ^ 2) (β ^ 2) (q ^ 2)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have h1 : α ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hα.le hαβ 2
  have h2 : q ^ 2 < α ^ 2 := pow_lt_pow_left₀ hq hq0 two_ne_zero
  have h5 : 0 < α ^ 2 - q ^ 2 := sub_pos.2 h2
  have e : 1 + rho (α ^ 2) (β ^ 2) (q ^ 2) = (β ^ 2 - q ^ 2) / (α ^ 2 - q ^ 2) := by
    rw [rho_left h1 h2]
    field_simp
    ring
  have h6 : β ^ 2 / α ^ 2 ≤ 1 + rho (α ^ 2) (β ^ 2) (q ^ 2) := by
    rw [e, div_le_div_iff₀ (by positivity) h5]
    nlinarith [sq_nonneg q]
  refine ⟨e, h6, ?_⟩
  have h7 : 2 * Real.log (β / α) = Real.log (β ^ 2 / α ^ 2) := by
    rw [← div_pow, Real.log_pow]; norm_num
  rw [h7]
  exact Real.log_le_log (by positivity) h6

/-- (b): "If `q > β`, then `ln(1+ρ) ≤ ln(1+ρ') + L/2`." The intermediate inequality
`1 + ρ ≤ (1 + ρ') √(β/α)` is the one of the paper, with `1 + r = β/α`. -/
theorem log_le_right (hα : 0 < α) (hαβ : α ≤ β) (hq : β < q) :
    1 + rho α β q ≤ (1 + rho (α ^ 2) (β ^ 2) (q ^ 2)) * √(β / α) ∧
      Real.log (1 + rho α β q) ≤
        Real.log (1 + rho (α ^ 2) (β ^ 2) (q ^ 2)) + 1 / 2 * Real.log (β / α) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have h1 : α ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hα.le hαβ 2
  have h2 : β ^ 2 < q ^ 2 := pow_lt_pow_left₀ hq hβ.le two_ne_zero
  have h3 : 0 < q - β := sub_pos.2 hq
  have h4 : 0 < q ^ 2 - β ^ 2 := sub_pos.2 h2
  have e1 : 1 + rho α β q = (q - α) / (q - β) := by
    rw [rho_right hαβ hq]; field_simp; ring
  have e2 : 1 + rho (α ^ 2) (β ^ 2) (q ^ 2) = (q ^ 2 - α ^ 2) / (q ^ 2 - β ^ 2) := by
    rw [rho_right h1 h2]; field_simp; ring
  have p1 : 0 < 1 + rho α β q := by have := rho_nonneg (q := q) hαβ; linarith
  have p2 : 0 < 1 + rho (α ^ 2) (β ^ 2) (q ^ 2) := by
    have := rho_nonneg (q := q ^ 2) h1; linarith
  -- `1 + ρ ≤ (1 + ρ') (1 + r)/(1 + r/2) = (1 + ρ') · 2β/(α + β)`
  have h5 : 1 + rho α β q ≤ (1 + rho (α ^ 2) (β ^ 2) (q ^ 2)) * (2 * β / (α + β)) := by
    have e3 : (q ^ 2 - α ^ 2) / (q ^ 2 - β ^ 2) = (q - α) / (q - β) * ((q + α) / (q + β)) := by
      have : 0 < q + β := by linarith
      rw [div_mul_div_comm]; congr 1 <;> ring
    rw [e1, e2, e3, mul_assoc]
    refine le_mul_of_one_le_right (div_nonneg (by linarith) h3.le) ?_
    rw [div_mul_div_comm, one_le_div (by nlinarith)]
    nlinarith
  -- `(1 + r)/(1 + r/2) ≤ √(1 + r)`
  have h6 : 2 * β / (α + β) ≤ √(β / α) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hα]
    nlinarith [mul_nonneg hβ.le (sq_nonneg (β - α))]
  have h7 := h5.trans (mul_le_mul_of_nonneg_left h6 p2.le)
  refine ⟨h7, ?_⟩
  have h8 : 0 < √(β / α) := Real.sqrt_pos.2 (by positivity)
  have h9 := Real.log_le_log p1 h7
  rw [Real.log_mul p2.ne' h8.ne', Real.log_sqrt (by positivity)] at h9
  linarith

/-- (c): "If `q ≤ 0`, then `ρ ≤ (β-α)/α`, so `ln(1+ρ) ≤ L`." -/
theorem log_le_opposite (hα : 0 < α) (hαβ : α ≤ β) (hq : q ≤ 0) :
    rho α β q ≤ (β - α) / α ∧ Real.log (1 + rho α β q) ≤ Real.log (β / α) := by
  have h1 : rho α β q ≤ (β - α) / α := by
    rw [rho_left hαβ (hq.trans_lt hα)]
    exact div_le_div_of_nonneg_left (sub_nonneg.2 hαβ) hα (by linarith)
  refine ⟨h1, Real.log_le_log (by have := rho_nonneg (q := q) hαβ; linarith) ?_⟩
  have : β / α = 1 + (β - α) / α := by field_simp; ring
  linarith

end HenonNewhouse.Parabola
