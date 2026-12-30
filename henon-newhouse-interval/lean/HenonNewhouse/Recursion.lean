import Mathlib

/-!
# The recursion for the last three passages, and the total distortion

This file checks the constants of Section 8.7, "The last three passages" (Table 6, label `tab:rec`,
and Proposition 8.10, label `pr:rec`), and of Section 8.8, "Older passages, and the end of the
proof" (label `ss:old`), and the total of Proposition 8.1 (label `pr:dist`). The numbers `η_k`,
`n_k`, `R_k`, `Π_k` are the real numbers defined in the paper, with `Real.log`, `Real.exp` and
`Real.sqrt`; every enclosure is proved with rational bounds. The constants `w`, `d₀`, `Θ`, `Y_k` are
those of Table 2 (label `tab:const`) and of fact (C8), Table 5 (label `tab:Y`).
-/

open Finset

namespace HenonNewhouse.Recursion

/-! ### Rational bounds for `exp` and `log` -/

lemma exp_le_of_series {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : (∑ m ∈ range 9, x ^ m / m.factorial) + x ^ 9 * (9 + 1) / (Nat.factorial 9 * 9) ≤ y) :
    Real.exp x ≤ y := by
  have := Real.exp_bound' h0 h1 (n := 9) (by norm_num)
  exact this.trans (by exact_mod_cast h)

lemma le_exp_of_series {x y : ℝ} (h0 : 0 ≤ x)
    (h : y ≤ ∑ m ∈ range 9, x ^ m / m.factorial) : y ≤ Real.exp x :=
  h.trans (Real.sum_le_exp_of_nonneg h0 9)

/-! ### Constants -/

/-- `w = 1.153e-4`: "upper bound for (hole + neighbour), `451 · 2.4 · max H_i`". -/
noncomputable def w : ℝ := 1.153e-4

/-- `d₀ = 3e-4`: "distance to a fold below which we count a passage". -/
noncomputable def d0 : ℝ := 3e-4

/-- `Θ = 1.10e5`: "growth constant of (C8)". -/
noncomputable def Theta : ℝ := 1.10e5

/-- `P = ln(1 + 1/2.697)`. -/
noncomputable def P : ℝ := Real.log (1 + 1 / 2.697)

/-- `η(l) = 0.012 √(l/w) + 1.2e-4`, equation (5) (label `eq:eta`). -/
noncomputable def etaFun (l : ℝ) : ℝ := 0.012 * √(l / w) + 1.2e-4

/-- `ζ₀ = 0.0042`. -/
noncomputable def zeta0 : ℝ := 0.0042

/-- The bound for `|W_{m_{k-1}}|` used at the step `k`: `w` for `k = 1`, `2.74e-5` for `k = 2, 3`.
-/
noncomputable def wk (k : ℕ) : ℝ := if k = 1 then w else 2.74e-5

/-- `η₁ = η(w)`, `η₂ = η₃ = η(2.74e-5)`. -/
noncomputable def eta (k : ℕ) : ℝ := etaFun (wk k)

/-- `Π₀ = P`, `Π_k = Π_{k-1} + R_k/2 + η_k + ζ₀`, where `R_k = (Π_{k-1} + η_k)/2`. -/
noncomputable def Pi : ℕ → ℝ
  | 0 => P
  | k + 1 => Pi k + 1 / 2 * (1 / 2 * (Pi k + eta (k + 1))) + eta (k + 1) + zeta0

/-- `R_k = (Π_{k-1} + η_k)/2`. -/
noncomputable def R (k : ℕ) : ℝ := 1 / 2 * (Pi (k - 1) + eta k)

/-- `n_k = 1/(e^{Π_{k-1}} - 1)`. -/
noncomputable def n (k : ℕ) : ℝ := 1 / (Real.exp (Pi (k - 1)) - 1)

lemma Pi_succ (k : ℕ) : Pi (k + 1) = Pi k + 1 / 2 * R (k + 1) + eta (k + 1) + zeta0 := by
  simp [Pi, R]

/-! ### Table 6 (label `tab:rec`) -/

lemma P_mem : 0.315381 < P ∧ P < 0.315382 := by
  constructor
  · rw [P, Real.lt_log_iff_exp_lt (by norm_num)]
    refine lt_of_le_of_lt (exp_le_of_series (y := 1.3707817) (by norm_num) (by norm_num) ?_)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [P, Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le (b := 1.3707826) (by norm_num) (le_exp_of_series (by norm_num) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma eta_one : eta 1 = 0.01212 := by
  have : w / w = 1 := div_self (by norm_num [w])
  simp only [eta, wk, etaFun, ite_true, this, Real.sqrt_one]
  norm_num

lemma sqrt_mem : 0.48748 < √(2.74e-5 / w) ∧ √(2.74e-5 / w) < 0.48749 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num [w]
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num [w]

lemma eta_two_mem : 0.0059697 < eta 2 ∧ eta 2 < 0.0059699 := by
  obtain ⟨h1, h2⟩ := sqrt_mem
  simp only [eta, wk, etaFun]
  norm_num at h1 h2 ⊢
  constructor <;> linarith

lemma eta_three : eta 3 = eta 2 := by simp [eta, wk]

lemma R_one_mem : 0.1637505 ≤ R 1 ∧ R 1 ≤ 0.163751 := by
  obtain ⟨h1, h2⟩ := P_mem
  have h3 := eta_one
  simp only [R, Pi, Nat.sub_self]
  rw [h3]
  norm_num at h1 h2 ⊢
  constructor <;> linarith

lemma Pi_one_mem : 0.41357625 ≤ Pi 1 ∧ Pi 1 ≤ 0.4135775 := by
  obtain ⟨h1, h2⟩ := P_mem
  have h3 := eta_one
  simp only [Pi, zeta0, zero_add]
  rw [h3]
  norm_num at h1 h2 ⊢
  constructor <;> linarith

lemma R_two_mem : 0.209772 ≤ R 2 ∧ R 2 ≤ 0.209774 := by
  obtain ⟨h1, h2⟩ := Pi_one_mem
  obtain ⟨h3, h4⟩ := eta_two_mem
  have e : R 2 = 1 / 2 * (Pi 1 + eta 2) := rfl
  rw [e]
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> linarith

lemma Pi_two_mem : 0.528631 ≤ Pi 2 ∧ Pi 2 ≤ 0.528635 := by
  obtain ⟨h1, h2⟩ := Pi_one_mem
  obtain ⟨h3, h4⟩ := eta_two_mem
  obtain ⟨h5, h6⟩ := R_two_mem
  rw [Pi_succ 1, zeta0]
  norm_num at h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith

lemma R_three_mem : 0.2673 ≤ R 3 ∧ R 3 ≤ 0.267303 := by
  obtain ⟨h1, h2⟩ := Pi_two_mem
  obtain ⟨h3, h4⟩ := eta_two_mem
  have e : R 3 = 1 / 2 * (Pi 2 + eta 3) := rfl
  rw [e, eta_three]
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> linarith

lemma Pi_three_mem : 0.67245 ≤ Pi 3 ∧ Pi 3 ≤ 0.672457 := by
  obtain ⟨h1, h2⟩ := Pi_two_mem
  obtain ⟨h3, h4⟩ := eta_two_mem
  obtain ⟨h5, h6⟩ := R_three_mem
  rw [Pi_succ 2, zeta0, eta_three]
  norm_num at h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith

/-- An enclosure of `1/(e^x - 1)`. -/
lemma inv_exp_sub_one_mem {x a b lo hi : ℝ} (ha : 1 < a) (h1 : a ≤ Real.exp x)
    (h2 : Real.exp x ≤ b) (hlo : lo * (b - 1) ≤ 1) (hhi : 1 ≤ hi * (a - 1)) (hlo0 : 0 ≤ lo) :
    lo ≤ 1 / (Real.exp x - 1) ∧ 1 / (Real.exp x - 1) ≤ hi := by
  have h3 : 0 < Real.exp x - 1 := by linarith
  have hhi0 : 0 ≤ hi := by
    by_contra h
    nlinarith
  constructor
  · rw [le_div_iff₀ h3]; nlinarith
  · rw [div_le_iff₀ h3]; nlinarith

lemma n_one : n 1 = 2.697 := by
  have h : Real.exp P = 1 + 1 / 2.697 := Real.exp_log (by norm_num)
  simp only [n, Nat.sub_self, Pi, h]
  norm_num

lemma n_two_mem : 1.95228 ≤ n 2 ∧ n 2 ≤ 1.95231 := by
  obtain ⟨h1, h2⟩ := Pi_one_mem
  have e : n 2 = 1 / (Real.exp (Pi 1) - 1) := rfl
  rw [e]
  refine inv_exp_sub_one_mem (a := 1.512216) (b := 1.512219) (by norm_num) ?_ ?_ (by norm_num)
    (by norm_num) (by norm_num)
  · refine le_trans (le_exp_of_series (x := 0.41357625) (by norm_num) ?_) (Real.exp_le_exp.2 h1)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (Real.exp_le_exp.2 h2).trans (exp_le_of_series (by norm_num) (by norm_num) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma n_three_mem : 1.43551 ≤ n 3 ∧ n 3 ≤ 1.43553 := by
  obtain ⟨h1, h2⟩ := Pi_two_mem
  have e : n 3 = 1 / (Real.exp (Pi 2) - 1) := rfl
  rw [e]
  refine inv_exp_sub_one_mem (a := 1.696608) (b := 1.696615) (by norm_num) ?_ ?_ (by norm_num)
    (by norm_num) (by norm_num)
  · refine le_trans (le_exp_of_series (x := 0.528631) (by norm_num) ?_) (Real.exp_le_exp.2 h1)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (Real.exp_le_exp.2 h2).trans (exp_le_of_series (by norm_num) (by norm_num) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- **Table 6** (label `tab:rec`). Each value in the table is the exact value, rounded to the
nearest last digit. -/
theorem table_rec :
    (|eta 1 - 0.01212| ≤ 5e-6 ∧ |n 1 - 2.697| ≤ 5e-4 ∧ |R 1 - 0.1638| ≤ 5e-5 ∧
      |Pi 1 - 0.4136| ≤ 5e-5) ∧
    (|eta 2 - 0.00597| ≤ 5e-6 ∧ |n 2 - 1.952| ≤ 5e-4 ∧ |R 2 - 0.2098| ≤ 5e-5 ∧
      |Pi 2 - 0.5286| ≤ 5e-5) ∧
    (|eta 3 - 0.00597| ≤ 5e-6 ∧ |n 3 - 1.436| ≤ 5e-4 ∧ |R 3 - 0.2673| ≤ 5e-5 ∧
      |Pi 3 - 0.6725| ≤ 5e-5) := by
  obtain ⟨a1, a2⟩ := R_one_mem
  obtain ⟨b1, b2⟩ := Pi_one_mem
  obtain ⟨c1, c2⟩ := eta_two_mem
  obtain ⟨d1, d2⟩ := n_two_mem
  obtain ⟨e1, e2⟩ := R_two_mem
  obtain ⟨f1, f2⟩ := Pi_two_mem
  obtain ⟨g1, g2⟩ := n_three_mem
  obtain ⟨h1, h2⟩ := R_three_mem
  obtain ⟨i1, i2⟩ := Pi_three_mem
  rw [eta_one, n_one, eta_three]
  simp only [abs_le]
  norm_num at a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 g1 g2 h1 h2 i1 i2 ⊢
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### The inequalities used in the proof of Proposition 8.10 (label `pr:rec`) -/

/-- "`1.41 ≤ μ ≤ 2.7`" for `μ = 0.99 n_k`, and `n_k ≤ 2.7`, so that "the arc from `e` to the other
end of `W` has length at most `3.7 w'`". -/
theorem n_bounds {k : ℕ} (hk : k ∈ Finset.Icc 1 3) :
    1.41 ≤ 0.99 * n k ∧ n k ≤ 2.7 ∧ 1 + n k ≤ 3.7 := by
  obtain ⟨d1, d2⟩ := n_two_mem
  obtain ⟨g1, g2⟩ := n_three_mem
  have h1 := n_one
  simp only [Finset.mem_Icc] at hk
  obtain ⟨h, h'⟩ := hk
  norm_num at d1 d2 g1 g2 h1 ⊢
  interval_cases k
  · rw [h1]; norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma Pi_pos : ∀ k ∈ Finset.Icc 0 3, 0 < Pi k := by
  intro k hk
  obtain ⟨h1, -⟩ := P_mem
  obtain ⟨h2, -⟩ := Pi_one_mem
  obtain ⟨h3, -⟩ := Pi_two_mem
  obtain ⟨h4, -⟩ := Pi_three_mem
  simp only [Finset.mem_Icc] at hk
  obtain ⟨-, h⟩ := hk
  norm_num at h1 h2 h3 h4
  interval_cases k
  · simp only [Pi]; linarith
  all_goals linarith

lemma n_pos {k : ℕ} (hk : k ∈ Finset.Icc 1 3) : 0 < n k := by
  have := (n_bounds hk).1
  norm_num at this
  linarith

/-- "`ln(1 + 1/(0.99 n_k)) ≤ Π_{k-1} + ζ₀`." -/
theorem log_n_le {k : ℕ} (hk : k ∈ Finset.Icc 1 3) :
    Real.log (1 + 1 / (0.99 * n k)) ≤ Pi (k - 1) + zeta0 := by
  have hn := n_pos hk
  have hPi : 0 < Pi (k - 1) := Pi_pos _ (by simp only [Finset.mem_Icc] at hk ⊢; omega)
  have hexp : 1 < Real.exp (Pi (k - 1)) := Real.one_lt_exp_iff.2 hPi
  -- `1 + 1/(0.99 n) = 1 + (e^Π - 1)/0.99`
  have e : 1 + 1 / (0.99 * n k) = 1 + (Real.exp (Pi (k - 1)) - 1) / 0.99 := by
    rw [n]
    have : Real.exp (Pi (k - 1)) - 1 ≠ 0 := (sub_pos.2 hexp).ne'
    field_simp
  rw [e, Real.log_le_iff_le_exp (by have := sub_pos.2 hexp; positivity), Real.exp_add]
  have h1 : 1 + zeta0 ≤ Real.exp zeta0 := by linarith [Real.add_one_le_exp zeta0]
  -- `e^Π ≤ 1.71`
  have h2 : Real.exp (Pi (k - 1)) ≤ 1.7 := by
    have h3 : Pi (k - 1) ≤ 0.528635 := by
      obtain ⟨-, h1⟩ := P_mem
      obtain ⟨-, h2⟩ := Pi_one_mem
      obtain ⟨-, h3⟩ := Pi_two_mem
      simp only [Finset.mem_Icc] at hk
      obtain ⟨h, h'⟩ := hk
      norm_num at h1 h2 h3 ⊢
      interval_cases k
      · simp only [Nat.sub_self, Pi]; linarith
      · simpa using (by linarith : Pi 1 ≤ 105727 / 200000)
      · simpa using (by linarith : Pi 2 ≤ 105727 / 200000)
    refine (Real.exp_le_exp.2 h3).trans (exp_le_of_series (by norm_num) (by norm_num) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h4 : Real.exp (Pi (k - 1)) * (1 + zeta0) ≤ Real.exp (Pi (k - 1)) * Real.exp zeta0 := by
    gcongr
  refine le_trans ?_ h4
  rw [zeta0]
  norm_num at h2 ⊢
  linarith

/-- The right-hand side of Lemma 8.8 (label `le:alpha`), for `w' = |W_{m_{k-1}}|`. -/
noncomputable def alphaBound (μ w' : ℝ) : ℝ :=
  Real.exp 0.06 / (μ + 1) * ((μ / 2 + 3 / 4) * 0.012 * √(w' / w) + (μ / 2 + 3 / 2) * 1.2e-4) + 1e-8

lemma exp_six_le : Real.exp 0.06 ≤ 1.06184 := by
  refine exp_le_of_series (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma alphaBound_le_of {m s : ℝ} (hm : 1.42 ≤ m) (hs : 0.4 ≤ s) :
    Real.exp 0.06 / (m + 1) * ((m / 2 + 3 / 4) * 0.012 * s + (m / 2 + 3 / 2) * 1.2e-4) + 1e-8 ≤
      0.012 * s + 1.2e-4 := by
  have h1 := exp_six_le
  have hm1 : 0 < m + 1 := by norm_num at hm; linarith
  have h2 : 0 ≤ (m / 2 + 3 / 4) * 0.012 * s + (m / 2 + 3 / 2) * 1.2e-4 := by
    norm_num at hm hs
    have : 0 ≤ s := by linarith
    have : 0 ≤ m := by linarith
    positivity
  have h3 : Real.exp 0.06 * ((m / 2 + 3 / 4) * 0.012 * s + (m / 2 + 3 / 2) * 1.2e-4) ≤
      (0.012 * s + 1.2e-4 - 1e-8) * (m + 1) := by
    refine (mul_le_mul_of_nonneg_right h1 h2).trans ?_
    norm_num at hm hs ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hs)]
  have h4 : Real.exp 0.06 / (m + 1) *
      ((m / 2 + 3 / 4) * 0.012 * s + (m / 2 + 3 / 2) * 1.2e-4) ≤ 0.012 * s + 1.2e-4 - 1e-8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm1]
    exact h3
  linarith

/-- "The right-hand side in this lemma is at most `η_k` for `μ = n_k`, and also for
`μ = 0.99 n_k`." -/
theorem alphaBound_le {k : ℕ} (hk : k ∈ Finset.Icc 1 3) :
    alphaBound (n k) (wk k) ≤ eta k ∧ alphaBound (0.99 * n k) (wk k) ≤ eta k := by
  have hs : 0.4 ≤ √(wk k / w) := by
    refine Real.le_sqrt_of_sq_le ?_
    unfold wk
    split_ifs <;> norm_num [w]
  obtain ⟨g1, -⟩ := n_three_mem
  obtain ⟨d1, -⟩ := n_two_mem
  have h3 : 1.4210 ≤ 0.99 * n k := by
    simp only [Finset.mem_Icc] at hk
    obtain ⟨h, h'⟩ := hk
    norm_num at g1 d1 ⊢
    interval_cases k
    · rw [n_one]; norm_num
    · linarith
    · linarith
  have h4 : 0 < n k := n_pos hk
  constructor
  · exact alphaBound_le_of (by norm_num at h3 ⊢; linarith) hs
  · exact alphaBound_le_of (by norm_num at h3 ⊢; linarith) hs

lemma wk_le {k : ℕ} : wk k ≤ w := by
  unfold wk; split_ifs <;> norm_num [w]

lemma R_ge {k : ℕ} (hk : k ∈ Finset.Icc 1 3) : 0.16375 ≤ R k := by
  obtain ⟨h1, -⟩ := R_one_mem
  obtain ⟨h2, -⟩ := R_two_mem
  obtain ⟨h3, -⟩ := R_three_mem
  simp only [Finset.mem_Icc] at hk
  obtain ⟨h, h'⟩ := hk
  norm_num at h1 h2 h3 ⊢
  interval_cases k <;> linarith

/-- Proof of `(B_k)` in the far case: "the loss is at most
`∫_W |A| dt ≤ w'(1.3/1.084e-3 + 80) ≤ 0.148 ≤ R_k`". -/
theorem loss_far_le {k : ℕ} (hk : k ∈ Finset.Icc 1 3) {w' : ℝ} (hw : w' ≤ w) :
    w' * (1.3 / 1.084e-3 + 80) ≤ 0.148 ∧ (0.148 : ℝ) ≤ R k := by
  have h1 := R_ge hk
  constructor
  · unfold w at hw; norm_num at hw ⊢; linarith
  · norm_num at h1 ⊢; linarith

/-- Proof of `(A_k)` if `c_k` is between `e` and `W`: "In the window case, `L_k ≤ R_k ≤ Π_k`. In the
far case, `eq:Lk` gives `L_k ≤ w'/1.084e-3 ≤ 0.107 ≤ Π_k`." -/
theorem L_le {k : ℕ} (hk : k ∈ Finset.Icc 1 3) {w' : ℝ} (hw : w' ≤ w) :
    R k ≤ Pi k ∧ w' / 1.084e-3 ≤ 0.107 ∧ (0.107 : ℝ) ≤ Pi k := by
  have h1 := R_ge hk
  obtain ⟨-, a1⟩ := R_one_mem
  obtain ⟨-, a2⟩ := R_two_mem
  obtain ⟨-, a3⟩ := R_three_mem
  obtain ⟨b1, -⟩ := Pi_one_mem
  obtain ⟨b2, -⟩ := Pi_two_mem
  obtain ⟨b3, -⟩ := Pi_three_mem
  have h2 : R k ≤ Pi k := by
    simp only [Finset.mem_Icc] at hk
    obtain ⟨h, h'⟩ := hk
    norm_num at a1 a2 a3 b1 b2 b3
    interval_cases k <;> linarith
  refine ⟨h2, ?_, ?_⟩
  · unfold w at hw; norm_num at hw ⊢; linarith
  · norm_num at h1 ⊢; linarith

/-- Proof of `(A_k)`, far case: "the effect of the step is at most `R_k/2`, since `0.0675 ≤ R₁/2`,
`0.018 ≤ R₂/2` and `370 w' ≤ R_k/2`." For `k = 3` one needs `0.018 ≤ R₃/2`, which is also proved. -/
theorem effect_gamma_le : (0.0675 : ℝ) ≤ 1 / 2 * R 1 ∧ (0.018 : ℝ) ≤ 1 / 2 * R 2 ∧
    (0.018 : ℝ) ≤ 1 / 2 * R 3 ∧ ∀ k ∈ Finset.Icc 1 3, ∀ w' ≤ w, 370 * w' ≤ 1 / 2 * R k := by
  obtain ⟨h1, -⟩ := R_one_mem
  obtain ⟨h2, -⟩ := R_two_mem
  obtain ⟨h3, -⟩ := R_three_mem
  norm_num at h1 h2 h3 ⊢
  refine ⟨by linarith, by linarith, by linarith, fun k h h' w' hw => ?_⟩
  have h4 := R_ge (k := k) (by simp [h, h'])
  unfold w at hw
  norm_num at h4 hw
  linarith

/-- Proof of `(B_k)`, window case: "`2L_k ≤ ln(1+ρ*) ≤ Π_{k-1} + η_k = 2R_k`", so the loss, at most
`L_k + η(w')`, is at most `R_k + η_k`. -/
theorem loss_window_le {k : ℕ} {Lk loss : ℝ} (h1 : 2 * Lk ≤ Pi (k - 1) + eta k)
    (h2 : loss ≤ Lk + eta k) : Lk ≤ R k ∧ loss ≤ R k + eta k := by
  have : R k = 1 / 2 * (Pi (k - 1) + eta k) := rfl
  constructor <;> linarith

/-- Proof of `(A_k)`: the two sums that give `Π_k`. In the window case,
`Π_{k-1} + ζ₀ + η_k + L_k/2 ≤ Π_k`; in the far case, `Π_{k-1} + ζ₀ + R_k/2 ≤ Π_k`. -/
theorem Pi_step (k : ℕ) {Lk : ℝ} (h : Lk ≤ R (k + 1)) :
    Pi k + zeta0 + eta (k + 1) + 1 / 2 * Lk ≤ Pi (k + 1) ∧
      Pi k + zeta0 + 1 / 2 * R (k + 1) ≤ Pi (k + 1) := by
  have h0 : 0 ≤ eta (k + 1) := by unfold eta etaFun; positivity
  rw [Pi_succ]
  constructor <;> linarith

/-- "By Proposition `pr:rec` the loss of the last three steps is at most
`Σ_{k=1}^{3} (R_k + η_k) ≤ 0.665`." -/
theorem last_three_le : ∑ k ∈ Finset.Icc 1 3, (R k + eta k) ≤ 0.665 := by
  have e : Finset.Icc 1 3 = {1, 2, 3} := by decide
  obtain ⟨-, h1⟩ := R_one_mem
  obtain ⟨-, h2⟩ := R_two_mem
  obtain ⟨-, h3⟩ := R_three_mem
  obtain ⟨-, h4⟩ := eta_two_mem
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    eta_one, eta_three]
  norm_num at h1 h2 h3 h4 ⊢
  linarith

/-! ### Lengths of `W` at the passages -/

/-- Equation (7) (label `eq:len`) gives `1.4 Θ |W_{m_k}|² ≤ |W_{m_{k-1}}|`. "From
`|W_n| ≤ w = 1.153e-4` we get `|W_{m_1}| ≤ 2.74e-5`, `|W_{m_2}| ≤ 1.34e-5` and `|W_{m_k}| ≤ 9.4e-6`
for `k ≥ 3`." -/
theorem lengths {l : ℕ → ℝ} (h0 : l 0 ≤ w) (h : ∀ k, 1.4 * Theta * l (k + 1) ^ 2 ≤ l k) :
    l 1 ≤ 2.74e-5 ∧ l 2 ≤ 1.34e-5 ∧ ∀ k, 3 ≤ k → l k ≤ 9.4e-6 := by
  have key : ∀ {x y z : ℝ}, 1.4 * Theta * x ^ 2 ≤ y → y ≤ z → 0 ≤ z → ∀ t : ℝ, 0 ≤ t →
      z ≤ 1.4 * Theta * t ^ 2 → x ≤ t := by
    intro x y z h1 h2 _ t ht h3
    have h4 : 0 < 1.4 * Theta := by norm_num [Theta]
    have h5 : x ^ 2 ≤ t ^ 2 := le_of_mul_le_mul_left (h1.trans (h2.trans h3)) h4
    exact le_of_sq_le_sq h5 ht
  have h1 : l 1 ≤ 2.74e-5 :=
    key (h 0) h0 (by norm_num [w]) _ (by norm_num) (by norm_num [w, Theta])
  have h2 : l 2 ≤ 1.34e-5 := key (h 1) h1 (by norm_num) _ (by norm_num) (by norm_num [Theta])
  refine ⟨h1, h2, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact key (h 2) h2 (by norm_num) _ (by norm_num) (by norm_num [Theta])
  | succ k _ ih => exact key (h k) ih (by norm_num) _ (by norm_num) (by norm_num [Theta])

/-! ### Older passages, Section 8.8 (label `ss:old`) -/

/-- The numbers `Y_k` of Table 5 (label `tab:Y`, fact (C8)). "For `k ≥ 15` we take
`Y_k = Y_{k-9} Y_9 / d₀`". The value at `0` is not used. -/
noncomputable def Y : ℕ → ℝ
  | 0 => 0
  | 1 => 1.5e-10
  | 2 => 4.5e-7
  | 3 => 4.5e-7
  | 4 => 4.7e-4
  | 5 => 1.3e-3
  | 6 => 2.6e-2
  | 7 => 0.24
  | 8 => 30
  | 9 => 720
  | 10 => 1.4e4
  | 11 => 1.3e5
  | 12 => 1.6e7
  | 13 => 3.9e8
  | 14 => 7.9e9
  | k + 15 => Y (k + 6) * 720 / d0

/-- `Y̲_k = min_{i ≥ k} Y_i`. -/
noncomputable def Ymin (k : ℕ) : ℝ := ⨅ i, Y (k + i)

lemma Y_ge (k : ℕ) : 1.4e4 * 1.3 ^ k ≤ Y (k + 10) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_or_ge k 9 with hk | hk
    · interval_cases k <;> norm_num [Y, d0]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 := ih j (by omega)
      have e : Y (9 + j + 10) = Y (j + 10) * 720 / d0 := by
        rw [show 9 + j + 10 = j + 4 + 15 by ring, Y]
      rw [e, pow_add]
      norm_num [d0] at h1 ⊢
      have h2 : (0 : ℝ) < (13 / 10) ^ j := by positivity
      linarith

lemma Y_ge_const {k : ℕ} (hk : 10 ≤ k) : 1.4e4 ≤ Y k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine le_trans ?_ (Y_ge j)
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

lemma le_Ymin {k : ℕ} {y : ℝ} (h : ∀ i, y ≤ Y (k + i)) : y ≤ Ymin k := le_ciInf h

lemma Y_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Y k := by
  rcases lt_or_ge k 10 with h | h
  · interval_cases k <;> norm_num [Y]
  · exact lt_of_lt_of_le (by norm_num) (Y_ge_const h)

lemma le_Ymin_of_table {k : ℕ} {y : ℝ} (hy : y ≤ 1.4e4) (h : ∀ j ∈ Finset.Icc k 9, y ≤ Y j) :
    y ≤ Ymin k := by
  refine le_Ymin fun i => ?_
  rcases le_or_gt (k + i) 9 with h1 | h1
  · exact h _ (Finset.mem_Icc.2 ⟨Nat.le_add_right _ _, h1⟩)
  · exact hy.trans (Y_ge_const h1)

lemma Ymin_table : 4.5e-7 ≤ Ymin 3 ∧ 4.7e-4 ≤ Ymin 4 ∧ 1.3e-3 ≤ Ymin 5 ∧ 2.6e-2 ≤ Ymin 6 ∧
    0.24 ≤ Ymin 7 ∧ 30 ≤ Ymin 8 ∧ 720 ≤ Ymin 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine le_Ymin_of_table (by norm_num) fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    interval_cases j <;> norm_num [Y]

lemma Ymin_ge (k : ℕ) : 1.4e4 * 1.3 ^ k ≤ Ymin (k + 10) := by
  refine le_Ymin fun i => ?_
  rw [show k + 10 + i = (k + i) + 10 by ring]
  refine le_trans ?_ (Y_ge (k + i))
  have : (1.3 : ℝ) ^ k ≤ 1.3 ^ (k + i) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  exact mul_le_mul_of_nonneg_left this (by norm_num)

lemma geom_le (N : ℕ) : ∑ k ∈ range N, (1 / 1.3 : ℝ) ^ k ≤ 13 / 3 := by
  rw [geom_sum_eq (by norm_num)]
  norm_num
  have : (0 : ℝ) ≤ (10 / 13) ^ N := by positivity
  linarith

/-- The tail of the two sums: `Σ_{10 ≤ k ≤ M} 1/Y̲_k ≤ (13/3)/1.4e4`. -/
lemma tail_le (N : ℕ) : ∑ k ∈ range N, 1 / Ymin (k + 10) ≤ 13 / 3 / 1.4e4 := by
  have h1 : ∀ k ∈ range N, 1 / Ymin (k + 10) ≤ 1 / 1.4e4 * (1 / 1.3 : ℝ) ^ k := by
    intro k _
    refine (one_div_le_one_div_of_le (by positivity) (Ymin_ge k)).trans_eq ?_
    rw [one_div_pow, one_div_mul_one_div]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have := geom_le N
  norm_num at this ⊢
  linarith

lemma Ymin_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ Ymin k :=
  Real.iInf_nonneg fun _ => (Y_pos (by omega)).le

lemma sum_split (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (M : ℕ) :
    ∑ k ∈ Finset.Icc 4 M, f k ≤ f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + ∑ k ∈ range M, f (k + 10) := by
  have hsub : Finset.Icc 4 M ⊆ Finset.Icc 4 9 ∪ (range M).image (· + 10) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    rcases le_or_gt k 9 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨h1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k - 10, by simp; omega, by omega⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf _).trans ?_
  have hdis : Disjoint (Finset.Icc 4 9) ((range M).image (· + 10)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk'
    have := (Finset.mem_Icc.1 hk).2
    omega
  have e : Finset.Icc 4 9 = {4, 5, 6, 7, 8, 9} := by decide
  rw [Finset.sum_union hdis, Finset.sum_image (fun a _ b _ h => by simpa using h), e]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  linarith

/-- "The sum of `w/Y̲_k` over `k ≥ 4` is at most `0.339`"; the proof gives `0.33894`. -/
theorem sum_L_le (M : ℕ) : ∑ k ∈ Finset.Icc 4 M, w / Ymin k ≤ 0.33894 := by
  obtain ⟨-, h4, h5, h6, h7, h8, h9⟩ := Ymin_table
  have hw : 0 ≤ w := by norm_num [w]
  have b : ∀ {k : ℕ} {y : ℝ}, 0 < y → y ≤ Ymin k → w / Ymin k ≤ w / y := fun hy h =>
    div_le_div_of_nonneg_left hw hy h
  refine (sum_split (fun k => w / Ymin k) (fun k => ?_) M).trans ?_
  · exact div_nonneg hw (Real.iInf_nonneg fun i => by
      rcases Nat.eq_zero_or_pos (k + i) with h | h
      · rw [h]; simp [Y]
      · exact (Y_pos h).le)
  have ht : ∑ k ∈ range M, w / Ymin (k + 10) ≤ w * (13 / 3 / 1.4e4) := by
    have := mul_le_mul_of_nonneg_left (tail_le M) hw
    rw [Finset.mul_sum] at this
    simpa only [mul_one_div] using this
  have := b (by norm_num) h4
  have := b (by norm_num) h5
  have := b (by norm_num) h6
  have := b (by norm_num) h7
  have := b (by norm_num) h8
  have := b (by norm_num) h9
  norm_num [w] at *
  linarith

/-- The bound `min(9.4e-6, w d₀/Y̲_{k-1})` for `|W_{m_{k-1}}|`, `k ≥ 4`. -/
noncomputable def lenBound (k : ℕ) : ℝ := min 9.4e-6 (w * d0 / Ymin (k - 1))

/-- "The sum of the lengths is at most `2.97e-5`." -/
theorem sum_len_le (M : ℕ) : ∑ k ∈ Finset.Icc 4 M, lenBound k ≤ 2.97e-5 := by
  obtain ⟨-, h4, h5, h6, h7, h8, h9⟩ := Ymin_table
  have hw : 0 ≤ w * d0 := by norm_num [w, d0]
  have hY : ∀ k, 0 ≤ Ymin k := fun k => Real.iInf_nonneg fun i => by
    rcases Nat.eq_zero_or_pos (k + i) with h | h
    · rw [h]; simp [Y]
    · exact (Y_pos h).le
  have b : ∀ {k : ℕ} {y : ℝ}, 0 < y → y ≤ Ymin k → w * d0 / Ymin k ≤ w * d0 / y := fun hy h =>
    div_le_div_of_nonneg_left hw hy h
  refine (sum_split lenBound (fun k => le_min (by norm_num) (div_nonneg hw (hY _))) M).trans ?_
  have ht : ∑ k ∈ range M, lenBound (k + 10) ≤ w * d0 * (1 / 720 + 13 / 3 / 1.4e4) := by
    have h1 : ∑ k ∈ range M, lenBound (k + 10) ≤ ∑ k ∈ range (M + 1), w * d0 / Ymin (k + 9) := by
      refine (Finset.sum_le_sum fun k _ => min_le_right _ _).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => ?_
      · simp at hk ⊢; omega
      · exact div_nonneg hw (hY _)
    refine h1.trans ?_
    rw [Finset.sum_range_succ', mul_add, add_comm]
    refine add_le_add ?_ ?_
    · have := b (by norm_num) h9
      simpa only [mul_one_div] using this
    · have := mul_le_mul_of_nonneg_left (tail_le M) hw
      rw [Finset.mul_sum] at this
      simpa only [mul_one_div, add_assoc] using this
  have a1 : lenBound 4 ≤ 9.4e-6 := min_le_left _ _
  have a2 : lenBound 5 ≤ 9.4e-6 := min_le_left _ _
  have a3 : lenBound 6 ≤ 9.4e-6 := min_le_left _ _
  have a4 : lenBound 7 ≤ _ := (min_le_right _ _).trans (b (k := 6) (by norm_num) h6)
  have a5 : lenBound 8 ≤ _ := (min_le_right _ _).trans (b (k := 7) (by norm_num) h7)
  have a6 : lenBound 9 ≤ _ := (min_le_right _ _).trans (b (k := 8) (by norm_num) h8)
  norm_num [w, d0] at *
  linarith

/-- "The sum of `w/Y̲_k` over `k ≥ 4` is at most `0.339`, and the sum of the lengths is at most
`2.97e-5`. So the total loss of the steps `k ≥ 4` is at most `0.444`." -/
theorem older_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 4 M, (1.3 * (w / Ymin k) + 80 * lenBound k) ≤ 0.444 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := sum_L_le M
  have h2 := sum_len_le M
  norm_num at h1 h2 ⊢
  linarith

/-- "`1.12 < ln(450/120) = 1.3217…`". -/
theorem log_ratio : (1.12 : ℝ) < Real.log (450 / 120) ∧
    1.3217 < Real.log (450 / 120) ∧ Real.log (450 / 120) < 1.3218 := by
  have h1 : (1.3217 : ℝ) < Real.log (450 / 120) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num), show (1.3217 : ℝ) = 1 + 0.3217 by norm_num,
      Real.exp_add]
    have h2 := Real.exp_one_lt_d9
    have h3 : Real.exp 0.3217 ≤ 1.379471 := by
      refine exp_le_of_series (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h4 := Real.exp_pos 1
    have h5 := Real.exp_pos 0.3217
    norm_num at h2 h3 ⊢
    nlinarith
  refine ⟨lt_trans (by norm_num) h1, h1, ?_⟩
  rw [Real.log_lt_iff_lt_exp (by norm_num), show (1.3218 : ℝ) = 1 + 0.3218 by norm_num,
    Real.exp_add]
  have h2 := Real.exp_one_gt_d9
  have h3 : 1.3796 ≤ Real.exp 0.3218 := by
    refine le_exp_of_series (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  norm_num at h2 h3 ⊢
  nlinarith

/-- **End of the proof of Proposition 8.1** (label `pr:dist`). Let `loss k` be the loss of the step
`k`, `1 ≤ k ≤ M`, and `start` the loss before the oldest passage. The hypotheses are `(B_k)` "for
`1 ≤ k ≤ min(3, M)`", equation (10) (label `eq:old`) for the older steps, with the bounds of Section
8.8 (label `ss:old`) for `L_k` and for the lengths, and "the loss is at most `80 w ≤ 0.010`" before
the oldest passage. "The total is at most `0.665 + 0.444 + 0.010 < 1.12`." -/
theorem total_loss_lt {M : ℕ} {loss Lk len : ℕ → ℝ} {start : ℝ}
    (hB : ∀ k ∈ Finset.Icc 1 3, k ≤ M → loss k ≤ R k + eta k)
    (hold : ∀ k ∈ Finset.Icc 4 M, loss k ≤ 1.3 * Lk k + 80 * len (k - 1))
    (hL : ∀ k ∈ Finset.Icc 4 M, Lk k ≤ w / Ymin k)
    (hlen : ∀ k ∈ Finset.Icc 4 M, len (k - 1) ≤ min 9.4e-6 (w * d0 / Ymin (k - 1)))
    (hstart : start ≤ 80 * w) :
    start + ∑ k ∈ Finset.Icc 1 M, loss k < 1.12 := by
  have h1 : ∑ k ∈ Finset.Icc 1 M, loss k ≤
      ∑ k ∈ Finset.Icc 1 3, (R k + eta k) +
        ∑ k ∈ Finset.Icc 4 M, (1.3 * (w / Ymin k) + 80 * lenBound k) := by
    have hsplit : Finset.Icc 1 M = (Finset.Icc 1 M).filter (· ≤ 3) ∪ Finset.Icc 4 M := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
    have hdis : Disjoint ((Finset.Icc 1 M).filter (· ≤ 3)) (Finset.Icc 4 M) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk hk'
      omega
    rw [hsplit, Finset.sum_union hdis]
    refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
    · refine (Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.Icc 1 M).filter (· ≤ 3))
          (f := fun k => R k + eta k) ?_ ?_)
      · simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        exact hB k (Finset.mem_Icc.2 ⟨hk.1.1, hk.2⟩) hk.1.2
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        exact Finset.mem_Icc.2 ⟨hk.1.1, hk.2⟩
      · intro k hk _
        have h2 := R_ge hk
        have h3 : 0 ≤ eta k := by unfold eta etaFun; positivity
        norm_num at h2
        linarith
    · have h2 := hold k hk
      have h3 := hL k hk
      have h4 := hlen k hk
      unfold lenBound
      norm_num at h2 h3 h4 ⊢
      linarith [h4.1, h4.2, min_le_left (47 / 5000000 : ℝ) (w * d0 / Ymin (k - 1)),
        (le_min h4.1 h4.2 : len (k - 1) ≤ min (47 / 5000000 : ℝ) (w * d0 / Ymin (k - 1)))]
  have h2 := last_three_le
  have h3 := older_le M
  have h4 : 80 * w ≤ 0.010 := by norm_num [w]
  norm_num at h2 h3 h4 ⊢
  linarith

end HenonNewhouse.Recursion
