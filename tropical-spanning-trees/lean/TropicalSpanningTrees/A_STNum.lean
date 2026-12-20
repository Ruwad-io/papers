/-
# Article A1 — the numerical estimates of `lem:epsKn` and of the proof of `thm:main`

Everything here is real analysis on explicit expressions; all constants are checked in Lean
(`norm_num` with `exp 1 < 2.7182818286`).
-/
import Mathlib

open Finset Real

namespace TropicalSpanningTrees.A

theorem log_sub_one_add_inv_le {x : ℝ} (hx : 1 < x) : log (x - 1) + 1 / x ≤ log x := by
  have hx0 : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (x - 1) / x by apply div_pos <;> linarith)
  rw [Real.log_div (by linarith) hx0.ne'] at h
  have : (x - 1) / x - 1 = - (1 / x) := by field_simp; ring
  linarith

/-- `∑_{k=3}^m 1/(k-1) ≤ log (m-1)`. -/
theorem sum_inv_le_log (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Ico 3 (m + 1), (1 : ℝ) / ((k : ℝ) - 1) ≤ log ((m : ℝ) - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have := log_sub_one_add_inv_le (x := (m : ℝ)) (by linarith)
    push_cast
    simp only [add_sub_cancel_right]
    linarith

/-- `∑_{k=2}^m 1/(2k-1) ≤ ½ log (2m-1)`. -/
theorem sum_odd_inv_le_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Ico 2 (m + 1), (1 : ℝ) / (2 * (k : ℝ) - 1) ≤ log (2 * (m : ℝ) - 1) / 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h := Real.log_le_sub_one_of_pos
      (show 0 < (2 * (m : ℝ) - 1) / (2 * m + 1) by apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) (by linarith)] at h
    have e : (2 * (m : ℝ) - 1) / (2 * m + 1) - 1 = - (2 / (2 * m + 1)) := by
      field_simp; ring
    push_cast
    have e2 : 2 * ((m : ℝ) + 1) - 1 = 2 * m + 1 := by ring
    rw [e2]
    have : (1 : ℝ) / (2 * m + 1) = (2 / (2 * m + 1)) / 2 := by field_simp
    linarith

theorem prod_le_exp_sum {s : Finset ℕ} (a : ℕ → ℝ) (ha : ∀ k ∈ s, 0 ≤ 1 + a k) :
    ∏ k ∈ s, (1 + a k) ≤ exp (∑ k ∈ s, a k) := by
  rw [Real.exp_sum]
  refine prod_le_prod₀ ha fun k _ => ?_
  have := Real.add_one_le_exp (a k); linarith

/-- The constant of `εA`: `(9/8)^{8/3} e^{9/4} 3^{-1/4} ≤ 10`, in logarithmic form. -/
theorem constA : -(8 / 3) * log (8 / 9) + 9 / 4 - log 3 / 4 ≤ log 10 := by
  have h89 : log (8 / 9 : ℝ) = - log (9 / 8) := by
    rw [show (8 / 9 : ℝ) = (9 / 8)⁻¹ by norm_num, Real.log_inv]
  set q : ℝ := (9 / 8) ^ 32 / (3 ^ 3 * 10 ^ 12)
  have hq : log q = 32 * log (9 / 8) - (3 * log 3 + 12 * log 10) := by
    simp only [q]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have he : exp 27 ≤ (2.7182818286 : ℝ) ^ 27 := by
    rw [show (27 : ℝ) = (27 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 27
  have hqe : q * exp 27 ≤ 1 := by
    have hq0 : 0 ≤ q := by positivity
    calc q * exp 27 ≤ q * (2.7182818286 : ℝ) ^ 27 := mul_le_mul_of_nonneg_left he hq0
      _ ≤ 1 := by simp only [q]; norm_num
  have hl : log (q * exp 27) ≤ 0 := Real.log_nonpos (by positivity) hqe
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, hq] at hl
  rw [h89]; linarith

/-- The constant of `εB`: `(3/2)^{3/2} e^{3/2} ≤ 9`, in logarithmic form. -/
theorem constB : -(3 / 2) * log (2 / 3) + 3 / 2 ≤ log 9 := by
  have h23 : log (2 / 3 : ℝ) = - log (3 / 2) := by
    rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  set q : ℝ := (3 / 2) ^ 3 / 81
  have hq : log q = 3 * log (3 / 2) - log 81 := by
    simp only [q]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have h81 : log (81 : ℝ) = 2 * log 9 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have he : exp 3 ≤ (2.7182818286 : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  have hqe : q * exp 3 ≤ 1 := by
    have hq0 : 0 ≤ q := by positivity
    calc q * exp 3 ≤ q * (2.7182818286 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left he hq0
      _ ≤ 1 := by simp only [q]; norm_num
  have hl : log (q * exp 3) ≤ 0 := Real.log_nonpos (by positivity) hqe
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, hq, h81] at hl
  rw [h23]; linarith

theorem pow_eq_exp {x : ℝ} (hx : 0 < x) (j : ℕ) : x ^ j = exp (j * log x) := by
  rw [Real.exp_natCast_mul, Real.exp_log hx]

/-- The analytic part of `εA` in `lem:epsKn`: for `n ≥ 54`, `m = ⌊n/3⌋`, `r₀ = n - 3m`,
`c = max(0, 1/9 - 3r₀/n)` and any `β` with `β_k ≤ 1` and `β_k ≥ 1 - 2/(k-1)`,
`∏_{k=3}^m (1 - c β_k) ≤ 10 n^{1/4} (8/9)^{n/3}`. -/
theorem epsA_num (n : ℕ) (hn : 54 ≤ n) (β : ℕ → ℝ) (hβ1 : ∀ k, β k ≤ 1)
    (hβ2 : ∀ k : ℕ, 2 ≤ k → 1 - 2 / ((k : ℝ) - 1) ≤ β k) :
    ∏ k ∈ Ico 3 (n / 3 + 1), (1 - max 0 (1 / 9 - 3 * ((n - 3 * (n / 3) : ℕ) : ℝ) / n) * β k) ≤
      10 * (n : ℝ) ^ ((1 : ℝ) / 4) * (8 / 9 : ℝ) ^ ((n : ℝ) / 3) := by
  set m := n / 3 with hmdef
  have h3m : 3 * m ≤ n := Nat.mul_div_le n 3
  have h3m' : n < 3 * m + 3 := by omega
  have hr0 : n - 3 * m ≤ 2 := by omega
  have hm18 : 18 ≤ m := by omega
  have hnR : (54 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr0R : ((n - 3 * m : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hr0
  have hr0R' : (0 : ℝ) ≤ ((n - 3 * m : ℕ) : ℝ) := Nat.cast_nonneg _
  set c := 1 / 9 - 3 * ((n - 3 * m : ℕ) : ℝ) / n with hcdef
  have hc0 : 0 ≤ c := by
    have : 3 * ((n - 3 * m : ℕ) : ℝ) / n ≤ 1 / 9 := by rw [div_le_iff₀ hn0]; nlinarith
    linarith
  have hc9 : c ≤ 1 / 9 := by
    have : 0 ≤ 3 * ((n - 3 * m : ℕ) : ℝ) / n := by positivity
    linarith
  rw [max_eq_right hc0]
  have hfac : ∀ k ∈ Ico 3 (m + 1), 0 ≤ 1 - c * β k ∧
      1 - c * β k ≤ (1 - c) * (1 + 1 / (4 * ((k : ℝ) - 1))) := by
    intro k hk
    have hk3 : 3 ≤ k := (mem_Ico.1 hk).1
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    constructor
    · have := mul_le_mul_of_nonneg_left (hβ1 k) hc0; linarith
    · have hb := mul_le_mul_of_nonneg_left (hβ2 k (by omega)) hc0
      have e : (1 - c) * (1 + 1 / (4 * ((k : ℝ) - 1))) = 1 - c + (1 - c) / (4 * ((k : ℝ) - 1)) := by
        field_simp
      have e2 : c * (1 - 2 / ((k : ℝ) - 1)) = c - 2 * c / ((k : ℝ) - 1) := by
        field_simp
      have h3 : 2 * c / ((k : ℝ) - 1) ≤ (1 - c) / (4 * ((k : ℝ) - 1)) := by
        rw [div_le_div_iff₀ hk1 (by positivity)]; nlinarith
      rw [e]; linarith
  have hP1 : ∏ k ∈ Ico 3 (m + 1), (1 - c * β k) ≤
      ∏ k ∈ Ico 3 (m + 1), ((1 - c) * (1 + 1 / (4 * ((k : ℝ) - 1)))) :=
    prod_le_prod₀ (fun k hk => (hfac k hk).1) (fun k hk => (hfac k hk).2)
  rw [prod_mul_distrib, prod_const, Nat.card_Ico] at hP1
  have hS : ∏ k ∈ Ico 3 (m + 1), (1 + 1 / (4 * ((k : ℝ) - 1))) ≤ exp (log m / 4) := by
    refine (prod_le_exp_sum (fun k : ℕ => 1 / (4 * ((k : ℝ) - 1))) ?_).trans ?_
    · intro k hk
      have hkR : (3 : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
      have : 0 ≤ 1 / (4 * ((k : ℝ) - 1)) := by apply div_nonneg <;> linarith
      linarith
    · apply Real.exp_le_exp.2
      have e : ∑ k ∈ Ico 3 (m + 1), 1 / (4 * ((k : ℝ) - 1)) =
          (∑ k ∈ Ico 3 (m + 1), 1 / ((k : ℝ) - 1)) / 4 := by
        rw [sum_div]; refine sum_congr rfl fun k _ => ?_; field_simp
      rw [e]
      have h1 := sum_inv_le_log m (by omega)
      have hmR : (18 : ℝ) ≤ m := by exact_mod_cast hm18
      have h2 : log ((m : ℝ) - 1) ≤ log m := Real.log_le_log (by linarith) (by linarith)
      linarith
  have hc1 : 0 < 1 - c := by linarith
  have hlog : log (1 - c) ≤ log (8 / 9) + 27 / (4 * n) := by
    have h1 : 1 - c ≤ 8 / 9 * (1 + 27 / (4 * n)) := by
      have : 3 * ((n - 3 * m : ℕ) : ℝ) / n ≤ 6 / n := by
        rw [div_le_div_iff_of_pos_right hn0]; linarith
      have e : 8 / 9 * (1 + 27 / (4 * (n : ℝ))) = 8 / 9 + 6 / n := by field_simp; ring
      rw [e, hcdef]; linarith
    have h2 := Real.log_le_log hc1 h1
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + 27 / (4 * (n : ℝ)) by positivity)
    linarith
  have hmR : (18 : ℝ) ≤ m := by exact_mod_cast hm18
  have hj : ((m + 1 - 3 : ℕ) : ℝ) = m - 2 := by
    rw [show m + 1 - 3 = m - 2 by omega, Nat.cast_sub (by omega)]; norm_num
  have hL : log (8 / 9 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  -- left side as an exponential
  have hLHS : ∏ k ∈ Ico 3 (m + 1), (1 - c * β k) ≤
      exp ((m - 2) * (log (8 / 9) + 27 / (4 * n)) + log m / 4) := by
    refine hP1.trans ?_
    rw [pow_eq_exp hc1, hj, Real.exp_add]
    refine mul_le_mul ?_ hS (prod_nonneg fun k hk => ?_) (Real.exp_pos _).le
    · apply Real.exp_le_exp.2
      exact mul_le_mul_of_nonneg_left hlog (by linarith)
    · have hkR : (3 : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
      have : 0 ≤ 1 / (4 * ((k : ℝ) - 1)) := by apply div_nonneg <;> linarith
      linarith
  have hRHS : 10 * (n : ℝ) ^ ((1 : ℝ) / 4) * (8 / 9 : ℝ) ^ ((n : ℝ) / 3) =
      exp (log 10 + log n / 4 + log (8 / 9) * (n / 3)) := by
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos (by norm_num), Real.exp_add, Real.exp_add,
      Real.exp_log (by norm_num)]
    ring_nf
  rw [hRHS]
  refine hLHS.trans (Real.exp_le_exp.2 ?_)
  have hA := constA
  have h1 : (m - 2 : ℝ) * (27 / (4 * n)) ≤ 9 / 4 := by
    have : (3 * m : ℝ) ≤ n := by exact_mod_cast h3m
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have h2 : log (m : ℝ) ≤ log n - log 3 := by
    rw [← Real.log_div hn0.ne' (by norm_num)]
    have : (3 * m : ℝ) ≤ n := by exact_mod_cast h3m
    exact Real.log_le_log (by linarith) (by linarith)
  have h3 : (m - 2 : ℝ) * log (8 / 9) ≤ (n / 3 - 8 / 3) * log (8 / 9) := by
    have : (n : ℝ) ≤ 3 * m + 2 := by
      have : n ≤ 3 * m + 2 := by omega
      exact_mod_cast this
    apply mul_le_mul_of_nonpos_right _ hL.le; linarith
  nlinarith

/-- The analytic part of `εB` in `lem:epsKn`: for `n ≥ 4`, `m = ⌊n/2⌋` and `0 ≤ e₀ ≤ n(n-1)/3`,
`∏_{k=2}^m min(1, e₀(k-1)/(m(m-1)(2k-1)) + 1/(2k-1)) ≤ 9 n^{1/4} (2/3)^{n/2}`. -/
theorem epsB_num (n : ℕ) (hn : 4 ≤ n) (e0 : ℝ) (he0 : 0 ≤ e0)
    (he : e0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 3) :
    ∏ k ∈ Ico 2 (n / 2 + 1), min 1 (e0 * ((k : ℝ) - 1) /
        (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) - 1) * (2 * (k : ℝ) - 1)) + 1 / (2 * (k : ℝ) - 1)) ≤
      9 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2) := by
  set m := n / 2 with hmdef
  have h2m : 2 * m ≤ n := Nat.mul_div_le n 2
  have h2m' : n < 2 * m + 2 := by omega
  have hm2 : 2 ≤ m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2mR : (2 * m : ℝ) ≤ n := by exact_mod_cast h2m
  have h2mR' : (n : ℝ) ≤ 2 * m + 1 := by
    have : n ≤ 2 * m + 1 := by omega
    exact_mod_cast this
  have he' : e0 ≤ (2 * m + 1) * (2 * m) / 3 := by
    refine he.trans ?_
    apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
  set b : ℕ → ℝ := fun k => 3 / (2 * ((m : ℝ) - 1)) + 1 / (2 * (2 * (k : ℝ) - 1))
  have hfac : ∀ k ∈ Ico 2 (m + 1), 0 ≤ min 1 (e0 * ((k : ℝ) - 1) /
        ((m : ℝ) * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1)) + 1 / (2 * (k : ℝ) - 1)) ∧
      min 1 (e0 * ((k : ℝ) - 1) /
        ((m : ℝ) * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1)) + 1 / (2 * (k : ℝ) - 1)) ≤
        2 / 3 * (1 + b k) := by
    intro k hk
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_Ico.1 hk).2
    have ha : (3 : ℝ) ≤ 2 * k - 1 := by linarith
    have hM : 0 < (m : ℝ) * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1) := by
      apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    constructor
    · apply le_min (by norm_num)
      have : 0 ≤ e0 * ((k : ℝ) - 1) := mul_nonneg he0 (by linarith)
      positivity
    · refine (min_le_right _ _).trans ?_
      have h1 : e0 * ((k : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1)) ≤
          (2 * m + 1) * (2 * m) / 3 * ((k : ℝ) - 1) /
            ((m : ℝ) * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1)) := by
        apply div_le_div_of_nonneg_right _ hM.le
        exact mul_le_mul_of_nonneg_right he' (by linarith)
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      have hk1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
      refine (add_le_add h1 le_rfl).trans ?_
      have eX : (2 * m + 1) * (2 * m) / 3 * ((k : ℝ) - 1) /
            ((m : ℝ) * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1)) + 1 / (2 * (k : ℝ) - 1) =
          (2 * (2 * m + 1) * ((k : ℝ) - 1) + 3 * ((m : ℝ) - 1)) /
            (3 * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1)) := by
        field_simp
      rw [eX]
      simp only [b]
      rw [div_le_iff₀ (by apply mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))]
      have e : 2 / 3 * (1 + (3 / (2 * ((m : ℝ) - 1)) + 1 / (2 * (2 * (k : ℝ) - 1)))) *
          (3 * ((m : ℝ) - 1) * (2 * (k : ℝ) - 1)) =
          2 * ((m : ℝ) - 1) * (2 * k - 1) + 3 * (2 * k - 1) + ((m : ℝ) - 1) := by
        field_simp; ring
      rw [e]; nlinarith
  have hP1 := prod_le_prod₀ (fun k hk => (hfac k hk).1) (fun k hk => (hfac k hk).2)
  rw [prod_mul_distrib, prod_const, Nat.card_Ico] at hP1
  refine hP1.trans ?_
  have hb0 : ∀ k ∈ Ico 2 (m + 1), 0 ≤ 1 + b k := by
    intro k hk
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
    have : 0 ≤ b k := by
      simp only [b]
      have : 0 < (m : ℝ) - 1 := by linarith
      have : 0 < 2 * (k : ℝ) - 1 := by linarith
      positivity
    linarith
  have hS := prod_le_exp_sum (s := Ico 2 (m + 1)) b hb0
  have hsum : ∑ k ∈ Ico 2 (m + 1), b k ≤ 3 / 2 + log n / 4 := by
    simp only [b]
    rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
    have e1 : ((m + 1 - 2 : ℕ) : ℝ) * (3 / (2 * ((m : ℝ) - 1))) = 3 / 2 := by
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      rw [show m + 1 - 2 = m - 1 by omega, Nat.cast_sub (by omega)]
      field_simp; ring
    have e2 : ∑ k ∈ Ico 2 (m + 1), 1 / (2 * (2 * (k : ℝ) - 1)) =
        (∑ k ∈ Ico 2 (m + 1), 1 / (2 * (k : ℝ) - 1)) / 2 := by
      rw [sum_div]; refine sum_congr rfl fun k _ => ?_; field_simp
    rw [e1, e2]
    have h1 := sum_odd_inv_le_log m (by omega)
    have h2 : log (2 * (m : ℝ) - 1) ≤ log n := Real.log_le_log (by linarith) (by linarith)
    linarith
  have hj : ((m + 1 - 2 : ℕ) : ℝ) = m - 1 := by
    rw [show m + 1 - 2 = m - 1 by omega, Nat.cast_sub (by omega)]; norm_num
  have hL : log (2 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hLHS : (2 / 3 : ℝ) ^ (m + 1 - 2) * ∏ k ∈ Ico 2 (m + 1), (1 + b k) ≤
      exp ((m - 1) * log (2 / 3) + (3 / 2 + log n / 4)) := by
    rw [pow_eq_exp (by norm_num), hj, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hS.trans (Real.exp_le_exp.2 hsum)) (Real.exp_pos _).le
  have hRHS : 9 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2) =
      exp (log 9 + log n / 4 + log (2 / 3) * (n / 2)) := by
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos (by norm_num), Real.exp_add, Real.exp_add,
      Real.exp_log (by norm_num)]
    ring_nf
  rw [hRHS]
  refine hLHS.trans (Real.exp_le_exp.2 ?_)
  have hB := constB
  have h3 : ((m : ℝ) - 1) * log (2 / 3) ≤ (n / 2 - 3 / 2) * log (2 / 3) := by
    apply mul_le_mul_of_nonpos_right _ hL.le; linarith
  nlinarith

/-- `S(n) = (9/8)^{n/3} / (80 n^{1/4})`. -/
noncomputable def Sn (n : ℕ) : ℝ := (9 / 8 : ℝ) ^ ((n : ℝ) / 3) / (80 * (n : ℝ) ^ ((1 : ℝ) / 4))

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 100000 in
theorem small_check : ∀ n < 144, 1 ≤ n → 9 ^ (4 * n) ≤ 80 ^ 12 * n ^ 3 * 8 ^ (4 * n) := by decide

theorem rp3 {x : ℝ} (hx : 0 < x) (n j k : ℕ) (hk : k = 3 * j) :
    (x ^ ((n : ℝ) / 3)) ^ k = x ^ (n * j) := by
  subst hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast]
  congr 1; push_cast; field_simp

theorem rp2 {x : ℝ} (hx : 0 < x) (n j k : ℕ) (hk : k = 2 * j) :
    (x ^ ((n : ℝ) / 2)) ^ k = x ^ (n * j) := by
  subst hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast]
  congr 1; push_cast; field_simp

theorem rpow_div_pow {x : ℝ} (hx : 0 < x) (n : ℕ) (q j : ℕ) (hq : 0 < q) :
    (x ^ ((n : ℝ) / q)) ^ (q * j) = x ^ (n * j) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast]
  congr 1; push_cast; field_simp

/-- `S(n) ≤ 1` for `1 ≤ n ≤ 143` (`rem:range`). -/
theorem Sn_le_one {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ 143) : Sn n ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  unfold Sn
  rw [div_le_one (by positivity)]
  have hA : 0 ≤ (9 / 8 : ℝ) ^ ((n : ℝ) / 3) := by positivity
  have hB : 0 ≤ 80 * (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  refine (pow_le_pow_iff_left₀ hA hB (by norm_num : (12 : ℕ) ≠ 0)).1 ?_
  have e1 : ((9 / 8 : ℝ) ^ ((n : ℝ) / 3)) ^ 12 = (9 / 8 : ℝ) ^ (n * 4) := by
    rw [show (12 : ℕ) = 3 * 4 by norm_num]; exact rpow_div_pow (by norm_num) n 3 4 (by norm_num)
  have e2 : (80 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 12 = 80 ^ 12 * (n : ℝ) ^ 3 := by
    rw [mul_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast]; norm_num
  rw [e1, e2]
  have := small_check n (by omega) h1
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm n 4]
  exact_mod_cast this

theorem eps_A_eq {n : ℕ} (h1 : 1 ≤ n) :
    10 * (n : ℝ) ^ ((1 : ℝ) / 4) * (8 / 9 : ℝ) ^ ((n : ℝ) / 3) = 1 / (8 * Sn n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  unfold Sn
  have h : (8 / 9 : ℝ) ^ ((n : ℝ) / 3) = ((9 / 8 : ℝ) ^ ((n : ℝ) / 3))⁻¹ := by
    rw [← Real.inv_rpow (by norm_num)]; norm_num
  rw [h]
  have : 0 < (9 / 8 : ℝ) ^ ((n : ℝ) / 3) := by positivity
  have : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  field_simp
  ring

theorem n_pow_decay (n : ℕ) (hn : 144 ≤ n) :
    (n : ℝ) ^ 12 * (3 / 8 : ℝ) ^ n ≤ (144 : ℝ) ^ 12 * (3 / 8 : ℝ) ^ 144 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    refine le_trans ?_ ih
    have hnR : (144 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) / n ≤ 145 / 144 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : (((n : ℝ) + 1) / n) ^ 12 ≤ (145 / 144 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by positivity) h1 12
    have h3 : ((n : ℝ) + 1) ^ 12 = (n : ℝ) ^ 12 * (((n : ℝ) + 1) / n) ^ 12 := by
      rw [div_pow]; field_simp
    push_cast
    rw [h3, pow_succ]
    have h4 : (145 / 144 : ℝ) ^ 12 * (3 / 8) ≤ 1 := by norm_num
    have h5 : 0 ≤ (n : ℝ) ^ 12 * (3 / 8 : ℝ) ^ n := by positivity
    calc (n : ℝ) ^ 12 * (((n : ℝ) + 1) / n) ^ 12 * ((3 / 8 : ℝ) ^ n * (3 / 8))
        = ((n : ℝ) ^ 12 * (3 / 8 : ℝ) ^ n) * ((((n : ℝ) + 1) / n) ^ 12 * (3 / 8)) := by ring
      _ ≤ ((n : ℝ) ^ 12 * (3 / 8 : ℝ) ^ n) * 1 := by
          apply mul_le_mul_of_nonneg_left _ h5; nlinarith
      _ = (n : ℝ) ^ 12 * (3 / 8 : ℝ) ^ n := mul_one _

/-- The final inequality of the proof of `thm:main`: if `n ≥ 144`, `S = S(n) > 1` and `s < S`, then
`(3s+1) εA + ((2s+1)(s+|E|+1)+1) εB < 1` with the bounds of `lem:epsKn`. -/
theorem main_num (n : ℕ) (hn : 144 ≤ n) (s : ℕ) (hS : 1 < Sn n) (hs : (s : ℝ) < Sn n) :
    (3 * s + 1 : ℝ) * (10 * (n : ℝ) ^ ((1 : ℝ) / 4) * (8 / 9 : ℝ) ^ ((n : ℝ) / 3)) +
      ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) *
        (9 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2)) < 1 := by
  have h1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  set S := Sn n with hSdef
  rw [eps_A_eq h1]
  have hS0 : 0 < S := by linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  -- first term
  have hA : (3 * s + 1 : ℝ) * (1 / (8 * S)) < 1 / 2 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
  -- second term
  set Q := (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2) with hQ
  have hQ0 : 0 < Q := by positivity
  have hN : ((n.choose 2 : ℕ) : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_choose_two]
    have : (144 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hfac : ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) ≤ 3 * S * (S + (n : ℝ) ^ 2) := by
    have hc : (0 : ℝ) ≤ (n.choose 2 : ℕ) := Nat.cast_nonneg _
    have e1 : ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) ≤
        (2 * s + 1) * (s + (n.choose 2 : ℕ) + 2) := by nlinarith
    refine e1.trans ?_
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  -- `Y₁ = S² Q ≤ 1/6400` and `Y₂ = S n² Q ≤ 1/100`
  set T := (9 / 8 : ℝ) ^ ((n : ℝ) / 3) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2) with hT
  have hT0 : 0 < T := by positivity
  have hq0 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast h1) (by norm_num)
  have hY1 : S ^ 2 * Q ≤ 1 / 6400 := by
    have e : S ^ 2 * Q = (9 / 8 : ℝ) ^ ((n : ℝ) / 3) * T / (6400 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
      simp only [hSdef, Sn, hQ, hT]
      have : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h6 : ((9 / 8 : ℝ) ^ ((n : ℝ) / 3) * T) ^ 6 ≤ 1 := by
      have e6 : ((9 / 8 : ℝ) ^ ((n : ℝ) / 3) * T) ^ 6 =
          ((9 / 8 : ℝ) ^ 4 * (2 / 3) ^ 3) ^ n := by
        simp only [hT]
        rw [show (9 / 8 : ℝ) ^ ((n : ℝ) / 3) * ((9 / 8 : ℝ) ^ ((n : ℝ) / 3) *
            (2 / 3 : ℝ) ^ ((n : ℝ) / 2)) = ((9 / 8 : ℝ) ^ ((n : ℝ) / 3)) ^ 2 *
            (2 / 3 : ℝ) ^ ((n : ℝ) / 2) by ring]
        rw [mul_pow, ← pow_mul, rp3 (by norm_num) n 4 (2 * 6) (by norm_num),
          rp2 (by norm_num) n 3 6 (by norm_num), mul_comm n 4, mul_comm n 3, pow_mul, pow_mul,
          ← mul_pow]
      rw [e6]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have : (9 / 8 : ℝ) ^ ((n : ℝ) / 3) * T ≤ 1 := by
      by_contra hc; push Not at hc
      have := one_lt_pow₀ hc (by norm_num : (6 : ℕ) ≠ 0); linarith
    nlinarith
  have hY2 : S * (n : ℝ) ^ 2 * Q ≤ 1 / 100 := by
    have e : S * (n : ℝ) ^ 2 * Q = (n : ℝ) ^ 2 * T / 80 := by
      simp only [hSdef, Sn, hQ, hT]
      have : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      field_simp
    rw [e, div_le_iff₀ (by norm_num)]
    have h6 : ((n : ℝ) ^ 2 * T) ^ 6 ≤ (4 / 5) ^ 6 := by
      have e6 : ((n : ℝ) ^ 2 * T) ^ 6 = (n : ℝ) ^ 12 * (3 / 8 : ℝ) ^ n := by
        simp only [hT]
        rw [mul_pow, mul_pow, rp3 (by norm_num) n 2 6 (by norm_num),
          rp2 (by norm_num) n 3 6 (by norm_num)]
        have : (9 / 8 : ℝ) ^ (n * 2) * (2 / 3 : ℝ) ^ (n * 3) = (3 / 8) ^ n := by
          rw [pow_mul', pow_mul', ← mul_pow]; norm_num
        rw [this]; ring
      rw [e6]
      exact (n_pow_decay n hn).trans (by norm_num)
    have : (n : ℝ) ^ 2 * T ≤ 4 / 5 :=
      (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (6 : ℕ) ≠ 0)).1 h6
    linarith
  have hB : ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) * (9 * Q) < 1 / 2 := by
    calc ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) * (9 * Q)
        ≤ 3 * S * (S + (n : ℝ) ^ 2) * (9 * Q) := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = 27 * (S ^ 2 * Q + S * (n : ℝ) ^ 2 * Q) := by ring
      _ ≤ 27 * (1 / 6400 + 1 / 100) := by gcongr
      _ < 1 / 2 := by norm_num
  have e9 : 9 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2) = 9 * Q := by
    simp only [hQ]; ring
  rw [e9]; linarith

theorem n_pow_decay' (q : ℝ) (hq : 0 ≤ q) (hq1 : (145 / 144 : ℝ) ^ 12 * q ≤ 1) (n : ℕ)
    (hn : 144 ≤ n) : (n : ℝ) ^ 12 * q ^ n ≤ (144 : ℝ) ^ 12 * q ^ 144 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    refine le_trans ?_ ih
    have hnR : (144 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) / n ≤ 145 / 144 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : (((n : ℝ) + 1) / n) ^ 12 ≤ (145 / 144 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by positivity) h1 12
    have h3 : ((n : ℝ) + 1) ^ 12 = (n : ℝ) ^ 12 * (((n : ℝ) + 1) / n) ^ 12 := by
      rw [div_pow]; field_simp
    push_cast
    rw [h3, pow_succ]
    have h5 : 0 ≤ (n : ℝ) ^ 12 * q ^ n := by positivity
    calc (n : ℝ) ^ 12 * (((n : ℝ) + 1) / n) ^ 12 * (q ^ n * q)
        = ((n : ℝ) ^ 12 * q ^ n) * ((((n : ℝ) + 1) / n) ^ 12 * q) := by ring
      _ ≤ ((n : ℝ) ^ 12 * q ^ n) * 1 := by
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h2 hq).trans hq1) h5
      _ = (n : ℝ) ^ 12 * q ^ n := mul_one _

/-- The final inequality of the proof of `cor:partial`: if `n ≥ 144`, `0 < δ ≤ 1`, `δ S(n) > 1` and
`s < δ S(n)`, then `(3s+1) εA + ((2s+1)(s+|E|+1)+1) εB < δ`. -/
theorem partial_num (n : ℕ) (hn : 144 ≤ n) (s : ℕ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hδS : 1 < δ * Sn n) (hs : (s : ℝ) < δ * Sn n) :
    (3 * s + 1 : ℝ) * (10 * (n : ℝ) ^ ((1 : ℝ) / 4) * (8 / 9 : ℝ) ^ ((n : ℝ) / 3)) +
      ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) *
        (9 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2)) < δ := by
  have h1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  set S := Sn n with hSdef
  rw [eps_A_eq h1]
  have hS0 : 0 < S := by
    unfold Sn at hSdef; rw [hSdef]; positivity
  have hδ0 : 0 < δ := by
    by_contra h; push Not at h; nlinarith
  have hS1 : 1 < S := by nlinarith
  have hsS : (s : ℝ) < S := by nlinarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hA : (3 * s + 1 : ℝ) * (1 / (8 * S)) < δ / 2 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
  set Q := (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2) with hQ
  have hQ0 : 0 < Q := by positivity
  have hN : ((n.choose 2 : ℕ) : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_choose_two]
    have : (144 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hfac : ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) ≤ 3 * S * (S + (n : ℝ) ^ 2) := by
    have hc : (0 : ℝ) ≤ (n.choose 2 : ℕ) := Nat.cast_nonneg _
    have e1 : ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) ≤
        (2 * s + 1) * (s + (n.choose 2 : ℕ) + 2) := by nlinarith
    refine e1.trans ?_
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  set A := (9 / 8 : ℝ) ^ ((n : ℝ) / 3) with hAdef
  set B := (2 / 3 : ℝ) ^ ((n : ℝ) / 2) with hBdef
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hq0 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast h1) (by norm_num)
  have hr0 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  -- `S³ Q ≤ 1/512000`
  have hY1 : S ^ 3 * Q ≤ 1 / 512000 := by
    have e : S ^ 3 * Q = A ^ 3 * B / (512000 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) := by
      simp only [hSdef, Sn, hQ, hAdef, hBdef]
      field_simp; ring
    have h6 : (A ^ 3 * B) ^ 2 ≤ 1 := by
      have e6 : (A ^ 3 * B) ^ 2 = (27 / 32 : ℝ) ^ n := by
        rw [mul_pow, ← pow_mul, rp3 (by norm_num) n 2 (3 * 2) (by norm_num),
          rp2 (by norm_num) n 1 2 (by norm_num), mul_one, mul_comm n 2, pow_mul, ← mul_pow]
        norm_num
      rw [e6]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have : A ^ 3 * B ≤ 1 := by
      by_contra hc; push Not at hc
      have := one_lt_pow₀ hc (by norm_num : (2 : ℕ) ≠ 0); linarith
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- `S² n² Q ≤ 1/6400`
  have hY2 : S ^ 2 * (n : ℝ) ^ 2 * Q ≤ 1 / 6400 := by
    have e : S ^ 2 * (n : ℝ) ^ 2 * Q = (n : ℝ) ^ 2 * A ^ 2 * B / (6400 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
      simp only [hSdef, Sn, hQ, hAdef, hBdef]
      field_simp; ring
    have h6 : ((n : ℝ) ^ 2 * A ^ 2 * B) ^ 6 ≤ 1 := by
      have e6 : ((n : ℝ) ^ 2 * A ^ 2 * B) ^ 6 = (n : ℝ) ^ 12 * (243 / 512 : ℝ) ^ n := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, rp3 (by norm_num) n 4 (2 * 6) (by norm_num),
          rp2 (by norm_num) n 3 6 (by norm_num)]
        have : (9 / 8 : ℝ) ^ (n * 4) * (2 / 3 : ℝ) ^ (n * 3) = (243 / 512) ^ n := by
          rw [pow_mul', pow_mul', ← mul_pow]; norm_num
        rw [mul_assoc, this]
      rw [e6]
      exact (n_pow_decay' (243 / 512) (by norm_num) (by norm_num) n hn).trans (by norm_num)
    have : (n : ℝ) ^ 2 * A ^ 2 * B ≤ 1 := by
      by_contra hc; push Not at hc
      have := one_lt_pow₀ hc (by norm_num : (6 : ℕ) ≠ 0); linarith
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hB : ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) * (9 * Q) < δ / 2 := by
    have hlt : 2 * S * (27 * (S ^ 2 * Q + S * (n : ℝ) ^ 2 * Q)) < 1 := by
      have : 2 * S * (27 * (S ^ 2 * Q + S * (n : ℝ) ^ 2 * Q)) =
          54 * (S ^ 3 * Q + S ^ 2 * (n : ℝ) ^ 2 * Q) := by ring
      rw [this]
      calc 54 * (S ^ 3 * Q + S ^ 2 * (n : ℝ) ^ 2 * Q) ≤ 54 * (1 / 512000 + 1 / 6400) := by gcongr
        _ < 1 := by norm_num
    have hle : ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) * (9 * Q) ≤
        27 * (S ^ 2 * Q + S * (n : ℝ) ^ 2 * Q) := by
      calc ((2 * s + 1) * (s + (n.choose 2 : ℕ) + 1) + 1 : ℝ) * (9 * Q)
          ≤ 3 * S * (S + (n : ℝ) ^ 2) * (9 * Q) := mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = 27 * (S ^ 2 * Q + S * (n : ℝ) ^ 2 * Q) := by ring
    -- `X < 1/(2S) < δ/2`
    have h2S : 27 * (S ^ 2 * Q + S * (n : ℝ) ^ 2 * Q) < 1 / (2 * S) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have : 1 / (2 * S) < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have e9 : 9 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 / 3 : ℝ) ^ ((n : ℝ) / 2) = 9 * Q := by
    simp only [hQ]; ring
  rw [e9]; linarith

end TropicalSpanningTrees.A

#print axioms TropicalSpanningTrees.A.epsA_num
#print axioms TropicalSpanningTrees.A.epsB_num
#print axioms TropicalSpanningTrees.A.Sn_le_one
#print axioms TropicalSpanningTrees.A.main_num
#print axioms TropicalSpanningTrees.A.partial_num
