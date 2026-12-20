-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/Enumerative/BinomialAsymptotics.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
-- License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `PaperLib.`/`Papers.`/`TauCeti.` -> `CompleteInstances.Ext.<same>`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CompleteInstances.Ext.TauCeti.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Choose.Bounds -- PORT: no longer imported transitively in Mathlib v4.37

/-!
# Non-Asymptotic and Asymptotic Binomial Coefficient Estimates

This module establishes sharp non-asymptotic bounds and asymptotic regimes for binomial
coefficients $\binom{n}{k}$, including the elementary power-exponential sandwich
$(n / k)^k \le \binom{n}{k} \le (e n / k)^k$, the non-asymptotic binary-entropy sandwich
$e^{n h(k / n)} / (n + 1) \le \binom{n}{k} \le e^{n h(k / n)}$ (in both natural and base-2
logarithmic forms), the fixed-$k$, sublinear-$k$, and linear-$k$ asymptotic regimes, and a
weighted binomial tail bound covering Hamming ball volumes.

## Main declarations

- `Real.div_pow_le_choose`, `Real.choose_le_exp_mul_div_pow`: elementary non-asymptotic bounds
  $(n / k)^k \le \binom{n}{k}$ (for $1 \le k \le n$) and $\binom{n}{k} \le (e n / k)^k$ (for
  $1 \le k$).
- `Real.choose_le_exp_mul_binEntropy`, `Real.exp_mul_binEntropy_div_le_choose`,
  `Real.logb_two_choose_le_mul_binEntropy`, `Real.mul_binEntropy_sub_logb_le_logb_two_choose`:
  non-asymptotic binary-entropy sandwich for $\binom{n}{k}$ and $\log_2 \binom{n}{k}$ for
  $0 < n$ and $k \le n$.
- `Real.isBigO_choose_sub_pow_div_factorial`, `Real.tendsto_choose_div_pow_div_factorial`:
  fixed-$k$ asymptotic expansion $\binom{n}{k} = n^k / k! + O_k(n^{k - 1})$ and ratio limit
  $\binom{n}{k} / (n^k / k!) \to 1$ as $n \to \infty$.
- `Real.tendsto_logb_choose_div_mul_logb_of_tendsto_zero`: sublinear-$k$ logarithmic asymptotic
  $\log_2 \binom{n}{k_n} / (k_n \log_2 (n / k_n)) \to 1$ when $1 \le k_n$ eventually and
  $k_n / n \to 0$.
- `Real.tendsto_logb_choose_div_of_tendsto`: linear-$k$ binary-entropy limit
  $\log_2 \binom{n}{k_n} / n \to h(\rho) / \log 2$ when $k_n / n \to \rho \in (0, 1)$.
- `Real.sum_choose_mul_pow_le_exp_mul_div_pow`, `Real.sum_choose_mul_pow_le`: weighted binomial
  tail / Hamming ball volume bounds $\sum_{j=0}^{r} \binom{n}{j} c^j \le (e c n / r)^r \le
  (r + 1) (e c n / r)^r$ for $1 \le r \le n$ and $1 \le c$.
- `Real.binomialAsymptotics_witness_four_two`: concrete non-vacuity witness at $(n, k) = (4, 2)$.
-/

@[expose] public section

open Filter
open scoped Nat Topology

namespace Real

/-! ### Elementary non-asymptotic binomial inequalities -/

private lemma nat_pow_le_pow_mul_choose {n k : ℕ} (hkn : k ≤ n) :
    n ^ k ≤ k ^ k * n.choose k := by
  have hprod : n ^ k * k ! ≤ k ^ k * n.descFactorial k := by
    calc n ^ k * k !
        = (∏ _i ∈ Finset.range k, n) * (∏ i ∈ Finset.range k, (k - i)) := by
          rw [Finset.prod_const, Finset.card_range, ← Nat.descFactorial_eq_prod_range,
            Nat.descFactorial_self]
      _ = ∏ i ∈ Finset.range k, (n * (k - i)) := by rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ i ∈ Finset.range k, (k * (n - i)) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          have h1 : n * (k - i) + n * i = n * k := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hik.le]
          have h2 : k * (n - i) + k * i = k * n := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (hik.le.trans hkn)]
          have h3 : k * i ≤ n * i := Nat.mul_le_mul_right i hkn
          nlinarith
      _ = (∏ _i ∈ Finset.range k, k) * (∏ i ∈ Finset.range k, (n - i)) := by
          rw [Finset.prod_mul_distrib]
      _ = k ^ k * n.descFactorial k := by
          rw [Finset.prod_const, Finset.card_range, Nat.descFactorial_eq_prod_range]
  have hprod' : n ^ k * k ! ≤ (k ^ k * n.choose k) * k ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
    calc n ^ k * k !
        ≤ k ^ k * (k ! * n.choose k) := hprod
      _ = (k ^ k * n.choose k) * k ! := by ring
  exact Nat.le_of_mul_le_mul_right hprod' k.factorial_pos

/-- Elementary lower bound on binomial coefficients: for $1 \le k \le n$,
$(n / k)^k \le \binom{n}{k}$. -/
theorem div_pow_le_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / k) ^ k ≤ (n.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  rw [div_pow, div_le_iff₀ hk_pos]
  have hnat : (n : ℝ) ^ k ≤ (k : ℝ) ^ k * (n.choose k : ℝ) := by
    exact_mod_cast nat_pow_le_pow_mul_choose hkn
  linarith

/-- Elementary upper bound on binomial coefficients: for $1 \le k$ and any $n \in \mathbb{N}$,
$\binom{n}{k} \le (e n / k)^k$. -/
theorem choose_le_exp_mul_div_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (x := (k : ℝ)) hk_pos.le k
  have h3 : (1 : ℝ) / (k ! : ℝ) ≤ (Real.exp 1 / k) ^ k := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  calc (n.choose k : ℝ)
      ≤ (n : ℝ) ^ k / (k ! : ℝ) := h1
    _ = (n : ℝ) ^ k * (1 / (k ! : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ k * (Real.exp 1 / k) ^ k :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Real.exp 1 * n / k) ^ k := by
        rw [← mul_pow]
        congr 1
        ring

/-! ### Non-asymptotic binary-entropy sandwich -/

private lemma pow_mul_one_sub_pow_eq_exp_neg_binEntropy {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) =
      Real.exp (-(n * Real.binEntropy ((k : ℝ) / n))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp_pos : (0 : ℝ) < (k : ℝ) / n := by positivity
  have h1p_pos : (0 : ℝ) < 1 - (k : ℝ) / n := by
    rw [sub_pos, div_lt_one hn_pos]
    exact_mod_cast hkn
  have hnp : (n : ℝ) * ((k : ℝ) / n) = (k : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  have hn1p : (n : ℝ) * (1 - (k : ℝ) / n) = ((n - k : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, hnp, Nat.cast_sub hkn.le]
  have hexp :
      -(n * Real.binEntropy ((k : ℝ) / n)) =
        (k : ℝ) * Real.log ((k : ℝ) / n) +
          ((n - k : ℕ) : ℝ) * Real.log (1 - (k : ℝ) / n) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    calc -((n : ℝ) * (-((k : ℝ) / n) * Real.log ((k : ℝ) / n) +
            -(1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n)))
        = ((n : ℝ) * ((k : ℝ) / n)) * Real.log ((k : ℝ) / n) +
            ((n : ℝ) * (1 - (k : ℝ) / n)) * Real.log (1 - (k : ℝ) / n) := by ring
      _ = (k : ℝ) * Real.log ((k : ℝ) / n) +
            ((n - k : ℕ) : ℝ) * Real.log (1 - (k : ℝ) / n) := by rw [hnp, hn1p]
  rw [hexp, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hp_pos, Real.exp_log h1p_pos]

private lemma succ_mul_choose_succ_eq_sub_mul_choose {n j : ℕ} (hjn : j < n) :
    (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
  have hsub : n - j = n - (j + 1) + 1 := by omega
  have hfac : n.choose (j + 1) * (j + 1)! * (n - (j + 1))! = n ! :=
    Nat.choose_mul_factorial_mul_factorial hjn
  have hfac' : n.choose j * j ! * (n - j)! = n ! :=
    Nat.choose_mul_factorial_mul_factorial hjn.le
  have hEq : (j + 1) * n.choose (j + 1) * (j ! * (n - (j + 1))!) =
      (n - j) * n.choose j * (j ! * (n - (j + 1))!) := by
    have hs1 : (j + 1)! = (j + 1) * j ! := Nat.factorial_succ j
    have hs2 : (n - j)! = (n - j) * (n - (j + 1))! := by
      rw [hsub, Nat.factorial_succ, ← hsub]
    calc (j + 1) * n.choose (j + 1) * (j ! * (n - (j + 1))!)
        = n.choose (j + 1) * ((j + 1) * j !) * (n - (j + 1))! := by ring
      _ = n.choose (j + 1) * (j + 1)! * (n - (j + 1))! := by rw [← hs1]
      _ = n ! := hfac
      _ = n.choose j * j ! * (n - j)! := hfac'.symm
      _ = n.choose j * j ! * ((n - j) * (n - (j + 1))!) := by rw [hs2]
      _ = (n - j) * n.choose j * (j ! * (n - (j + 1))!) := by ring
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos _)) hEq

private lemma binomTerm_step_le_of_lt {n k j : ℕ} (hkn : k < n) (hjk : j < k) :
    (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) ≤
      (n.choose (j + 1) : ℝ) * ((k : ℝ) / n) ^ (j + 1) * (1 - (k : ℝ) / n) ^ (n - (j + 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp_nonneg : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  have h1p_nonneg : (0 : ℝ) ≤ 1 - (k : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hkn.le
  have hjn : j < n := hjk.trans hkn
  have hsub : n - j = n - (j + 1) + 1 := by omega
  have hchoose : ((j : ℝ) + 1) * (n.choose (j + 1) : ℝ) = ((n : ℝ) - j) * (n.choose j : ℝ) := by
    have hcast : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
        ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by
      exact_mod_cast succ_mul_choose_succ_eq_sub_mul_choose hjn
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hjn.le] at hcast
    exact hcast
  have hineq : (1 - (k : ℝ) / n) * ((j : ℝ) + 1) ≤ ((k : ℝ) / n) * ((n : ℝ) - j) := by
    rw [one_sub_div hn_pos.ne', div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hn_pos]
    have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
    nlinarith
  have hmul_le := mul_le_mul_of_nonneg_left hineq
    (by positivity : 0 ≤ (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - (j + 1)))
  have hpos_j1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [← mul_le_mul_iff_right₀ hpos_j1]
  calc ((j : ℝ) + 1) * ((n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j))
      = (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - (j + 1)) *
          ((1 - (k : ℝ) / n) * ((j : ℝ) + 1)) := by
        rw [hsub, pow_succ]
        ring
    _ ≤ (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - (j + 1)) *
          (((k : ℝ) / n) * ((n : ℝ) - j)) := hmul_le
    _ = (((n : ℝ) - j) * (n.choose j : ℝ)) * ((k : ℝ) / n) ^ (j + 1) *
          (1 - (k : ℝ) / n) ^ (n - (j + 1)) := by
        rw [pow_succ]
        ring
    _ = (((j : ℝ) + 1) * (n.choose (j + 1) : ℝ)) * ((k : ℝ) / n) ^ (j + 1) *
          (1 - (k : ℝ) / n) ^ (n - (j + 1)) := by rw [← hchoose]
    _ = ((j : ℝ) + 1) * ((n.choose (j + 1) : ℝ) * ((k : ℝ) / n) ^ (j + 1) *
          (1 - (k : ℝ) / n) ^ (n - (j + 1))) := by ring

private lemma binomTerm_step_ge_of_ge {n k j : ℕ} (hkn : k < n) (hkj : k ≤ j) (hjn : j < n) :
    (n.choose (j + 1) : ℝ) * ((k : ℝ) / n) ^ (j + 1) * (1 - (k : ℝ) / n) ^ (n - (j + 1)) ≤
      (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp_nonneg : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  have h1p_nonneg : (0 : ℝ) ≤ 1 - (k : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hkn.le
  have hsub : n - j = n - (j + 1) + 1 := by omega
  have hchoose : ((j : ℝ) + 1) * (n.choose (j + 1) : ℝ) = ((n : ℝ) - j) * (n.choose j : ℝ) := by
    have hcast : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
        ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by
      exact_mod_cast succ_mul_choose_succ_eq_sub_mul_choose hjn
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hjn.le] at hcast
    exact hcast
  have hineq : ((k : ℝ) / n) * ((n : ℝ) - j) ≤ (1 - (k : ℝ) / n) * ((j : ℝ) + 1) := by
    rw [one_sub_div hn_pos.ne', div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hn_pos]
    have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
    nlinarith
  have hmul_le := mul_le_mul_of_nonneg_left hineq
    (by positivity : 0 ≤ (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - (j + 1)))
  have hpos_j1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [← mul_le_mul_iff_right₀ hpos_j1]
  calc ((j : ℝ) + 1) * ((n.choose (j + 1) : ℝ) * ((k : ℝ) / n) ^ (j + 1) *
          (1 - (k : ℝ) / n) ^ (n - (j + 1)))
      = (((j : ℝ) + 1) * (n.choose (j + 1) : ℝ)) * ((k : ℝ) / n) ^ (j + 1) *
          (1 - (k : ℝ) / n) ^ (n - (j + 1)) := by ring
    _ = (((n : ℝ) - j) * (n.choose j : ℝ)) * ((k : ℝ) / n) ^ (j + 1) *
          (1 - (k : ℝ) / n) ^ (n - (j + 1)) := by rw [hchoose]
    _ = (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - (j + 1)) *
          (((k : ℝ) / n) * ((n : ℝ) - j)) := by
        rw [pow_succ]
        ring
    _ ≤ (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - (j + 1)) *
          ((1 - (k : ℝ) / n) * ((j : ℝ) + 1)) := hmul_le
    _ = ((j : ℝ) + 1) * ((n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j)) := by
        rw [hsub, pow_succ]
        ring

private lemma binomTerm_le_max {n k j : ℕ} (hkn : k < n) (hjn : j ≤ n) :
    (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) ≤
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  rcases le_or_gt j k with hjk | hkj
  · have haux : ∀ d j, j + d = k →
        (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) ≤
          (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
      intro d
      induction d with
      | zero =>
        intro j hEq
        have rfl_j : j = k := by omega
        subst rfl_j
        exact le_rfl
      | succ d ih =>
        intro j hEq
        have hlt : j < k := by omega
        exact (binomTerm_step_le_of_lt hkn hlt).trans (ih (j + 1) (by omega))
    exact haux (k - j) j (Nat.add_sub_of_le hjk)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj.le
    clear hkj
    induction d with
    | zero => simp
    | succ d ih =>
      have hle : k + d < n := by omega
      exact (binomTerm_step_ge_of_ge hkn (Nat.le_add_right k d) hle).trans (ih (by omega))

/-- Non-asymptotic binary-entropy upper bound for binomial coefficients: for $0 < n$ and
$k \le n$, $\binom{n}{k} \le \exp(n \cdot \mathrm{binEntropy}(k / n))$. -/
theorem choose_le_exp_mul_binEntropy {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    (n.choose k : ℝ) ≤ Real.exp (n * Real.binEntropy ((k : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp
  rcases eq_or_lt_of_le hkn with rfl | hkn_lt
  · simp [div_self hn_pos.ne']
  have h1p_nonneg : (0 : ℝ) ≤ 1 - (k : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hkn
  have hterm_le_one :
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤ 1 := by
    calc (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)
        = ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) * (n.choose k : ℝ) := by ring
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) * (n.choose j : ℝ) := by
          refine Finset.single_le_sum
            (f := fun j ↦ ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) * (n.choose j : ℝ))
            (fun j _ ↦ by positivity) ?_
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
      _ = ((k : ℝ) / n + (1 - (k : ℝ) / n)) ^ n := (add_pow ((k : ℝ) / n) (1 - (k : ℝ) / n) n).symm
      _ = 1 := by simp
  rw [mul_assoc, pow_mul_one_sub_pow_eq_exp_neg_binEntropy hk_pos hkn_lt, Real.exp_neg,
    ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hterm_le_one
  exact hterm_le_one

/-- Non-asymptotic binary-entropy lower bound for binomial coefficients: for $0 < n$ and
$k \le n$, $\exp(n \cdot \mathrm{binEntropy}(k / n)) / (n + 1) \le \binom{n}{k}$. -/
theorem exp_mul_binEntropy_div_le_choose {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    Real.exp (n * Real.binEntropy ((k : ℝ) / n)) / (n + 1 : ℝ) ≤ (n.choose k : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)]
  rcases eq_or_lt_of_le hkn with rfl | hkn_lt
  · simp [div_self hn_pos.ne', inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)]
  have hone_le :
      (1 : ℝ) ≤ (n + 1 : ℝ) *
        ((n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) := by
    calc (1 : ℝ)
        = ((k : ℝ) / n + (1 - (k : ℝ) / n)) ^ n := by simp
      _ = ∑ j ∈ Finset.range (n + 1),
            ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) * (n.choose j : ℝ) :=
          add_pow ((k : ℝ) / n) (1 - (k : ℝ) / n) n
      _ = ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _j ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact binomTerm_le_max hkn_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (n + 1 : ℝ) *
            ((n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_assoc (n.choose k : ℝ), pow_mul_one_sub_pow_eq_exp_neg_binEntropy hk_pos hkn_lt,
    Real.exp_neg] at hone_le
  rw [div_le_iff₀ hn1_pos]
  have hmul := mul_le_mul_of_nonneg_left hone_le
    (Real.exp_pos (n * Real.binEntropy ((k : ℝ) / n))).le
  have hcancel :
      Real.exp (n * Real.binEntropy ((k : ℝ) / n)) *
          ((n + 1 : ℝ) * ((n.choose k : ℝ) * (Real.exp (n * Real.binEntropy ((k : ℝ) / n)))⁻¹)) =
        (n.choose k : ℝ) * (n + 1 : ℝ) := by
    field_simp [(Real.exp_pos _).ne']
  linarith

/-- Base-2 logarithmic binary-entropy upper bound for binomial coefficients: for $0 < n$ and
$k \le n$, $\log_2 \binom{n}{k} \le n \cdot (\mathrm{binEntropy}(k / n) / \log 2)$. -/
theorem logb_two_choose_le_mul_binEntropy {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    Real.logb 2 (n.choose k : ℝ) ≤ n * (Real.binEntropy ((k : ℝ) / n) / Real.log 2) := by
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  calc Real.logb 2 (n.choose k : ℝ)
      ≤ Real.logb 2 (Real.exp (n * Real.binEntropy ((k : ℝ) / n))) :=
        Real.logb_le_logb_of_le (by norm_num) hchoose_pos (choose_le_exp_mul_binEntropy hn hkn)
    _ = Real.log (Real.exp (n * Real.binEntropy ((k : ℝ) / n))) / Real.log 2 := rfl
    _ = n * (Real.binEntropy ((k : ℝ) / n) / Real.log 2) := by
        rw [Real.log_exp, mul_div_assoc]

/-- Base-2 logarithmic binary-entropy lower bound for binomial coefficients: for $0 < n$ and
$k \le n$, $n \cdot (\mathrm{binEntropy}(k / n) / \log 2) - \log_2 (n + 1) \le
\log_2 \binom{n}{k}$. -/
theorem mul_binEntropy_sub_logb_le_logb_two_choose {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    n * (Real.binEntropy ((k : ℝ) / n) / Real.log 2) - Real.logb 2 (n + 1 : ℝ) ≤
      Real.logb 2 (n.choose k : ℝ) := by
  have hpos : (0 : ℝ) < Real.exp (n * Real.binEntropy ((k : ℝ) / n)) / (n + 1 : ℝ) := by
    positivity
  have hlog :
      Real.logb 2 (Real.exp (n * Real.binEntropy ((k : ℝ) / n)) / (n + 1 : ℝ)) =
        n * (Real.binEntropy ((k : ℝ) / n) / Real.log 2) - Real.logb 2 (n + 1 : ℝ) := by
    rw [Real.logb_div (Real.exp_pos _).ne' (by positivity)]
    congr 1
    rw [← Real.log_div_log, Real.log_exp, mul_div_assoc]
  rw [← hlog]
  exact Real.logb_le_logb_of_le (by norm_num) hpos (exp_mul_binEntropy_div_le_choose hn hkn)

/-! ### Asymptotic binomial estimates -/

/-- Fixed-$k$ asymptotic expansion of binomial coefficients:
$\binom{n}{k} - n^k / k! = O_k(n^{k - 1})$ as $n \to \infty$. -/
theorem isBigO_choose_sub_pow_div_factorial (k : ℕ) :
    (fun n : ℕ ↦ (n.choose k : ℝ) - (n : ℝ) ^ k / (k.factorial : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (k - 1)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards with n
    simp
  refine Asymptotics.IsBigO.of_bound ((k : ℝ) ^ 2 / (k ! : ℝ)) ?_
  filter_upwards [eventually_ge_atTop k] with n hkn
  have hnk_nonneg : (0 : ℝ) ≤ (n : ℝ) - k := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hupper : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := Nat.choose_le_pow_div k n
  have hlower_raw : ((n + 1 - k : ℕ) : ℝ) ^ k / (k ! : ℝ) ≤ (n.choose k : ℝ) :=
    Nat.pow_le_choose k n
  have hlower : ((n : ℝ) - k) ^ k / (k ! : ℝ) ≤ (n.choose k : ℝ) := by
    refine le_trans ?_ hlower_raw
    have hsub : (n : ℝ) - k ≤ ((n + 1 - k : ℕ) : ℝ) := by
      have h : ((n - k : ℕ) : ℝ) ≤ ((n + 1 - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ n) k
      rwa [Nat.cast_sub hkn] at h
    gcongr
  have habs :
      |(n.choose k : ℝ) - (n : ℝ) ^ k / (k ! : ℝ)| ≤
        ((n : ℝ) ^ k - ((n : ℝ) - k) ^ k) / (k ! : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub, sub_div]
    linarith
  have hpow_diff : (n : ℝ) ^ k - ((n : ℝ) - k) ^ k ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1) := by
    have hgeom := geom_sum₂_mul (n : ℝ) ((n : ℝ) - k) k
    have hsub_eq : (n : ℝ) - ((n : ℝ) - k) = (k : ℝ) := by ring
    rw [hsub_eq] at hgeom
    rw [← hgeom]
    have hterm :
        ∑ i ∈ Finset.range k, (n : ℝ) ^ i * ((n : ℝ) - k) ^ (k - 1 - i) ≤
          ∑ _i ∈ Finset.range k, (n : ℝ) ^ (k - 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      calc (n : ℝ) ^ i * ((n : ℝ) - k) ^ (k - 1 - i)
          ≤ (n : ℝ) ^ i * (n : ℝ) ^ (k - 1 - i) := by
            gcongr
            linarith
        _ = (n : ℝ) ^ (i + (k - 1 - i)) := (pow_add (n : ℝ) i (k - 1 - i)).symm
        _ = (n : ℝ) ^ (k - 1) := by rw [Nat.add_sub_cancel' hik]
    calc (∑ i ∈ Finset.range k, (n : ℝ) ^ i * ((n : ℝ) - k) ^ (k - 1 - i)) * (k : ℝ)
        ≤ (∑ _i ∈ Finset.range k, (n : ℝ) ^ (k - 1)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hterm (by positivity)
      _ = (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (k - 1))]
  calc |(n.choose k : ℝ) - (n : ℝ) ^ k / (k ! : ℝ)|
      ≤ ((n : ℝ) ^ k - ((n : ℝ) - k) ^ k) / (k ! : ℝ) := habs
    _ ≤ ((k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1)) / (k ! : ℝ) := by gcongr
    _ = (k : ℝ) ^ 2 / (k ! : ℝ) * (n : ℝ) ^ (k - 1) := by ring

/-- Fixed-$k$ binomial ratio limit: $\binom{n}{k} / (n^k / k!) \to 1$ as $n \to \infty$. -/
theorem tendsto_choose_div_pow_div_factorial (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) / ((n : ℝ) ^ k / (k.factorial : ℝ))) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    exact (div_self hn0).symm
  have hlim :=
    TauCeti.tendsto_choose_div_pow_of_tendsto_div (a := id) (b := fun n : ℕ ↦ (n : ℝ))
      h1 tendsto_inv_atTop_nhds_zero_nat k
  have hmul :
      Tendsto (fun n : ℕ ↦ ((n.choose k : ℝ) / (n : ℝ) ^ k) * (k.factorial : ℝ)) atTop
        (nhds ((1 ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ))) :=
    hlim.mul_const (k.factorial : ℝ)
  have hval : (1 ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ) = 1 := by
    have hkfac : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [one_pow, div_mul_cancel₀ _ hkfac]
  rw [hval] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]

/-- Sublinear-$k$ logarithmic binomial asymptotic: if $1 \le k_n$ eventually and
$k_n / n \to 0$, then $\log_2 \binom{n}{k_n} / (k_n \log_2 (n / k_n)) \to 1$. -/
theorem tendsto_logb_choose_div_mul_logb_of_tendsto_zero {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hkn : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto
      (fun n : ℕ ↦
        Real.logb 2 (n.choose (k n) : ℝ) / ((k n : ℝ) * Real.logb 2 ((n : ℝ) / (k n : ℝ))))
      atTop (nhds 1) := by
  have hpos_ratio : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (k n : ℝ) / (n : ℝ) := by
    filter_upwards [hk, eventually_ge_atTop 1] with n hkn1 hn1
    positivity
  have hnhdsGT : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hkn hpos_ratio
  have hinv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop atTop := by
    have h := tendsto_inv_nhdsGT_zero.comp hnhdsGT
    refine h.congr fun n ↦ ?_
    simp [Function.comp_apply, inv_div]
  have hlogb_atTop : Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) / (k n : ℝ))) atTop atTop := by
    have hlog := Real.tendsto_log_atTop.comp hinv_atTop
    have hdiv := hlog.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    exact hdiv.congr fun _ ↦ rfl
  have hupper_lim :
      Tendsto (fun n : ℕ ↦ 1 + Real.logb 2 (Real.exp 1) / Real.logb 2 ((n : ℝ) / (k n : ℝ)))
        atTop (nhds 1) := by
    have hzero :
        Tendsto (fun n : ℕ ↦ Real.logb 2 (Real.exp 1) / Real.logb 2 ((n : ℝ) / (k n : ℝ)))
          atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogb_atTop
    simpa using tendsto_const_nhds.add hzero
  have hratio_gt_one : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < (n : ℝ) / (k n : ℝ) :=
    hinv_atTop.eventually (eventually_gt_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [hk, hratio_gt_one] with n hk1 hgt1
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by positivity
    have hkn_le : k n ≤ n := by
      have : (k n : ℝ) < (n : ℝ) := (one_lt_div hk_pos).mp hgt1
      exact_mod_cast this.le
    have hlogb_pos : 0 < Real.logb 2 ((n : ℝ) / (k n : ℝ)) := Real.logb_pos (by norm_num) hgt1
    have hdenom_pos : 0 < (k n : ℝ) * Real.logb 2 ((n : ℝ) / (k n : ℝ)) :=
      mul_pos hk_pos hlogb_pos
    rw [le_div_iff₀ hdenom_pos, one_mul, ← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (div_pow_le_choose hk1 hkn_le)
  · filter_upwards [hk, hratio_gt_one] with n hk1 hgt1
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by positivity
    have hkn_le : k n ≤ n := by
      have : (k n : ℝ) < (n : ℝ) := (one_lt_div hk_pos).mp hgt1
      exact_mod_cast this.le
    have hchoose_pos : (0 : ℝ) < (n.choose (k n) : ℝ) := by
      exact_mod_cast Nat.choose_pos hkn_le
    have hlogb_pos : 0 < Real.logb 2 ((n : ℝ) / (k n : ℝ)) := Real.logb_pos (by norm_num) hgt1
    have hdenom_pos : 0 < (k n : ℝ) * Real.logb 2 ((n : ℝ) / (k n : ℝ)) :=
      mul_pos hk_pos hlogb_pos
    have hlog_le :
        Real.logb 2 (n.choose (k n) : ℝ) ≤
          (k n : ℝ) * (Real.logb 2 (Real.exp 1) + Real.logb 2 ((n : ℝ) / (k n : ℝ))) := by
      calc Real.logb 2 (n.choose (k n) : ℝ)
          ≤ Real.logb 2 ((Real.exp 1 * n / (k n : ℝ)) ^ k n) :=
            Real.logb_le_logb_of_le (by norm_num) hchoose_pos (choose_le_exp_mul_div_pow n hk1)
        _ = (k n : ℝ) * Real.logb 2 (Real.exp 1 * ((n : ℝ) / (k n : ℝ))) := by
            rw [Real.logb_pow, mul_div_assoc]
        _ = (k n : ℝ) * (Real.logb 2 (Real.exp 1) + Real.logb 2 ((n : ℝ) / (k n : ℝ))) := by
            rw [Real.logb_mul (Real.exp_pos 1).ne' (by positivity)]
    rw [div_le_iff₀ hdenom_pos]
    calc Real.logb 2 (n.choose (k n) : ℝ)
        ≤ (k n : ℝ) * (Real.logb 2 (Real.exp 1) + Real.logb 2 ((n : ℝ) / (k n : ℝ))) := hlog_le
      _ = (1 + Real.logb 2 (Real.exp 1) / Real.logb 2 ((n : ℝ) / (k n : ℝ))) *
            ((k n : ℝ) * Real.logb 2 ((n : ℝ) / (k n : ℝ))) := by
          field_simp [hlogb_pos.ne']
          ring

/-- Linear-$k$ binary-entropy limit for binomial coefficients: if $k_n / n \to \rho \in (0, 1)$,
then $\log_2 \binom{n}{k_n} / n \to \mathrm{binEntropy}(\rho) / \log 2$. -/
theorem tendsto_logb_choose_div_of_tendsto {k : ℕ → ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds ρ)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n.choose (k n) : ℝ) / (n : ℝ)) atTop
      (nhds (Real.binEntropy ρ / Real.log 2)) := by
  have hupper_lim :
      Tendsto (fun n : ℕ ↦ Real.binEntropy ((k n : ℝ) / (n : ℝ)) / Real.log 2) atTop
        (nhds (Real.binEntropy ρ / Real.log 2)) :=
    ((Real.binEntropy_continuous.tendsto ρ).comp hk).div_const (Real.log 2)
  have hlog_div_zero : Tendsto (fun n : ℕ ↦ Real.logb 2 (n + 1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hlog_rpow : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (nhds 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero |>.congr fun x ↦ by
        simp [Real.rpow_one]
    have hnat_succ : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (nhds 0) := by
      refine (hlog_rpow.comp hnat_succ).congr fun n ↦ ?_
      simp [Function.comp_apply, Real.rpow_one]
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    have h3 :
        Tendsto (fun n : ℕ ↦
          Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) * (((n : ℝ) + 1) / (n : ℝ)) / Real.log 2)
          atTop (nhds (0 * 1 / Real.log 2)) :=
      (h1.mul h2).div_const (Real.log 2)
    rw [zero_mul, zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← Real.log_div_log]
    field_simp [hn1]
  have hlower_lim :
      Tendsto
        (fun n : ℕ ↦
          Real.binEntropy ((k n : ℝ) / (n : ℝ)) / Real.log 2 -
            Real.logb 2 (n + 1 : ℝ) / (n : ℝ))
        atTop (nhds (Real.binEntropy ρ / Real.log 2)) := by
    simpa using hupper_lim.sub hlog_div_zero
  have hev_ioo : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    hk.eventually (isOpen_Ioo.mem_nhds hρ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev_ioo] with n hn1 hmem
    have hn_pos : (0 : ℝ) < n := by positivity
    have hkn : k n ≤ n := by
      have : (k n : ℝ) < n := (div_lt_one hn_pos).mp hmem.2
      exact_mod_cast this.le
    have hlb := mul_binEntropy_sub_logb_le_logb_two_choose hn1 hkn
    have hdiv := div_le_div_of_nonneg_right hlb hn_pos.le
    rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
    exact hdiv
  · filter_upwards [eventually_ge_atTop 1, hev_ioo] with n hn1 hmem
    have hn_pos : (0 : ℝ) < n := by positivity
    have hkn : k n ≤ n := by
      have : (k n : ℝ) < n := (div_lt_one hn_pos).mp hmem.2
      exact_mod_cast this.le
    have hub := logb_two_choose_le_mul_binEntropy hn1 hkn
    have hdiv := div_le_div_of_nonneg_right hub hn_pos.le
    rw [mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
    exact hdiv

/-! ### Weighted binomial tail / Hamming ball volume bounds -/

/-- Sharp weighted binomial tail bound: for $1 \le r \le n$ and $1 \le c$,
$\sum_{j=0}^{r} \binom{n}{j} c^j \le (e c n / r)^r$. -/
theorem sum_choose_mul_pow_le_exp_mul_div_pow {n r : ℕ} {c : ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hc : 1 ≤ c) :
    ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j ≤ (Real.exp 1 * c * n / r) ^ r := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := hr.trans hrn
    positivity
  have hc_pos : (0 : ℝ) < c := by linarith
  have hp_nonneg : (0 : ℝ) ≤ (r : ℝ) / n := by positivity
  have hp_le_one : (r : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hrn)
  have hweighted :
      ((r : ℝ) / (c * n)) ^ r * ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j ≤
        Real.exp r := by
    calc ((r : ℝ) / (c * n)) ^ r * ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j
        = ∑ j ∈ Finset.range (r + 1),
            (n.choose j : ℝ) * (((r : ℝ) / (c * n)) ^ r * c ^ j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.range (r + 1),
            (n.choose j : ℝ) * (((r : ℝ) / n) ^ j * 1 ^ (n - j)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [one_pow, mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcj : c ^ j ≤ c ^ r := pow_le_pow_right₀ hc hjr
          have hpj : ((r : ℝ) / n) ^ r ≤ ((r : ℝ) / n) ^ j :=
            pow_le_pow_of_le_one hp_nonneg hp_le_one hjr
          calc ((r : ℝ) / (c * n)) ^ r * c ^ j
              ≤ ((r : ℝ) / (c * n)) ^ r * c ^ r :=
                mul_le_mul_of_nonneg_left hcj (by positivity)
            _ = ((r : ℝ) / n) ^ r := by
                rw [← mul_pow]
                congr 1
                field_simp [hc_pos.ne', hn_pos.ne']
            _ ≤ ((r : ℝ) / n) ^ j := hpj
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * (((r : ℝ) / n) ^ j * 1 ^ (n - j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right hrn 1)) (fun _ _ _ ↦ by positivity)
      _ = ∑ j ∈ Finset.range (n + 1),
            ((r : ℝ) / n) ^ j * 1 ^ (n - j) * (n.choose j : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ((r : ℝ) / n + 1) ^ n := (add_pow ((r : ℝ) / n) 1 n).symm
      _ ≤ (Real.exp ((r : ℝ) / n)) ^ n :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
      _ = Real.exp r := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne']
  have hmul := mul_le_mul_of_nonneg_right hweighted (by positivity : 0 ≤ (c * n / r) ^ r)
  have hcancel : ((r : ℝ) / (c * n)) ^ r * (c * n / r) ^ r = 1 := by
    rw [← mul_pow]
    have h1 : (r : ℝ) / (c * n) * (c * n / r) = 1 := by
      field_simp [hr_pos.ne', hc_pos.ne', hn_pos.ne']
    rw [h1, one_pow]
  calc ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j
      = ((r : ℝ) / (c * n)) ^ r *
          (∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j) * (c * n / r) ^ r := by
        calc ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j
            = 1 * ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j := (one_mul _).symm
          _ = (((r : ℝ) / (c * n)) ^ r * (c * n / r) ^ r) *
                ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j := by rw [hcancel]
          _ = _ := by ring
    _ ≤ Real.exp r * (c * n / r) ^ r := hmul
    _ = (Real.exp 1 * c * n / r) ^ r := by
        rw [show (r : ℝ) = (r : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul, ← mul_pow]
        congr 1
        ring

/-- Weighted binomial tail / Hamming ball volume estimate: for $1 \le r \le n$ and $1 \le c$,
$\sum_{j=0}^{r} \binom{n}{j} c^j \le (r + 1) (e c n / r)^r$. -/
theorem sum_choose_mul_pow_le {n r : ℕ} {c : ℝ} (hr : 1 ≤ r) (hrn : r ≤ n) (hc : 1 ≤ c) :
    ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j ≤
      (r + 1 : ℝ) * (Real.exp 1 * c * n / r) ^ r := by
  have h1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ r by positivity]
  have hbase : (0 : ℝ) ≤ (Real.exp 1 * c * n / r) ^ r := by
    have : (0 : ℝ) ≤ c := by linarith
    positivity
  calc ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * c ^ j
      ≤ (Real.exp 1 * c * n / r) ^ r := sum_choose_mul_pow_le_exp_mul_div_pow hr hrn hc
    _ = 1 * (Real.exp 1 * c * n / r) ^ r := (one_mul _).symm
    _ ≤ (r + 1 : ℝ) * (Real.exp 1 * c * n / r) ^ r :=
        mul_le_mul_of_nonneg_right h1 hbase

/-! ### Concrete non-vacuity witnesses -/

/-- Concrete witness at $(n, k) = (4, 2)$ verifying the elementary binomial bounds, the
non-asymptotic binary-entropy sandwich, and the weighted binomial tail bound. -/
theorem binomialAsymptotics_witness_four_two :
    ((4 : ℝ) / 2) ^ 2 ≤ ((4 : ℕ).choose 2 : ℝ) ∧
    ((4 : ℕ).choose 2 : ℝ) ≤ (Real.exp 1 * 4 / 2) ^ 2 ∧
    Real.exp (4 * Real.binEntropy ((2 : ℝ) / 4)) / (4 + 1 : ℝ) ≤ ((4 : ℕ).choose 2 : ℝ) ∧
    ((4 : ℕ).choose 2 : ℝ) ≤ Real.exp (4 * Real.binEntropy ((2 : ℝ) / 4)) ∧
    ∑ j ∈ Finset.range (2 + 1), ((4 : ℕ).choose j : ℝ) * (1 : ℝ) ^ j ≤
      (2 + 1 : ℝ) * (Real.exp 1 * 1 * 4 / 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using div_pow_le_choose (n := 4) (k := 2) (by omega) (by omega)
  · simpa using choose_le_exp_mul_div_pow 4 (k := 2) (by omega)
  · simpa using exp_mul_binEntropy_div_le_choose (n := 4) (k := 2) (by omega) (by omega)
  · simpa using choose_le_exp_mul_binEntropy (n := 4) (k := 2) (by omega) (by omega)
  · simpa using sum_choose_mul_pow_le (n := 4) (r := 2) (c := 1) (by omega) (by omega) le_rfl

end Real
