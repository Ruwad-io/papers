-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/Additive/SliceRank.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`
-- (11 Dec 2026). License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt).
-- Modifications for Lean 4.37.0 / Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`;
-- any other change is marked `-- PORT:` on the line. Original declarations (namespace `PaperLib`) unchanged.
module

public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Slice Rank of Three-Tensors, Cap-Set Exponents, and Tricolored Sum-Free Upper Bounds

This module develops the prime cap-set moment-generating exponents, the semi-diagonal three-tensor
slice-rank method over arbitrary fields, and the Kleinberg–Sawin–Speyer tricolored sum-free upper
bound over $\mathbb{F}_p^n$:

1. **Prime cap-set exponent and low-degree monomial count**:
   `ZMod.alphaCapSet p` is the moment-generating infimum
   $\alpha_p = \inf_{0 < x < 1} x^{-(p - 1)/3} \sum_{j = 0}^{p - 1} x^j$, `ZMod.capSetExponent p` is
   $c_p = 1 - \log \alpha_p / \log p$, `ZMod.arithmeticRemovalExponent p` is $C_p = 1 + 1 / c_p$,
   and `ZMod.lowDegMonomialCount p d` counts multi-indices $\alpha \in \{0, \dots, p - 1\}^d$
   satisfying $3 \sum_i \alpha_i \le (p - 1) d$. For every $p \ge 2$, we prove $1 < \alpha_p < p$,
   $0 < c_p < 1$, $2 < C_p$, $p^{1 - c_p} = \alpha_p$, and the Chernoff bound
   $M_p(d) \le \alpha_p^d = p^{(1 - c_p) d}$.
2. **Three-tensor slice rank and semi-diagonal slice-rank bound**:
   `Matrix3.SliceRankLe K T r` asserts that a three-tensor $T : \alpha \to \beta \to \gamma \to K$
   decomposes into at most $r$ rank-one slices across the three coordinate splits (bridged to
   `HasSliceRankLe T r` when $\alpha = \beta = \gamma = I$ via
   `Matrix3.sliceRankLe_iff_hasSliceRankLe`), and `Matrix3.sliceRank K T` is the minimum such $r$.
   Over any field $K$ and linearly ordered finite index type $I$,
   `Matrix3.SliceRankLe.card_le_of_semiDiag` proves that if $T(k, k, k) \neq 0$,
   $T(i, j, k) \neq 0 \implies k \le j$, and $T(i, k, k) \neq 0 \implies i = k$, then $|I| \le r$
   (and `Matrix3.sliceRank K T = Fintype.card I`).
3. **Polynomial indicator slice rank and tricolored sum-free upper bound in $\mathbb{F}_p^n$**:
   Expanding $\prod_{r = 1}^n \bigl(1 - (x_{i, r} + y_{j, r} + z_{k, r})^{p - 1}\bigr)$ into a sum
   of monomials bounds the slice rank of the zero-sum indicator tensor by $3 M_p(n)$, yielding
   $m \le 3 M_p(n) \le 3 p^{(1 - c_p) n}$ for any semi-diagonal family of triples in
   $\mathbb{F}_p^n$. Applying the $N$-fold tensor-power amplification in $\mathbb{F}_p^{N n}$ and
   letting $N \to \infty$ removes the factor $3$, yielding $m \le p^{(1 - c_p) n}$
   (`ZMod.card_semiDiag_triples_le_rpow`, `ZMod.card_tricolored_sumFree_le`).

## Main declarations

* `ZMod.alphaCapSet`, `ZMod.capSetExponent`, `ZMod.arithmeticRemovalExponent`,
  `ZMod.lowDegMonomialCount`: prime cap-set infimum $\alpha_p$, cap-set saving exponent $c_p$,
  Fox–Lovász removal exponent $C_p$, and low-degree monomial count $M_p(d)$.
* `ZMod.one_lt_alphaCapSet`, `ZMod.alphaCapSet_lt_self`, `ZMod.capSetExponent_pos`,
  `ZMod.capSetExponent_lt_one`, `ZMod.two_lt_arithmeticRemovalExponent`,
  `ZMod.rpow_one_sub_capSetExponent`, `ZMod.lowDegMonomialCount_le_alphaCapSet_pow`,
  `ZMod.lowDegMonomialCount_le_rpow`: strict bounds on $\alpha_p, c_p, C_p$ and exponential
  monomial count estimates.
* `Matrix3.SliceRankLe`, `Matrix3.sliceRankLe_iff_hasSliceRankLe`, `Matrix3.sliceRank`,
  `Matrix3.SliceRankLe.mono`, `Matrix3.SliceRankLe.card_le_of_semiDiag`,
  `Matrix3.SliceRankLe.fin_card_le_of_semiDiag`, `Matrix3.sliceRank_eq_of_semiDiag`:
  three-tensor slice rank, equivalence with `HasSliceRankLe`, and the semi-diagonal slice-rank
  lemma over an arbitrary field.
* `ZMod.zeroSumIndicator_sliceRankLe`, `ZMod.card_semiDiag_triples_le_three_mul`,
  `ZMod.card_semiDiag_triples_le_rpow`, `ZMod.card_tricolored_sumFree_le`: slice rank of the
  zero-sum indicator in `Fin n → ZMod p`, semi-diagonal bound, and the Kleinberg–Sawin–Speyer
  tricolored sum-free upper bound.
* `ZMod.lowDegMonomialCount_zero`, `Matrix3.sliceRank_lowerTri_fin`,
  `ZMod.tricolored_sumFree_singleton_zero`, `ZMod.not_exists_tricolored_sumFree_ge_rpow_add`:
  base-case, non-diagonal triangular slice-rank, and exponent-sharpness witnesses.
-/

@[expose] public section

open scoped BigOperators

/-! ### 1. Prime Cap-Set Exponents and Low-Degree Monomial Counts -/

namespace ZMod

section CapSetExponents

private noncomputable def capSetObj (p : ℕ) (x : ℝ) : ℝ :=
  x ^ (-((p : ℝ) - 1) / 3) * ∑ j ∈ Finset.range p, x ^ j

private lemma capSetObj_nonneg (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ capSetObj p x :=
  mul_nonneg (Real.rpow_nonneg hx _) (Finset.sum_nonneg fun j _ ↦ pow_nonneg hx j)

private lemma capSetObj_ge_min_two {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    min ((2 : ℝ) ^ ((1 : ℝ) / 3)) (3 / 2 : ℝ) ≤ capSetObj p x := by
  rcases hx with ⟨hx0, hx1⟩
  unfold capSetObj
  have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  by_cases hhalf : x ≤ 1 / 2
  · refine (min_le_left _ _).trans ?_
    have hsum_ge : (1 : ℝ) ≤ ∑ j ∈ Finset.range p, x ^ j := by
      calc (1 : ℝ) = x ^ 0 := (pow_zero x).symm
        _ ≤ ∑ j ∈ Finset.range p, x ^ j :=
          Finset.single_le_sum (fun j _ ↦ pow_nonneg hx0.le j) h0
    have hexp_le : -((p : ℝ) - 1) / 3 ≤ -(1 : ℝ) / 3 := by
      have hp' : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
      linarith
    have hrpow1 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ x ^ (-(1 : ℝ) / 3) := by
      have hinv1 : (2 : ℝ) ≤ x⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hx0]
        linarith
      have heq2 : x ^ (-(1 : ℝ) / 3) = (x⁻¹) ^ ((1 : ℝ) / 3) := by
        rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
        ring_nf
      rw [heq2]
      exact Real.rpow_le_rpow (by positivity) hinv1 (by positivity)
    have hrpow2 : x ^ (-(1 : ℝ) / 3) ≤ x ^ (-((p : ℝ) - 1) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hexp_le
    calc (2 : ℝ) ^ ((1 : ℝ) / 3)
        = (2 : ℝ) ^ ((1 : ℝ) / 3) * 1 := (mul_one _).symm
      _ ≤ x ^ (-((p : ℝ) - 1) / 3) * ∑ j ∈ Finset.range p, x ^ j :=
        mul_le_mul (hrpow1.trans hrpow2) hsum_ge zero_le_one (Real.rpow_nonneg hx0.le _)
  · push Not at hhalf
    refine (min_le_right _ _).trans ?_
    have hrpow_ge : (1 : ℝ) ≤ x ^ (-((p : ℝ) - 1) / 3) := by
      have hexp_le : -((p : ℝ) - 1) / 3 ≤ 0 := by
        have hp' : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hexp_le
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range p := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsum_ge : (3 / 2 : ℝ) ≤ ∑ j ∈ Finset.range p, x ^ j := by
      have hpair : ∑ j ∈ ({0, 1} : Finset ℕ), x ^ j = 1 + x := by simp
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ pow_nonneg hx0.le j
      linarith
    calc (3 / 2 : ℝ) = 1 * (3 / 2 : ℝ) := (one_mul _).symm
      _ ≤ x ^ (-((p : ℝ) - 1) / 3) * ∑ j ∈ Finset.range p, x ^ j :=
        mul_le_mul hrpow_ge hsum_ge (by positivity) (Real.rpow_nonneg hx0.le _)

private lemma bddBelow_image_capSetObj (p : ℕ) :
    BddBelow ((capSetObj p) '' Set.Ioo (0 : ℝ) 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, ⟨hx0, _⟩, rfl⟩
  exact capSetObj_nonneg p hx0.le

private lemma nonempty_image_capSetObj (p : ℕ) :
    ((capSetObj p) '' Set.Ioo (0 : ℝ) 1).Nonempty :=
  ⟨capSetObj p (1 / 2), 1 / 2, by constructor <;> norm_num, rfl⟩

/-- Prime cap-set base $\alpha_p = \inf_{0 < x < 1} x^{-(p - 1) / 3} \sum_{j = 0}^{p - 1} x^j$. -/
noncomputable def alphaCapSet (p : ℕ) : ℝ :=
  sInf ((fun x : ℝ ↦ x ^ (-((p : ℝ) - 1) / 3) * ∑ j ∈ Finset.range p, x ^ j) '' Set.Ioo 0 1)

/-- Definitional unfolding of `alphaCapSet`. -/
theorem alphaCapSet_def (p : ℕ) :
    alphaCapSet p =
      sInf ((fun x : ℝ ↦ x ^ (-((p : ℝ) - 1) / 3) * ∑ j ∈ Finset.range p, x ^ j) ''
        Set.Ioo 0 1) :=
  rfl

/-- Prime cap-set saving exponent $c_p = 1 - \log \alpha_p / \log p$. -/
noncomputable def capSetExponent (p : ℕ) : ℝ :=
  1 - Real.log (alphaCapSet p) / Real.log p

/-- Definitional unfolding of `capSetExponent`. -/
theorem capSetExponent_def (p : ℕ) :
    capSetExponent p = 1 - Real.log (alphaCapSet p) / Real.log p :=
  rfl

/-- Fox–Lovász arithmetic triangle removal exponent $C_p = 1 + 1 / c_p$. -/
noncomputable def arithmeticRemovalExponent (p : ℕ) : ℝ :=
  1 + 1 / capSetExponent p

/-- Definitional unfolding of `arithmeticRemovalExponent`. -/
theorem arithmeticRemovalExponent_def (p : ℕ) :
    arithmeticRemovalExponent p = 1 + 1 / capSetExponent p :=
  rfl

/-- Number of low-degree monomials $M_p(d)$ in $\{0, \dots, p - 1\}^d$ of total degree at most
$(p - 1) d / 3$, written without division as $3 \sum_{i = 1}^d \alpha_i \le (p - 1) d$. -/
def lowDegMonomialCount (p d : ℕ) : ℕ :=
  (Finset.univ.filter fun α : Fin d → Fin p ↦
    3 * (∑ i : Fin d, (α i : ℕ)) ≤ (p - 1) * d).card

/-- Definitional unfolding of `lowDegMonomialCount`. -/
theorem lowDegMonomialCount_def (p d : ℕ) :
    lowDegMonomialCount p d =
      (Finset.univ.filter fun α : Fin d → Fin p ↦
        3 * (∑ i : Fin d, (α i : ℕ)) ≤ (p - 1) * d).card :=
  rfl

@[simp, grind =]
theorem lowDegMonomialCount_zero (p : ℕ) : lowDegMonomialCount p 0 = 1 := by
  rw [lowDegMonomialCount_def]
  have heq : (Finset.univ.filter fun α : Fin 0 → Fin p ↦
      3 * (∑ i : Fin 0, (α i : ℕ)) ≤ (p - 1) * 0) = Finset.univ := by
    ext α
    simp
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]

/-- Equivalent real-division formulation of `lowDegMonomialCount p d` when $p \ge 1$. -/
theorem lowDegMonomialCount_eq_card_div {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    lowDegMonomialCount p d =
      (Finset.univ.filter fun α : Fin d → Fin p ↦
        (∑ i : Fin d, ((α i : ℕ) : ℝ)) ≤ ((p : ℝ) - 1) * d / 3).card := by
  rw [lowDegMonomialCount_def]
  congr 1
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  constructor <;> intro h
  · have hR : (3 : ℝ) * (∑ i : Fin d, ((α i : ℕ) : ℝ)) ≤ ((p : ℝ) - 1) * d := by
      have hcast : ((3 * ∑ i : Fin d, (α i : ℕ) : ℕ) : ℝ) ≤ (((p - 1) * d : ℕ) : ℝ) :=
        Nat.cast_le.mpr h
      simpa [Nat.cast_mul, Nat.cast_sum, hp1] using hcast
    linarith
  · have hR : (3 : ℝ) * (∑ i : Fin d, ((α i : ℕ) : ℝ)) ≤ ((p : ℝ) - 1) * d := by linarith
    have hcast : ((3 * ∑ i : Fin d, (α i : ℕ) : ℕ) : ℝ) ≤ (((p - 1) * d : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_sum, hp1] using hR
    exact Nat.cast_le.mp hcast

/-- Every point $x \in (0, 1)$ gives an upper bound on `alphaCapSet p`. -/
theorem alphaCapSet_le_of_mem_Ioo {p : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    alphaCapSet p ≤ x ^ (-((p : ℝ) - 1) / 3) * ∑ j ∈ Finset.range p, x ^ j :=
  csInf_le (bddBelow_image_capSetObj p) ⟨x, hx, rfl⟩

/-- For every integer $p \ge 2$, the cap-set base satisfies $1 < \alpha_p$. -/
theorem one_lt_alphaCapSet {p : ℕ} (hp : 2 ≤ p) : 1 < alphaCapSet p := by
  have hlt_min : 1 < min ((2 : ℝ) ^ ((1 : ℝ) / 3)) (3 / 2 : ℝ) := by
    refine lt_min ?_ (by norm_num)
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  have hle : min ((2 : ℝ) ^ ((1 : ℝ) / 3)) (3 / 2 : ℝ) ≤ alphaCapSet p := by
    refine le_csInf (nonempty_image_capSetObj p) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact capSetObj_ge_min_two hp hx
  exact hlt_min.trans_le hle

private lemma sum_mul_range_eq (p : ℕ) :
    ∑ j ∈ Finset.range p, (j : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- For every integer $p \ge 2$, the cap-set base satisfies $\alpha_p < p$. -/
theorem alphaCapSet_lt_self {p : ℕ} (hp : 2 ≤ p) : alphaCapSet p < p := by
  let a : ℝ := -((p : ℝ) - 1) / 3
  have hf1 : capSetObj p 1 = (p : ℝ) := by simp [capSetObj]
  have hderiv : HasDerivAt (capSetObj p) ((p : ℝ) * ((p : ℝ) - 1) / 6) 1 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ a) (a * (1 : ℝ) ^ (a - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have h2 : HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.range p, x ^ j)
        (∑ j ∈ Finset.range p, (j : ℝ) * (1 : ℝ) ^ (j - 1)) 1 :=
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range p) ↦ hasDerivAt_pow j (1 : ℝ)
    have hmul : HasDerivAt (capSetObj p)
        (a * (1 : ℝ) ^ (a - 1) * (∑ j ∈ Finset.range p, (1 : ℝ) ^ j) +
          (1 : ℝ) ^ a * ∑ j ∈ Finset.range p, (j : ℝ) * (1 : ℝ) ^ (j - 1)) 1 :=
      h1.mul h2
    have hval : a * (1 : ℝ) ^ (a - 1) * (∑ j ∈ Finset.range p, (1 : ℝ) ^ j) +
        (1 : ℝ) ^ a * ∑ j ∈ Finset.range p, (j : ℝ) * (1 : ℝ) ^ (j - 1) =
        (p : ℝ) * ((p : ℝ) - 1) / 6 := by
      simp only [Real.one_rpow, one_pow, mul_one, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, sum_mul_range_eq, a]
      ring
    rwa [hval] at hmul
  have hpos : 0 < (p : ℝ) * ((p : ℝ) - 1) / 6 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
    nlinarith
  have htend := hderiv.tendsto_slope_zero_left
  have hev := htend.eventually (lt_mem_nhds (half_lt_self hpos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hdist : dist (-δ) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
    have hle : δ ≤ ε / 2 := min_le_right _ _
    linarith
  have hslope : (p : ℝ) * ((p : ℝ) - 1) / 6 / 2 <
      (-δ)⁻¹ • (capSetObj p (1 + -δ) - capSetObj p 1) :=
    hball hdist (by simp [hδ_pos])
  simp only [smul_eq_mul] at hslope
  have hx_mem : 1 + -δ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hle : δ ≤ 1 / 2 := min_le_left _ _
    constructor <;> linarith
  have hlt_obj : capSetObj p (1 + -δ) < (p : ℝ) := by
    have hneg : (-δ)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have hprod_pos : 0 < (-δ)⁻¹ * (capSetObj p (1 + -δ) - capSetObj p 1) :=
      (half_pos hpos).trans hslope
    have hsub_neg : capSetObj p (1 + -δ) - capSetObj p 1 < 0 := by
      by_contra hge
      push Not at hge
      have : (-δ)⁻¹ * (capSetObj p (1 + -δ) - capSetObj p 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le hge
      linarith
    linarith [hf1]
  exact (alphaCapSet_le_of_mem_Ioo hx_mem).trans_lt hlt_obj

/-- For every integer $p \ge 2$, $\alpha_p > 0$. -/
theorem alphaCapSet_pos {p : ℕ} (hp : 2 ≤ p) : 0 < alphaCapSet p :=
  zero_lt_one.trans (one_lt_alphaCapSet hp)

/-- For every integer $p \ge 2$, the cap-set exponent satisfies $0 < c_p$. -/
theorem capSetExponent_pos {p : ℕ} (hp : 2 ≤ p) : 0 < capSetExponent p := by
  rw [capSetExponent_def, sub_pos]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rw [div_lt_one hlogp]
  exact Real.log_lt_log (alphaCapSet_pos hp) (alphaCapSet_lt_self hp)

/-- For every integer $p \ge 2$, the cap-set exponent satisfies $c_p < 1$. -/
theorem capSetExponent_lt_one {p : ℕ} (hp : 2 ≤ p) : capSetExponent p < 1 := by
  rw [capSetExponent_def, sub_lt_self_iff]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  exact div_pos (Real.log_pos (one_lt_alphaCapSet hp)) (Real.log_pos hp1)

/-- For every integer $p \ge 2$, the Fox–Lovász removal exponent satisfies $2 < C_p$. -/
theorem two_lt_arithmeticRemovalExponent {p : ℕ} (hp : 2 ≤ p) :
    2 < arithmeticRemovalExponent p := by
  rw [arithmeticRemovalExponent_def]
  have hc0 : 0 < capSetExponent p := capSetExponent_pos hp
  have hc1 : capSetExponent p < 1 := capSetExponent_lt_one hp
  have hgt : 1 < 1 / capSetExponent p := (one_lt_div hc0).mpr hc1
  linarith

/-- For every integer $p \ge 2$, $p^{1 - c_p} = \alpha_p$. -/
@[simp, grind =]
theorem rpow_one_sub_capSetExponent {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) ^ (1 - capSetExponent p) = alphaCapSet p := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
  rw [capSetExponent_def, sub_sub_cancel, Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlogp,
    Real.exp_log (alphaCapSet_pos hp)]

/-- For every integer $p \ge 2$ and real $t$, $p^{(1 - c_p) t} = \alpha_p^t$. -/
theorem rpow_one_sub_capSetExponent_mul {p : ℕ} (hp : 2 ≤ p) (t : ℝ) :
    (p : ℝ) ^ ((1 - capSetExponent p) * t) = (alphaCapSet p) ^ t := by
  rw [Real.rpow_mul (by positivity), rpow_one_sub_capSetExponent hp]

/-- Chernoff bound on low-degree monomials: $M_p(d) \le \alpha_p^d$ for all $p \ge 2$ and
$d \in \mathbb{N}$. -/
theorem lowDegMonomialCount_le_alphaCapSet_pow {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    (lowDegMonomialCount p d : ℝ) ≤ (alphaCapSet p) ^ d := by
  by_cases hd : d = 0
  · subst hd
    simp
  have hpoint : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (lowDegMonomialCount p d : ℝ) ≤ (capSetObj p x) ^ d := by
    intro x ⟨hx0, hx1⟩
    let Mlow : Finset (Fin d → Fin p) :=
      Finset.univ.filter fun α : Fin d → Fin p ↦ 3 * (∑ i : Fin d, (α i : ℕ)) ≤ (p - 1) * d
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hsum_all : ∑ α : Fin d → Fin p, x ^ (∑ i : Fin d, (α i : ℕ)) =
        (∑ j ∈ Finset.range p, x ^ j) ^ d := by
      have hprod : ∀ α : Fin d → Fin p,
          x ^ (∑ i : Fin d, (α i : ℕ)) = ∏ i : Fin d, x ^ (α i : ℕ) :=
        fun α ↦ (Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (α i : ℕ)) x).symm
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun (_ : Fin d) (a : Fin p) ↦ x ^ (a : ℕ))]
      have hcoord : ∑ a : Fin p, x ^ (a : ℕ) = ∑ j ∈ Finset.range p, x ^ j :=
        Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j) p
      simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hlow_le : (lowDegMonomialCount p d : ℝ) * x ^ (((p : ℝ) - 1) * d / 3) ≤
        (∑ j ∈ Finset.range p, x ^ j) ^ d := by
      rw [← hsum_all, lowDegMonomialCount_def]
      calc (Mlow.card : ℝ) * x ^ (((p : ℝ) - 1) * d / 3)
          = ∑ _α ∈ Mlow, x ^ (((p : ℝ) - 1) * d / 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ α ∈ Mlow, x ^ (∑ i : Fin d, (α i : ℕ)) := by
            refine Finset.sum_le_sum fun α hα ↦ ?_
            have hdeg := (Finset.mem_filter.mp hα).2
            have hdegR : ((∑ i : Fin d, (α i : ℕ) : ℕ) : ℝ) ≤ ((p : ℝ) - 1) * d / 3 := by
              have h3 : (3 : ℝ) * ((∑ i : Fin d, (α i : ℕ) : ℕ) : ℝ) ≤ ((p : ℝ) - 1) * d := by
                have hc : ((3 * ∑ i : Fin d, (α i : ℕ) : ℕ) : ℝ) ≤ (((p - 1) * d : ℕ) : ℝ) :=
                  Nat.cast_le.mpr hdeg
                simpa [Nat.cast_mul, hp1] using hc
              linarith
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hdegR
        _ ≤ ∑ α : Fin d → Fin p, x ^ (∑ i : Fin d, (α i : ℕ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
              fun _ _ _ ↦ pow_nonneg hx0.le _
    have hobj_pow : (capSetObj p x) ^ d * x ^ (((p : ℝ) - 1) * d / 3) =
        (∑ j ∈ Finset.range p, x ^ j) ^ d := by
      unfold capSetObj
      rw [mul_pow, ← Real.rpow_natCast (x ^ (-((p : ℝ) - 1) / 3)) d, ← Real.rpow_mul hx0.le]
      have hexp : (-((p : ℝ) - 1) / 3) * (d : ℝ) + ((p : ℝ) - 1) * (d : ℝ) / 3 = 0 := by ring
      rw [mul_right_comm, ← Real.rpow_add hx0, hexp, Real.rpow_zero, one_mul]
    have hpos_wt : 0 < x ^ (((p : ℝ) - 1) * d / 3) := Real.rpow_pos_of_pos hx0 _
    exact le_of_mul_le_mul_right (hlow_le.trans_eq hobj_pow.symm) hpos_wt
  let r : ℝ := (lowDegMonomialCount p d : ℝ) ^ ((d : ℝ)⁻¹)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr_pow : r ^ d = (lowDegMonomialCount p d : ℝ) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hdR,
      Real.rpow_one]
  have hr_le : r ≤ alphaCapSet p := by
    refine le_csInf (nonempty_image_capSetObj p) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_of_pow_le_pow_left₀ hd (capSetObj_nonneg p hx.1.le)
      (hr_pow.trans_le (hpoint x hx))
  rw [← hr_pow]
  exact pow_le_pow_left₀ hr_nonneg hr_le d

/-- Exponential bound $M_p(d) \le p^{(1 - c_p) d}$ for all $p \ge 2$ and $d \in \mathbb{N}$. -/
theorem lowDegMonomialCount_le_rpow {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    (lowDegMonomialCount p d : ℝ) ≤ (p : ℝ) ^ ((1 - capSetExponent p) * (d : ℝ)) := by
  rw [rpow_one_sub_capSetExponent_mul hp, Real.rpow_natCast]
  exact lowDegMonomialCount_le_alphaCapSet_pow hp d

end CapSetExponents

end ZMod

/-! ### 2. Slice Rank of Three-Tensors and the Semi-Diagonal Slice-Rank Bound -/

namespace Matrix3

/-- A three-tensor `T : α → β → γ → K` over a commutative semiring `K` has *slice rank at most `r`*
if it decomposes into `r₁ + r₂ + r₃ ≤ r` rank-one slices across the three coordinate splits. -/
def SliceRankLe {α β γ : Type*} (K : Type*) [CommSemiring K]
    (T : α → β → γ → K) (r : ℕ) : Prop :=
  ∃ r₁ r₂ r₃ : ℕ, r₁ + r₂ + r₃ ≤ r ∧
    ∃ (f₁ : Fin r₁ → α → K) (g₁ : Fin r₁ → β → γ → K)
      (f₂ : Fin r₂ → β → K) (g₂ : Fin r₂ → α → γ → K)
      (f₃ : Fin r₃ → γ → K) (g₃ : Fin r₃ → α → β → K),
      ∀ i j k, T i j k =
        (∑ a : Fin r₁, f₁ a i * g₁ a j k) +
        (∑ b : Fin r₂, f₂ b j * g₂ b i k) +
        (∑ c : Fin r₃, f₃ c k * g₃ c i j)

/-- Definitional unfolding of `Matrix3.SliceRankLe`. -/
theorem sliceRankLe_def {α β γ : Type*} (K : Type*) [CommSemiring K]
    (T : α → β → γ → K) (r : ℕ) :
    SliceRankLe K T r =
      (∃ r₁ r₂ r₃ : ℕ, r₁ + r₂ + r₃ ≤ r ∧
        ∃ (f₁ : Fin r₁ → α → K) (g₁ : Fin r₁ → β → γ → K)
          (f₂ : Fin r₂ → β → K) (g₂ : Fin r₂ → α → γ → K)
          (f₃ : Fin r₃ → γ → K) (g₃ : Fin r₃ → α → β → K),
          ∀ i j k, T i j k =
            (∑ a : Fin r₁, f₁ a i * g₁ a j k) +
            (∑ b : Fin r₂, f₂ b j * g₂ b i k) +
            (∑ c : Fin r₃, f₃ c k * g₃ c i j)) :=
  rfl

@[simp, grind =]
theorem sliceRankLe_iff {α β γ : Type*} {K : Type*} [CommSemiring K]
    {T : α → β → γ → K} {r : ℕ} :
    SliceRankLe K T r ↔
      ∃ r₁ r₂ r₃ : ℕ, r₁ + r₂ + r₃ ≤ r ∧
        ∃ (f₁ : Fin r₁ → α → K) (g₁ : Fin r₁ → β → γ → K)
          (f₂ : Fin r₂ → β → K) (g₂ : Fin r₂ → α → γ → K)
          (f₃ : Fin r₃ → γ → K) (g₃ : Fin r₃ → α → β → K),
          ∀ i j k, T i j k =
            (∑ a : Fin r₁, f₁ a i * g₁ a j k) +
            (∑ b : Fin r₂, f₂ b j * g₂ b i k) +
            (∑ c : Fin r₃, f₃ c k * g₃ c i j) :=
  Iff.rfl

/-- Equivalence between `Matrix3.SliceRankLe K T r` on a diagonal-type tensor
`T : I → I → I → K` and `HasSliceRankLe T r`. -/
theorem sliceRankLe_iff_hasSliceRankLe {I K : Type*} [CommSemiring K]
    (T : I → I → I → K) (r : ℕ) :
    SliceRankLe K T r ↔ HasSliceRankLe T r :=
  Iff.rfl

/-- Slice rank bounds are monotone in `r`. -/
theorem SliceRankLe.mono {α β γ K : Type*} [CommSemiring K] {T : α → β → γ → K} {r s : ℕ}
    (h : SliceRankLe K T r) (hrs : r ≤ s) : SliceRankLe K T s := by
  rcases h with ⟨r₁, r₂, r₃, hle, rest⟩
  exact ⟨r₁, r₂, r₃, hle.trans hrs, rest⟩

/-- The zero three-tensor has slice rank at most `0`. -/
theorem sliceRankLe_zero {α β γ : Type*} (K : Type*) [CommSemiring K] :
    SliceRankLe K (0 : α → β → γ → K) 0 :=
  ⟨0, 0, 0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    fun _ _ _ ↦ by simp⟩

/-- Every three-tensor on a finite first coordinate type `α` has slice rank at most
`Fintype.card α`. -/
theorem sliceRankLe_card_left {α β γ : Type*} [Fintype α] (K : Type*) [CommSemiring K]
    (T : α → β → γ → K) :
    SliceRankLe K T (Fintype.card α) := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α, 0, 0, by omega,
    (fun a i ↦ if i = e a then 1 else 0),
    (fun a j k ↦ T (e a) j k),
    Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i j k ↦ ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp
  · intro a _ ha
    have hne : i ≠ e a := fun heq ↦ ha (by simpa using congrArg e.symm heq.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The *slice rank* of a three-tensor `T : α → β → γ → K` is the minimum `r : ℕ` for which
`Matrix3.SliceRankLe K T r` holds. When `α` is finite, `{r | SliceRankLe K T r}` is nonempty via
`Matrix3.sliceRankLe_card_left`. -/
noncomputable def sliceRank {α β γ : Type*} (K : Type*) [CommSemiring K]
    (T : α → β → γ → K) : ℕ :=
  sInf {r : ℕ | SliceRankLe K T r}

/-- Definitional unfolding of `Matrix3.sliceRank`. -/
theorem sliceRank_def {α β γ : Type*} (K : Type*) [CommSemiring K] (T : α → β → γ → K) :
    sliceRank K T = sInf {r : ℕ | SliceRankLe K T r} :=
  rfl

@[simp, grind =]
theorem sliceRank_zero {α β γ : Type*} (K : Type*) [CommSemiring K] :
    sliceRank K (0 : α → β → γ → K) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (sliceRankLe_zero K))

/-- When `α` is finite, `T` achieves its slice rank `Matrix3.sliceRank K T`. -/
theorem sliceRankLe_sliceRank {α β γ : Type*} [Finite α] (K : Type*) [CommSemiring K]
    (T : α → β → γ → K) :
    SliceRankLe K T (sliceRank K T) := by
  let _ := Fintype.ofFinite α
  have hmem : sInf {r : ℕ | SliceRankLe K T r} ∈ {r : ℕ | SliceRankLe K T r} :=
    Nat.sInf_mem ⟨Fintype.card α, sliceRankLe_card_left K T⟩
  exact hmem

@[simp, grind =]
theorem sliceRank_le_iff {α β γ : Type*} [Finite α] {K : Type*} [CommSemiring K]
    {T : α → β → γ → K} {r : ℕ} :
    sliceRank K T ≤ r ↔ SliceRankLe K T r :=
  ⟨fun h ↦ (sliceRankLe_sliceRank K T).mono h, fun h ↦ Nat.sInf_le h⟩

/-- When `α` is finite, `Matrix3.sliceRank K T ≤ Fintype.card α`. -/
theorem sliceRank_le_card_left {α β γ : Type*} [Fintype α] (K : Type*) [CommSemiring K]
    (T : α → β → γ → K) :
    sliceRank K T ≤ Fintype.card α :=
  sliceRank_le_iff.mpr (sliceRankLe_card_left K T)

private lemma matrix_rank_add_le {I K : Type*} [Field K] [Fintype I]
    (A B : Matrix I I K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add] -- PORT: `Matrix.rank` is now `cRank.toNat`
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

private lemma matrix_rank_sum_le {I K α : Type*} [Field K] [Fintype I]
    (s : Finset α) (F : α → Matrix I I K) :
    (∑ a ∈ s, F a).rank ≤ ∑ a ∈ s, (F a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le (F a) (∑ b ∈ s, F b)).trans (Nat.add_le_add_left ih _)

private lemma exists_mem_support_card_ge_finrank {I K : Type*} [Field K] [Fintype I]
    [DecidableEq K] (V : Submodule K (I → K)) :
    ∃ u ∈ V, Module.finrank K V ≤ (Finset.univ.filter fun i : I ↦ u i ≠ 0).card := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ u ∈ V, (Finset.univ.filter fun i : I ↦ u i ≠ 0).card = k
  have hP0 : P 0 := ⟨0, V.zero_mem, by simp⟩
  let k₀ : ℕ := Nat.findGreatest P (Fintype.card I)
  have hk₀ : P k₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  rcases hk₀ with ⟨u, huV, hu_card⟩
  have hu_max : ∀ u' ∈ V, (Finset.univ.filter fun i : I ↦ u' i ≠ 0).card ≤ k₀ := fun u' hu' ↦
    Nat.le_findGreatest ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) ⟨u', hu', rfl⟩
  let S : Finset I := Finset.univ.filter fun i : I ↦ u i ≠ 0
  refine ⟨u, huV, ?_⟩
  change Module.finrank K V ≤ S.card
  by_contra hlt
  push Not at hlt
  let ρ : V →ₗ[K] ({i // i ∈ S} → K) :=
    { toFun := fun v s ↦ v.1 s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker ρ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 : Module.finrank K (LinearMap.range ρ) ≤ S.card :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe S)
    omega
  have hker_ne : LinearMap.ker ρ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_zero_on_S : ∀ i ∈ S, v.1 i = 0 := fun i hi ↦ congrFun hv_ker ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, v.1 i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (Subtype.ext (funext hall))
  have hi₀_notMem : i₀ ∉ S := fun hi₀S ↦ hi₀ (hv_zero_on_S i₀ hi₀S)
  have hu_i₀ : u i₀ = 0 := by
    by_contra hne
    exact hi₀_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  let S' : Finset I := Finset.univ.filter fun i : I ↦ (u + v.1) i ≠ 0
  have hsub : S ⊂ S' := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i₀, ?_, hi₀_notMem⟩
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, hu_i₀, zero_add]
      exact hi₀
    · intro i hi
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        hv_zero_on_S i hi, add_zero]
      exact (Finset.mem_filter.mp hi).2
  have hcard_lt : S.card < S'.card := Finset.card_lt_card hsub
  have hcard_le : S'.card ≤ S.card := hu_card.symm ▸ hu_max (u + v.1) (V.add_mem huV v.2)
  omega

/-- **Semi-Diagonal Slice-Rank Bound**: over any field `K` and linearly ordered finite index type
`I`, if `T : I → I → I → K` satisfies `T k k k ≠ 0`, `T i j k ≠ 0 → k ≤ j`, and
`T i k k ≠ 0 → i = k`, then any slice-rank bound `SliceRankLe K T r` forces `Fintype.card I ≤ r`. -/
theorem SliceRankLe.card_le_of_semiDiag {I K : Type*} [Field K] [Fintype I] [LinearOrder I]
    {T : I → I → I → K} {r : ℕ}
    (hdiag : ∀ k : I, T k k k ≠ 0)
    (htri : ∀ i j k : I, T i j k ≠ 0 → k ≤ j)
    (hcol : ∀ i k : I, T i k k ≠ 0 → i = k)
    (hr : SliceRankLe K T r) :
    Fintype.card I ≤ r := by
  classical
  rcases hr with ⟨r₁, r₂, r₃, hsum, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
  let Φ : (I → K) →ₗ[K] (Fin r₁ → K) :=
    { toFun := fun u a ↦ ∑ i : I, u i * f₁ a i
      map_add' := fun u₁ u₂ ↦ by ext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by ext a; simp [mul_assoc, ← Finset.mul_sum] }
  have hrank_nullity : Fintype.card I ≤ r₁ + Module.finrank K (LinearMap.ker Φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have hdom : Module.finrank K (I → K) = Fintype.card I := Module.finrank_fintype_fun_eq_card K
    have hcod : Module.finrank K (LinearMap.range Φ) ≤ r₁ :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_fin r₁)
    omega
  obtain ⟨u, huV, hfinrank_le_S⟩ := exists_mem_support_card_ge_finrank (LinearMap.ker Φ)
  let S : Finset I := Finset.univ.filter fun i : I ↦ u i ≠ 0
  let M : Matrix I I K := Matrix.of fun j k ↦ ∑ i : I, u i * T i j k
  let MS : Matrix {i // i ∈ S} {i // i ∈ S} K := M.submatrix Subtype.val Subtype.val
  have hMS_tri : MS.IsLowerTriangular := by
    intro j k hjk
    simp only [MS, Matrix.submatrix_apply, M, Matrix.of_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hT0 : T i j.1 k.1 = 0 := by
      by_contra hne
      exact not_le_of_gt (Subtype.coe_lt_coe.mpr hjk) (htri i j.1 k.1 hne)
    rw [hT0, mul_zero]
  have hMS_diag : ∀ k : {i // i ∈ S}, MS.diag k ≠ 0 := by
    intro k
    simp only [Matrix.diag_apply, MS, Matrix.submatrix_apply, M, Matrix.of_apply]
    have hsum_single : ∑ i : I, u i * T i k.1 k.1 = u k.1 * T k.1 k.1 k.1 := by
      refine Finset.sum_eq_single k.1 (fun i _ hik ↦ ?_)
        (fun hk ↦ absurd (Finset.mem_univ k.1) hk)
      have hT0 : T i k.1 k.1 = 0 := by
        by_contra hne
        exact hik (hcol i k.1 hne)
      rw [hT0, mul_zero]
    rw [hsum_single]
    exact mul_ne_zero (Finset.mem_filter.mp k.2).2 (hdiag k.1)
  have hMS_rank : MS.rank = S.card := by
    have hmul := Matrix.rank_mul_eq_right_of_isLowerTriangular MS
      (1 : Matrix {i // i ∈ S} {i // i ∈ S} K) hMS_tri hMS_diag
    rw [Matrix.mul_one, Matrix.rank_one, Fintype.card_coe] at hmul
    exact hmul
  have hS_le_rank : S.card ≤ M.rank :=
    hMS_rank.symm.trans_le (Matrix.rank_submatrix_le M Subtype.val Subtype.val)
  have hM_decomp : M =
      (∑ b : Fin r₂, Matrix.vecMulVec (f₂ b) (fun k ↦ ∑ i : I, u i * g₂ b i k)) +
      (∑ c : Fin r₃, Matrix.vecMulVec (fun j ↦ ∑ i : I, u i * g₃ c i j) (f₃ c)) := by
    ext j k
    simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hstep : ∑ i : I, u i * T i j k =
        (∑ i : I, ∑ a : Fin r₁, u i * (f₁ a i * g₁ a j k)) +
        (∑ i : I, ∑ b : Fin r₂, u i * (f₂ b j * g₂ b i k)) +
        (∑ i : I, ∑ c : Fin r₃, u i * (f₃ c k * g₃ c i j)) := by
      simp_rw [hT, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep]
    have h1 : ∑ i : I, ∑ a : Fin r₁, u i * (f₁ a i * g₁ a j k) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hu0 : ∑ i : I, u i * f₁ a i = 0 := congrFun huV a
      calc ∑ i : I, u i * (f₁ a i * g₁ a j k)
          = (∑ i : I, u i * f₁ a i) * g₁ a j k := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hu0, zero_mul]
    have h2 : ∑ i : I, ∑ b : Fin r₂, u i * (f₂ b j * g₂ b i k) =
        ∑ b : Fin r₂, f₂ b j * ∑ i : I, u i * g₂ b i k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : ∑ i : I, ∑ c : Fin r₃, u i * (f₃ c k * g₃ c i j) =
        ∑ c : Fin r₃, (∑ i : I, u i * g₃ c i j) * f₃ c k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, zero_add, h2, h3]
  have hM_rank_le : M.rank ≤ r₂ + r₃ := by
    rw [hM_decomp]
    refine (matrix_rank_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (matrix_rank_sum_le _ _).trans <|
        (Finset.sum_le_sum fun _ _ ↦ Matrix.rank_vecMulVec_le _ _).trans_eq (by simp)
    · exact (matrix_rank_sum_le _ _).trans <|
        (Finset.sum_le_sum fun _ _ ↦ Matrix.rank_vecMulVec_le _ _).trans_eq (by simp)
  change Module.finrank K (LinearMap.ker Φ) ≤ S.card at hfinrank_le_S
  omega

/-- Specialization of `Matrix3.SliceRankLe.card_le_of_semiDiag` to `Fin m`. -/
theorem SliceRankLe.fin_card_le_of_semiDiag {K : Type*} [Field K] {m r : ℕ}
    {T : Fin m → Fin m → Fin m → K}
    (hdiag : ∀ k : Fin m, T k k k ≠ 0)
    (htri : ∀ i j k : Fin m, T i j k ≠ 0 → k ≤ j)
    (hcol : ∀ i k : Fin m, T i k k ≠ 0 → i = k)
    (hr : SliceRankLe K T r) :
    m ≤ r := by
  simpa using hr.card_le_of_semiDiag hdiag htri hcol

/-- Every semi-diagonal three-tensor over a field `K` on a linearly ordered finite index type `I`
has exact slice rank `Fintype.card I`. -/
theorem sliceRank_eq_of_semiDiag {I K : Type*} [Field K] [Fintype I] [LinearOrder I]
    {T : I → I → I → K}
    (hdiag : ∀ k : I, T k k k ≠ 0)
    (htri : ∀ i j k : I, T i j k ≠ 0 → k ≤ j)
    (hcol : ∀ i k : I, T i k k ≠ 0 → i = k) :
    sliceRank K T = Fintype.card I :=
  le_antisymm (sliceRank_le_card_left K T)
    ((sliceRankLe_sliceRank K T).card_le_of_semiDiag hdiag htri hcol)

/-- Non-diagonal intended-domain witness: the lower-triangular three-tensor
`i = k ∧ k ≤ j ↦ 1` on `Fin m` over any field `K` has exact slice rank `m`. -/
theorem sliceRank_lowerTri_fin (K : Type*) [Field K] (m : ℕ) :
    sliceRank K (fun i j k : Fin m ↦ if i = k ∧ k ≤ j then (1 : K) else 0) = m := by
  simpa using sliceRank_eq_of_semiDiag
    (T := fun i j k : Fin m ↦ if i = k ∧ k ≤ j then (1 : K) else 0)
    (fun k ↦ by simp)
    (fun i j k hne ↦ by by_contra hlt; simp [hlt] at hne)
    (fun i k hne ↦ by by_contra hne_ik; simp [hne_ik] at hne)

end Matrix3

/-! ### 3. Polynomial Indicator Slice Rank and Tricolored Sum-Free Upper Bound -/

namespace ZMod

section IndicatorSliceRank

private abbrev WordIdx (p : ℕ) := Option (Fin (p - 1) → Fin 3)

private def wordCoeff {p : ℕ} (R : Type*) [CommRing R] : WordIdx p → R
  | none => 1
  | some _ => -1

private def wordDeg {p : ℕ} (hp : 1 ≤ p) (u : Fin 3) : WordIdx p → Fin p
  | none => ⟨0, hp⟩
  | some ω =>
    ⟨(Finset.univ.filter fun t : Fin (p - 1) ↦ ω t = u).card, by
      have hle : (Finset.univ.filter fun t : Fin (p - 1) ↦ ω t = u).card ≤ p - 1 :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      omega⟩

private lemma wordDeg_sum_le {p : ℕ} (hp : 1 ≤ p) (s : WordIdx p) :
    (wordDeg hp 0 s : ℕ) + (wordDeg hp 1 s : ℕ) + (wordDeg hp 2 s : ℕ) ≤ p - 1 := by
  cases s with
  | none => simp [wordDeg]
  | some ω =>
    simp only [wordDeg]
    let F0 := Finset.univ.filter fun t : Fin (p - 1) ↦ ω t = 0
    let F1 := Finset.univ.filter fun t : Fin (p - 1) ↦ ω t = 1
    let F2 := Finset.univ.filter fun t : Fin (p - 1) ↦ ω t = 2
    have hd01 : Disjoint F0 F1 := Finset.disjoint_left.mpr fun t h0 h1 ↦ by
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; revert e1; decide
    have hd01_2 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr fun t h01 h2 ↦ by
      have e2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have e0 := (Finset.mem_filter.mp h0).2; rw [e0] at e2; revert e2; decide
      · have e1 := (Finset.mem_filter.mp h1).2; rw [e1] at e2; revert e2; decide
    calc F0.card + F1.card + F2.card
        = (F0 ∪ F1).card + F2.card := by rw [Finset.card_union_of_disjoint hd01]
      _ = (F0 ∪ F1 ∪ F2).card := (Finset.card_union_of_disjoint hd01_2).symm
      _ ≤ (Finset.univ : Finset (Fin (p - 1))).card := Finset.card_le_univ _
      _ = p - 1 := by simp

private lemma prod_word_eq_monomial {R : Type*} [CommRing R] {q : ℕ}
    (a b c : R) (ω : Fin q → Fin 3) :
    (∏ t : Fin q, ![a, b, c] (ω t)) =
      a ^ (Finset.univ.filter fun t : Fin q ↦ ω t = 0).card *
      b ^ (Finset.univ.filter fun t : Fin q ↦ ω t = 1).card *
      c ^ (Finset.univ.filter fun t : Fin q ↦ ω t = 2).card := by
  let F0 := Finset.univ.filter fun t : Fin q ↦ ω t = 0
  let F1 := Finset.univ.filter fun t : Fin q ↦ ω t = 1
  let F2 := Finset.univ.filter fun t : Fin q ↦ ω t = 2
  have hd01 : Disjoint F0 F1 := Finset.disjoint_left.mpr fun t h0 h1 ↦ by
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1; revert e1; decide
  have hd01_2 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr fun t h01 h2 ↦ by
    have e2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have e0 := (Finset.mem_filter.mp h0).2; rw [e0] at e2; revert e2; decide
    · have e1 := (Finset.mem_filter.mp h1).2; rw [e1] at e2; revert e2; decide
  have huniv : (Finset.univ : Finset (Fin q)) = (F0 ∪ F1) ∪ F2 := by
    ext t
    simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      true_iff]
    have hu : ω t = 0 ∨ ω t = 1 ∨ ω t = 2 := by
      generalize ω t = u
      fin_cases u <;> simp
    rcases hu with h | h | h <;> simp [h]
  change (∏ t ∈ Finset.univ, ![a, b, c] (ω t)) = a ^ F0.card * b ^ F1.card * c ^ F2.card
  rw [Finset.prod_congr huniv (fun _ _ ↦ rfl), Finset.prod_union hd01_2, Finset.prod_union hd01]
  have hp0 : ∏ t ∈ F0, ![a, b, c] (ω t) = a ^ F0.card := by
    calc ∏ t ∈ F0, ![a, b, c] (ω t) = ∏ _t ∈ F0, a :=
          Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]; rfl
      _ = a ^ F0.card := by rw [Finset.prod_const]
  have hp1 : ∏ t ∈ F1, ![a, b, c] (ω t) = b ^ F1.card := by
    calc ∏ t ∈ F1, ![a, b, c] (ω t) = ∏ _t ∈ F1, b :=
          Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]; rfl
      _ = b ^ F1.card := by rw [Finset.prod_const]
  have hp2 : ∏ t ∈ F2, ![a, b, c] (ω t) = c ^ F2.card := by
    calc ∏ t ∈ F2, ![a, b, c] (ω t) = ∏ _t ∈ F2, c :=
          Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]; rfl
      _ = c ^ F2.card := by rw [Finset.prod_const]
  rw [hp0, hp1, hp2]

private lemma one_sub_pow_eq_sum_wordIdx {R : Type*} [CommRing R] {p : ℕ} (hp : 1 ≤ p)
    (a b c : R) :
    1 - (a + b + c) ^ (p - 1) =
      ∑ s : WordIdx p,
        wordCoeff R s * a ^ (wordDeg hp 0 s : ℕ) * b ^ (wordDeg hp 1 s : ℕ) *
          c ^ (wordDeg hp 2 s : ℕ) := by
  rw [Fintype.sum_option]
  simp only [wordCoeff, wordDeg, pow_zero, mul_one, neg_mul, one_mul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  congr 2
  have habc : a + b + c = ∑ u : Fin 3, ![a, b, c] u := by
    simp [Fin.sum_univ_three, add_assoc]
  calc (a + b + c) ^ (p - 1)
      = ∏ _t : Fin (p - 1), (a + b + c) := by simp
    _ = ∏ _t : Fin (p - 1), ∑ u : Fin 3, ![a, b, c] u := by simp_rw [habc]
    _ = ∑ ω : Fin (p - 1) → Fin 3, ∏ t : Fin (p - 1), ![a, b, c] (ω t) := Fintype.prod_sum _
    _ = ∑ ω : Fin (p - 1) → Fin 3,
          a ^ (Finset.univ.filter fun t : Fin (p - 1) ↦ ω t = 0).card *
          b ^ (Finset.univ.filter fun t : Fin (p - 1) ↦ ω t = 1).card *
          c ^ (Finset.univ.filter fun t : Fin (p - 1) ↦ ω t = 2).card :=
        Finset.sum_congr rfl fun ω _ ↦ prod_word_eq_monomial a b c ω

/-- For any integer $p \ge 1$ and maps $x : \alpha \to \mathrm{Fin}\, n \to \mathrm{ZMod}\, p$,
$y : \beta \to \mathrm{Fin}\, n \to \mathrm{ZMod}\, p$, and
$z : \gamma \to \mathrm{Fin}\, n \to \mathrm{ZMod}\, p$, the polynomial zero-sum indicator tensor
$\prod_{r = 0}^{n - 1} \bigl(1 - (x_i(r) + y_j(r) + z_k(r))^{p - 1}\bigr)$ has slice rank at most
$3 M_p(n)$. -/
theorem zeroSumIndicator_sliceRankLe {α β γ : Type*} {p n : ℕ} (hp : 1 ≤ p)
    (x : α → Fin n → ZMod p) (y : β → Fin n → ZMod p) (z : γ → Fin n → ZMod p) :
    Matrix3.SliceRankLe (ZMod p)
      (fun i j k ↦ ∏ r : Fin n, ((1 : ZMod p) - (x i r + y j r + z k r) ^ (p - 1)))
      (3 * lowDegMonomialCount p n) := by
  classical
  let proj₁ : (Fin n → WordIdx p) → Fin n → Fin p := fun φ r ↦ wordDeg hp 0 (φ r)
  let proj₂ : (Fin n → WordIdx p) → Fin n → Fin p := fun φ r ↦ wordDeg hp 1 (φ r)
  let proj₃ : (Fin n → WordIdx p) → Fin n → Fin p := fun φ r ↦ wordDeg hp 2 (φ r)
  let degSum : (Fin n → Fin p) → ℕ := fun μ ↦ ∑ r : Fin n, (μ r : ℕ)
  let Ω : Finset (Fin n → WordIdx p) := Finset.univ
  let Ω₁ := Ω.filter fun φ ↦ 3 * degSum (proj₁ φ) ≤ (p - 1) * n
  let Ω₂ := Ω.filter fun φ ↦
    ¬ (3 * degSum (proj₁ φ) ≤ (p - 1) * n) ∧ 3 * degSum (proj₂ φ) ≤ (p - 1) * n
  let Ω₃ := Ω.filter fun φ ↦
    ¬ (3 * degSum (proj₁ φ) ≤ (p - 1) * n) ∧ ¬ (3 * degSum (proj₂ φ) ≤ (p - 1) * n)
  have hΩ₃_deg : ∀ φ ∈ Ω₃, 3 * degSum (proj₃ φ) ≤ (p - 1) * n := fun φ hφ ↦ by
    have hcond := (Finset.mem_filter.mp hφ).2
    have htot : degSum (proj₁ φ) + degSum (proj₂ φ) + degSum (proj₃ φ) ≤ (p - 1) * n := by
      calc degSum (proj₁ φ) + degSum (proj₂ φ) + degSum (proj₃ φ)
          = ∑ r : Fin n, ((wordDeg hp 0 (φ r) : ℕ) + (wordDeg hp 1 (φ r) : ℕ) +
              (wordDeg hp 2 (φ r) : ℕ)) := by
            simp only [degSum, proj₁, proj₂, proj₃, ← Finset.sum_add_distrib]
        _ ≤ ∑ _r : Fin n, (p - 1) := Finset.sum_le_sum fun r _ ↦ wordDeg_sum_le hp (φ r)
        _ = (p - 1) * n := by simp [mul_comm]
    omega
  have hΩ_union : Ω = Ω₁ ∪ (Ω₂ ∪ Ω₃) := by
    ext φ
    simp only [Ω₁, Ω₂, Ω₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : 3 * degSum (proj₁ φ) ≤ (p - 1) * n <;>
      by_cases h2 : 3 * degSum (proj₂ φ) ≤ (p - 1) * n <;> simp [h1, h2]
  have hdisj₁ : Disjoint Ω₁ (Ω₂ ∪ Ω₃) := Finset.disjoint_left.mpr fun φ h1 h23 ↦ by
    have hle := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact (Finset.mem_filter.mp h2).2.1 hle
    · exact (Finset.mem_filter.mp h3).2.1 hle
  have hdisj₂₃ : Disjoint Ω₂ Ω₃ := Finset.disjoint_left.mpr fun φ h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2.2
  let Mlow : Finset (Fin n → Fin p) := Finset.univ.filter fun μ ↦ 3 * degSum μ ≤ (p - 1) * n
  let eM : Fin (lowDegMonomialCount p n) ≃ {μ // μ ∈ Mlow} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let mon : (Fin n → Fin p) → (Fin n → ZMod p) → ZMod p :=
    fun μ v ↦ ∏ r : Fin n, (v r) ^ (μ r : ℕ)
  let cProd : (Fin n → WordIdx p) → ZMod p := fun φ ↦ ∏ r : Fin n, wordCoeff (ZMod p) (φ r)
  have hfiber : ∀ (S : Finset (Fin n → WordIdx p))
      (pr : (Fin n → WordIdx p) → Fin n → Fin p)
      (_ : ∀ φ ∈ S, pr φ ∈ Mlow) (v : Fin n → ZMod p) (rem : (Fin n → WordIdx p) → ZMod p),
      ∑ φ ∈ S, mon (pr φ) v * rem φ =
        ∑ a : Fin (lowDegMonomialCount p n),
          mon (eM a).1 v * ∑ φ ∈ S.filter (fun φ ↦ pr φ = (eM a).1), rem φ := by
    intro S pr hpr v rem
    rw [← Finset.sum_fiberwise_of_maps_to hpr, ← Finset.sum_coe_sort Mlow, ← Equiv.sum_comp eM]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
  refine ⟨lowDegMonomialCount p n, lowDegMonomialCount p n, lowDegMonomialCount p n, by omega,
    (fun a i ↦ mon (eM a).1 (x i)),
    (fun a j k ↦ ∑ φ ∈ Ω₁.filter (fun φ ↦ proj₁ φ = (eM a).1),
      cProd φ * mon (proj₂ φ) (y j) * mon (proj₃ φ) (z k)),
    (fun b j ↦ mon (eM b).1 (y j)),
    (fun b i k ↦ ∑ φ ∈ Ω₂.filter (fun φ ↦ proj₂ φ = (eM b).1),
      cProd φ * mon (proj₁ φ) (x i) * mon (proj₃ φ) (z k)),
    (fun c k ↦ mon (eM c).1 (z k)),
    (fun c i j ↦ ∑ φ ∈ Ω₃.filter (fun φ ↦ proj₃ φ = (eM c).1),
      cProd φ * mon (proj₁ φ) (x i) * mon (proj₂ φ) (y j)), ?_⟩
  intro i j k
  dsimp only
  have hT_expand : (∏ r : Fin n, ((1 : ZMod p) - (x i r + y j r + z k r) ^ (p - 1))) =
      ∑ φ ∈ Ω, cProd φ * mon (proj₁ φ) (x i) * mon (proj₂ φ) (y j) * mon (proj₃ φ) (z k) := by
    simp_rw [one_sub_pow_eq_sum_wordIdx hp]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    simp only [cProd, mon, proj₁, proj₂, proj₃, ← Finset.prod_mul_distrib]
  rw [hT_expand, hΩ_union, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂₃, ← add_assoc]
  congr 1
  · congr 1
    · calc ∑ φ ∈ Ω₁, cProd φ * mon (proj₁ φ) (x i) * mon (proj₂ φ) (y j) * mon (proj₃ φ) (z k)
          = ∑ φ ∈ Ω₁, mon (proj₁ φ) (x i) *
              (cProd φ * mon (proj₂ φ) (y j) * mon (proj₃ φ) (z k)) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hfiber Ω₁ proj₁
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩)
            (x i) _
    · calc ∑ φ ∈ Ω₂, cProd φ * mon (proj₁ φ) (x i) * mon (proj₂ φ) (y j) * mon (proj₃ φ) (z k)
          = ∑ φ ∈ Ω₂, mon (proj₂ φ) (y j) *
              (cProd φ * mon (proj₁ φ) (x i) * mon (proj₃ φ) (z k)) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hfiber Ω₂ proj₂
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.2⟩)
            (y j) _
  · calc ∑ φ ∈ Ω₃, cProd φ * mon (proj₁ φ) (x i) * mon (proj₂ φ) (y j) * mon (proj₃ φ) (z k)
        = ∑ φ ∈ Ω₃, mon (proj₃ φ) (z k) *
            (cProd φ * mon (proj₁ φ) (x i) * mon (proj₂ φ) (y j)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := hfiber Ω₃ proj₃
          (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ₃_deg φ hφ⟩) (z k) _

private lemma prod_one_sub_pow_eq_ite {p n : ℕ} [Fact p.Prime] (u v w : Fin n → ZMod p) :
    (∏ r : Fin n, ((1 : ZMod p) - (u r + v r + w r) ^ (p - 1))) =
      if u + v + w = 0 then 1 else 0 := by
  split_ifs with h0
  · refine Finset.prod_eq_one fun r _ ↦ ?_
    have hr0 : u r + v r + w r = 0 := by
      simpa [Pi.add_apply] using congrFun h0 r
    rw [hr0, ZMod.pow_card_sub_one]
    simp
  · have hex : ∃ r : Fin n, u r + v r + w r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h0 (funext fun r ↦ by simpa [Pi.add_apply] using hall r)
    rcases hex with ⟨r₀, hr₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rw [ZMod.pow_card_sub_one]
    simp [hr₀]

/-- Over $\mathbb{F}_p^n$ ($p$ prime), any family of triples $(x_i, y_i, z_i)_{i \in I}$ indexed by
a linearly ordered finite set $I$ satisfying $x_k + y_k + z_k = 0$,
$x_i + y_j + z_k = 0 \implies k \le j$, and $x_i + y_k + z_k = 0 \implies i = k$ has cardinality at
most $3 M_p(n)$. -/
theorem card_semiDiag_triples_le_three_mul {I : Type*} [Fintype I] [LinearOrder I]
    {p n : ℕ} (hp : p.Prime)
    {x y z : I → Fin n → ZMod p}
    (hdiag : ∀ k : I, x k + y k + z k = 0)
    (htri : ∀ i j k : I, x i + y j + z k = 0 → k ≤ j)
    (hcol : ∀ i k : I, x i + y k + z k = 0 → i = k) :
    Fintype.card I ≤ 3 * lowDegMonomialCount p n := by
  have : Fact p.Prime := ⟨hp⟩
  have hsr := zeroSumIndicator_sliceRankLe hp.one_le x y z
  refine hsr.card_le_of_semiDiag ?_ ?_ ?_
  · intro k
    rw [prod_one_sub_pow_eq_ite]
    simp [hdiag k]
  · intro i j k hne
    rw [prod_one_sub_pow_eq_ite] at hne
    by_contra hlt
    have hsum_ne : x i + y j + z k ≠ 0 := fun h0 ↦ hlt (htri i j k h0)
    simp [hsum_ne] at hne
  · intro i k hne
    rw [prod_one_sub_pow_eq_ite] at hne
    by_contra hne_ik
    have hsum_ne : x i + y k + z k ≠ 0 := fun h0 ↦ hne_ik (hcol i k h0)
    simp [hsum_ne] at hne

private def vecTensorVec {p n₁ n₂ : ℕ} (u : Fin n₁ → ZMod p) (v : Fin n₂ → ZMod p) :
    Fin (n₁ + n₂) → ZMod p :=
  Fin.addCases u v

private lemma vecTensorVec_add_add_eq_zero_iff {p n₁ n₂ : ℕ}
    {u₁ v₁ w₁ : Fin n₁ → ZMod p} {u₂ v₂ w₂ : Fin n₂ → ZMod p} :
    vecTensorVec u₁ u₂ + vecTensorVec v₁ v₂ + vecTensorVec w₁ w₂ = 0 ↔
      u₁ + v₁ + w₁ = 0 ∧ u₂ + v₂ + w₂ = 0 := by
  constructor
  · intro h
    refine ⟨funext fun r₁ ↦ ?_, funext fun r₂ ↦ ?_⟩
    · have hr := congrFun h (Fin.castAdd n₂ r₁)
      simpa [vecTensorVec, Pi.add_apply] using hr
    · have hr := congrFun h (Fin.natAdd n₁ r₂)
      simpa [vecTensorVec, Pi.add_apply] using hr
  · rintro ⟨h1, h2⟩
    ext r
    refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
    · simpa [vecTensorVec, Pi.add_apply] using congrFun h1 r₁
    · simpa [vecTensorVec, Pi.add_apply] using congrFun h2 r₂

private lemma exists_semiDiag_tensor_pow.{u} {I : Type u} [Fintype I] [LinearOrder I]
    {p n : ℕ} {x y z : I → Fin n → ZMod p}
    (hdiag : ∀ k : I, x k + y k + z k = 0)
    (htri : ∀ i j k : I, x i + y j + z k = 0 → k ≤ j)
    (hcol : ∀ i k : I, x i + y k + z k = 0 → i = k) (N : ℕ) :
    ∃ (J : Type u) (hFJ : Fintype J) (hLJ : LinearOrder J)
      (xN yN zN : J → Fin (N * n) → ZMod p),
      @Fintype.card J hFJ = (Fintype.card I) ^ N ∧
      (∀ k : J, xN k + yN k + zN k = 0) ∧
      (∀ i j k : J, xN i + yN j + zN k = 0 → @LE.le J hLJ.toLE k j) ∧
      (∀ i k : J, xN i + yN k + zN k = 0 → i = k) := by
  induction N with
  | zero =>
    refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, 0, 0, 0, by simp,
      fun _ ↦ by simp, fun _ _ _ _ ↦ le_rfl, fun i k _ ↦ Subsingleton.elim i k⟩
  | succ N ih =>
    rcases ih with ⟨J, hFJ, hLJ, xN, yN, zN, hcard, ih_diag, ih_tri, ih_col⟩
    let _ : Fintype J := hFJ
    let _ : LinearOrder J := hLJ
    let J' : Type u := I ×ₗ J
    have heq_len : (N + 1) * n = n + N * n := by ring
    let x' : J' → Fin ((N + 1) * n) → ZMod p :=
      fun q r ↦ vecTensorVec (x (ofLex q).1) (xN (ofLex q).2) (Fin.cast heq_len r)
    let y' : J' → Fin ((N + 1) * n) → ZMod p :=
      fun q r ↦ vecTensorVec (y (ofLex q).1) (yN (ofLex q).2) (Fin.cast heq_len r)
    let z' : J' → Fin ((N + 1) * n) → ZMod p :=
      fun q r ↦ vecTensorVec (z (ofLex q).1) (zN (ofLex q).2) (Fin.cast heq_len r)
    have hzero_iff : ∀ i j k : J',
        x' i + y' j + z' k = 0 ↔
          x (ofLex i).1 + y (ofLex j).1 + z (ofLex k).1 = 0 ∧
            xN (ofLex i).2 + yN (ofLex j).2 + zN (ofLex k).2 = 0 := by
      intro i j k
      rw [← vecTensorVec_add_add_eq_zero_iff]
      constructor <;> intro h <;> ext r
      · have hr := congrFun h (Fin.cast heq_len.symm r)
        simpa [x', y', z', Pi.add_apply] using hr
      · have hr := congrFun h (Fin.cast heq_len r)
        simpa [x', y', z', Pi.add_apply] using hr
    let hFJ' : Fintype J' := Fintype.ofEquiv (I × J) toLex
    refine ⟨J', hFJ', inferInstance, x', y', z', ?_, ?_, ?_, ?_⟩
    · calc @Fintype.card J' hFJ'
          = Fintype.card (I × J) := Fintype.card_congr ofLex
        _ = Fintype.card I * @Fintype.card J hFJ := Fintype.card_prod I J
        _ = (Fintype.card I) ^ (N + 1) := by rw [hcard, pow_succ']
    · intro k
      exact (hzero_iff k k k).mpr ⟨hdiag _, ih_diag _⟩
    · intro i j k hsum
      rcases (hzero_iff i j k).mp hsum with ⟨h1, h2⟩
      have hle1 : (ofLex k).1 ≤ (ofLex j).1 := htri _ _ _ h1
      have hle2 : (ofLex k).2 ≤ (ofLex j).2 := ih_tri _ _ _ h2
      exact Prod.Lex.le_iff.mpr <|
        hle1.lt_or_eq.imp id fun heq ↦ ⟨heq, hle2⟩
    · intro i k hsum
      rcases (hzero_iff i k k).mp hsum with ⟨h1, h2⟩
      exact congrArg toLex (Prod.ext (hcol _ _ h1) (ih_col _ _ h2))

/-- **Semi-Diagonal Tensor-Power Bound over $\mathbb{F}_p^n$**: for every prime $p$ and any
semi-diagonal family of triples $(x_i, y_i, z_i)_{i \in I}$ in `Fin n → ZMod p`, the $N$-fold
tensor-power amplification removes the factor $3$ and gives $|I| \le p^{(1 - c_p) n}$. -/
theorem card_semiDiag_triples_le_rpow {I : Type*} [Fintype I] [LinearOrder I]
    {p n : ℕ} (hp : p.Prime)
    {x y z : I → Fin n → ZMod p}
    (hdiag : ∀ k : I, x k + y k + z k = 0)
    (htri : ∀ i j k : I, x i + y j + z k = 0 → k ≤ j)
    (hcol : ∀ i k : I, x i + y k + z k = 0 → i = k) :
    (Fintype.card I : ℝ) ≤ (p : ℝ) ^ ((1 - capSetExponent p) * (n : ℝ)) := by
  rw [rpow_one_sub_capSetExponent_mul hp.two_le, Real.rpow_natCast]
  have hB_pos : 0 < (alphaCapSet p) ^ n := pow_pos (alphaCapSet_pos hp.two_le) n
  have hpow_le : ∀ N : ℕ, ((Fintype.card I : ℝ) / (alphaCapSet p) ^ n) ^ N ≤ 3 := by
    intro N
    obtain ⟨J, hFJ, hLJ, xN, yN, zN, hcard, hN_diag, hN_tri, hN_col⟩ :=
      exists_semiDiag_tensor_pow hdiag htri hcol N
    let _ : Fintype J := hFJ
    let _ : LinearOrder J := hLJ
    have hcard_N : (Fintype.card I) ^ N ≤ 3 * lowDegMonomialCount p (N * n) := by
      rw [← hcard]
      exact card_semiDiag_triples_le_three_mul hp hN_diag hN_tri hN_col
    have hR : ((Fintype.card I : ℝ)) ^ N ≤ 3 * ((alphaCapSet p) ^ n) ^ N := by
      calc ((Fintype.card I : ℝ)) ^ N
          = (((Fintype.card I) ^ N : ℕ) : ℝ) := (Nat.cast_pow _ _).symm
        _ ≤ 3 * (lowDegMonomialCount p (N * n) : ℝ) := by exact_mod_cast hcard_N
        _ ≤ 3 * (alphaCapSet p) ^ (N * n) := by
            gcongr
            exact lowDegMonomialCount_le_alphaCapSet_pow hp.two_le (N * n)
        _ = 3 * ((alphaCapSet p) ^ n) ^ N := by rw [mul_comm N n, pow_mul]
    rw [div_pow, div_le_iff₀ (pow_pos hB_pos N)]
    exact hR
  by_contra hgt
  push Not at hgt
  have hr_gt : 1 < (Fintype.card I : ℝ) / (alphaCapSet p) ^ n := (one_lt_div hB_pos).mpr hgt
  have htend := tendsto_pow_atTop_atTop_of_one_lt hr_gt
  rcases (Filter.tendsto_atTop_atTop.mp htend 4) with ⟨N, hN⟩
  have hle3 := hpow_le N
  have hge4 := hN N le_rfl
  linarith

/-- **Kleinberg–Sawin–Speyer Tricolored Sum-Free Upper Bound**: for every prime $p$ and any family
of triples $\{(x_i, y_i, z_i)\}_{i = 0}^{m - 1}$ in $\mathbb{F}_p^n$ satisfying
$x_i + y_j + z_k = 0 \iff i = j = k$, one has $m \le p^{(1 - c_p) n}$. -/
theorem card_tricolored_sumFree_le {p n m : ℕ} (hp : p.Prime)
    {x y z : Fin m → Fin n → ZMod p}
    (htri : ∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) :
    (m : ℝ) ≤ (p : ℝ) ^ ((1 - capSetExponent p) * (n : ℝ)) := by
  simpa using card_semiDiag_triples_le_rpow hp
    (fun k ↦ (htri k k k).mpr ⟨rfl, rfl⟩)
    (fun i j k h0 ↦ ((htri i j k).mp h0).2.symm.le)
    (fun i k h0 ↦ ((htri i k k).mp h0).1)

/-- Base-case witness ($m = 1$): the singleton triple $(0, 0, 0)$ in $\mathbb{F}_p^n$ is tricolored
sum-free for every $p$ and $n$. -/
theorem tricolored_sumFree_singleton_zero (p n : ℕ) :
    ∀ i j k : Fin 1,
      (0 : Fin 1 → Fin n → ZMod p) i + (0 : Fin 1 → Fin n → ZMod p) j +
        (0 : Fin 1 → Fin n → ZMod p) k = 0 ↔ i = j ∧ j = k := by
  intro i j k
  simp [Subsingleton.elim i j, Subsingleton.elim j k]

/-- Exponent-sharpness witness: for every prime $p$, every $\varepsilon > 0$, and every $n \ge 1$,
no tricolored sum-free family in $\mathbb{F}_p^n$ has size at least
$p^{(1 - c_p + \varepsilon) n}$. -/
theorem not_exists_tricolored_sumFree_ge_rpow_add {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ (m : ℕ) (x y z : Fin m → Fin n → ZMod p),
      (∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) ∧
        (p : ℝ) ^ ((1 - capSetExponent p + ε) * (n : ℝ)) ≤ (m : ℝ) := by
  rintro ⟨m, x, y, z, htri, hge⟩
  have hle := card_tricolored_sumFree_le hp htri
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp_lt : (1 - capSetExponent p) * (n : ℝ) < (1 - capSetExponent p + ε) * (n : ℝ) := by
    nlinarith
  have hrpow_lt := Real.rpow_lt_rpow_of_exponent_lt hp1 hexp_lt
  linarith

end IndicatorSliceRank

end ZMod
