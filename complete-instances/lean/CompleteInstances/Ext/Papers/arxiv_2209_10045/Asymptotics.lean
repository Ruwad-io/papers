-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/Asymptotics.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
-- License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `PaperLib.`/`Papers.`/`TauCeti.` -> `CompleteInstances.Ext.<same>`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Tyrrell, "New Lower Bounds for Cap
   Sets", arXiv:2209.10045, https://arxiv.org/abs/2209.10045, DOI:
   https://doi.org/10.19086/da.91076. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.ExtendedCapProduct
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import CompleteInstances.Ext.PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CompleteInstances.Ext.Papers.arxiv_2209_10045.Defs

/-!
# Asymptotic Limits, Edel's Conjecture, and Unconditional Constant-Weight Families

This module formalizes Section 4 of Fred Tyrrell, *New Lower Bounds for Cap Sets*
(`arXiv:2209.10045`), establishing the fundamental limits and conditional consequences of the
constant-weight extended product construction under standard Lean axioms:

1. **Cardinality Upper Bound (`prop:asymptotic limit`)**: Any constant-weight admissible
   extension `S(A₀, A₁, A₂)` of an extendable triple `(A₀, A₁, A₂)` with `A₁.card = A₂.card`
   satisfies `|S(A₀, A₁, A₂)| ≤ (|A₀| + |A₁|)^m` and hence root bound
   `|S(A₀, A₁, A₂)|^(1/(m*n)) ≤ (|A₀| + |A₁|)^(1/n)`.
2. **Entropy Objective and Unique Maximizer (`prop:asymptotic limit`)**: The normalized
   log-cardinality function `entropyObj a₀ a₁ x = x * log (a₁ / a₀) + binEntropy x` has
   derivative `log (a₁ / a₀) + log (1 - x) - log x`, is strictly concave on `[0, 1]`, attains its
   unique maximum on `[0, 1]` at `α = a₁ / (a₀ + a₁)`, and satisfies
   `exp (entropyObj a₀ a₁ α) * a₀ = a₀ + a₁`.
3. **Asymptotic Achievability (`prop:asymptotic limit`)**: For `w = ⌊m * |A₁| / (|A₀| + |A₁|)⌋`
   and all sufficiently large `m`, any `I(m, w)` yields a cap set in `Fin (m * n) → ZMod 3` whose
   `(m * n)`-th root cardinality exceeds `(|A₀| + |A₁|)^(1/n) - ε`.
4. **Consequences of `Additive.EdelAdmissibleSetConjecture` (Remark L431, Conjecture `conj1`)**:
   Assuming `Additive.EdelAdmissibleSetConjecture`, every extendable triple gives asymptotic cap
   sets of size `> ((|A₀| + |A₁|)^(1/n) - ε)^N`; specialized to `Fin 6 → ZMod 3` with
   `(|A₀|, |A₁|, |A₂|) = (12, 112, 112)` this yields cap sets of size `> (124^(1/6) - ε)^N` and
   `> 2.233^N`.
5. **Unconditional Constant-Weight Families (Remark L439)**: Explicit constructions of `I(m, 2)`
   and `I(m, 3)` for all `m`, together with `I(m, 0)`, `I(m, 1)`, `Ĩ(m, m - 1)` (`m ≥ 2`), and
   `I(m, m)` from `PaperLib.Combinatorics.Additive.ExtendedCapProduct`.

## Main declarations

* `Papers.arxiv_2209_10045.card_extendedCapProduct_le_add_pow`,
  `Papers.arxiv_2209_10045.root_extendedCapProduct_le`: binomial sum upper bound on
  constant-weight extended products.
* `Papers.arxiv_2209_10045.entropyObj`, `Papers.arxiv_2209_10045.hasDerivAt_entropyObj`,
  `Papers.arxiv_2209_10045.strictConcaveOn_entropyObj`,
  `Papers.arxiv_2209_10045.entropyObj_le_at_opt`,
  `Papers.arxiv_2209_10045.exp_entropyObj_opt_mul`: binary-entropy objective, strict concavity,
  unique maximizer, and optimal value.
* `Papers.arxiv_2209_10045.asymptotic_limit_optimal_weight`: `prop:asymptotic limit`.
* `Papers.arxiv_2209_10045.edelConjecture_implies_asymptotic_capSet`,
  `Papers.arxiv_2209_10045.edelConjecture_implies_root_capSet`,
  `Papers.arxiv_2209_10045.edelConjecture_implies_124_limit`,
  `Papers.arxiv_2209_10045.edelConjecture_implies_2233`: conditional consequences of
  `Additive.EdelAdmissibleSetConjecture` (Remark L431, Conjecture `conj1`).
* `Papers.arxiv_2209_10045.exists_constWeightAdmissible_two`,
  `Papers.arxiv_2209_10045.exists_constWeightAdmissible_three`,
  `Papers.arxiv_2209_10045.exists_constWeightAdmissible_known`: unconditional constant-weight
  admissible sets (`I(m, 0)`, `I(m, 1)`, `I(m, 2)`, `I(m, 3)`, `Ĩ(m, m - 1)`, `I(m, m)`).

## Source correspondence

Corresponds to `main.tex` Section 4 (`L417-441`:
`prop:asymptotic limit`, Remark L431, Conjecture `conj1` = `Additive.EdelAdmissibleSetConjecture`,
Remark L439).

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2209_10045

section UpperBound

/-- Any constant-weight admissible extension `S(A₀, A₁, A₂)` of an extendable triple
`(A₀, A₁, A₂)` with `A₁.card = A₂.card` has cardinality at most `(A₀.card + A₁.card)^m`. -/
theorem card_extendedCapProduct_le_add_pow {m n w : ℕ}
    {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)} {S : Finset (Fin m → Fin 3)}
    (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂) (hcard12 : A₁.card = A₂.card)
    (hS : Finset.IsConstWeightAdmissible m w S) :
    (Finset.extendedCapProduct A₀ A₁ A₂ S).card ≤ (A₀.card + A₁.card) ^ m := by
  rw [Finset.card_extendedCapProduct_of_isConstWeightAdmissible hA hcard12 hS]
  by_cases hwm : w ≤ m
  · have hterm :
        m.choose w * A₀.card ^ (m - w) * A₁.card ^ w ≤
          ∑ j ∈ Finset.range (m + 1), A₁.card ^ j * A₀.card ^ (m - j) * m.choose j := by
      calc m.choose w * A₀.card ^ (m - w) * A₁.card ^ w
          = A₁.card ^ w * A₀.card ^ (m - w) * m.choose w := by ring
        _ ≤ ∑ j ∈ Finset.range (m + 1), A₁.card ^ j * A₀.card ^ (m - j) * m.choose j :=
            Finset.single_le_sum (f := fun j ↦ A₁.card ^ j * A₀.card ^ (m - j) * m.choose j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hwm))
    have hbin :
        ∑ j ∈ Finset.range (m + 1), A₁.card ^ j * A₀.card ^ (m - j) * m.choose j =
          (A₀.card + A₁.card) ^ m := by
      rw [add_comm A₀.card A₁.card, add_pow A₁.card A₀.card m]
      simp
    exact hterm.trans_eq hbin
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hwm), zero_mul, zero_mul]
    exact Nat.zero_le _

/-- Root-rate upper bound for constant-weight admissible extensions (`prop:asymptotic limit`):
for `0 < m` and `0 < n`, `|S(A₀, A₁, A₂)|^(1/(m*n)) ≤ (|A₀| + |A₁|)^(1/n)`. -/
theorem root_extendedCapProduct_le {m n w : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)} {S : Finset (Fin m → Fin 3)}
    (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂) (hcard12 : A₁.card = A₂.card)
    (hS : Finset.IsConstWeightAdmissible m w S) :
    ((Finset.extendedCapProduct A₀ A₁ A₂ S).card : ℝ) ^ (1 / ((m * n : ℕ) : ℝ)) ≤
      (A₀.card + A₁.card : ℝ) ^ (1 / (n : ℝ)) := by
  have hle : ((Finset.extendedCapProduct A₀ A₁ A₂ S).card : ℝ) ≤
      (A₀.card + A₁.card : ℝ) ^ m := by
    exact_mod_cast card_extendedCapProduct_le_add_pow hA hcard12 hS
  have hbase : (0 : ℝ) ≤ (A₀.card + A₁.card : ℝ) := by positivity
  have hexp : (0 : ℝ) ≤ 1 / ((m * n : ℕ) : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hle hexp
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hsimpl : ((A₀.card + A₁.card : ℝ) ^ m) ^ (1 / ((m * n : ℕ) : ℝ)) =
      (A₀.card + A₁.card : ℝ) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (A₀.card + A₁.card : ℝ) m, ← Real.rpow_mul hbase, Nat.cast_mul]
    congr 1
    field_simp [hm_ne, hn_ne]
  exact hrpow.trans_eq hsimpl

end UpperBound

section EntropyObjective

/-- Normalized log-cardinality objective `f(x) = x * log (a₁ / a₀) + binEntropy x` arising in
the asymptotic optimization of `I(m, w)` (`prop:asymptotic limit`). -/
noncomputable def entropyObj (a₀ a₁ x : ℝ) : ℝ :=
  x * Real.log (a₁ / a₀) + Real.binEntropy x

theorem entropyObj_def (a₀ a₁ : ℝ) :
    entropyObj a₀ a₁ = fun x ↦ x * Real.log (a₁ / a₀) + Real.binEntropy x := by
  ext x
  rw [entropyObj]

@[simp]
theorem entropyObj_apply (a₀ a₁ x : ℝ) :
    entropyObj a₀ a₁ x = x * Real.log (a₁ / a₀) + Real.binEntropy x := by
  rw [entropyObj]

/-- `entropyObj a₀ a₁` is continuous on `ℝ`. -/
theorem entropyObj_continuous (a₀ a₁ : ℝ) : Continuous (entropyObj a₀ a₁) := by
  rw [entropyObj_def]
  exact (continuous_id.mul continuous_const).add Real.binEntropy_continuous

/-- Derivative of `entropyObj a₀ a₁` on `ℝ \ {0, 1}`:
`f'(x) = log (a₁ / a₀) + log (1 - x) - log x` (`prop:asymptotic limit`). -/
theorem hasDerivAt_entropyObj {a₀ a₁ x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (entropyObj a₀ a₁)
      (Real.log (a₁ / a₀) + Real.log (1 - x) - Real.log x) x := by
  rw [entropyObj_def]
  have hlin : HasDerivAt (fun y : ℝ ↦ y * Real.log (a₁ / a₀)) (1 * Real.log (a₁ / a₀)) x :=
    (hasDerivAt_id' x).mul_const (Real.log (a₁ / a₀))
  have hsum := hlin.add (Real.hasDerivAt_binEntropy hx0 hx1)
  convert hsum using 1
  ring

/-- `entropyObj a₀ a₁` is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_entropyObj (a₀ a₁ : ℝ) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (entropyObj a₀ a₁) := by
  rw [entropyObj_def]
  have hlin : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ x * Real.log (a₁ / a₀)) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  exact hlin.add_strictConcaveOn Real.strictConcave_binEntropy

/-- At `α = a₁ / (a₀ + a₁)` (`0 < a₀, a₁`), `entropyObj a₀ a₁` has derivative `0`. -/
theorem hasDerivAt_entropyObj_opt {a₀ a₁ : ℝ} (ha0 : 0 < a₀) (ha1 : 0 < a₁) :
    HasDerivAt (entropyObj a₀ a₁) 0 (a₁ / (a₀ + a₁)) := by
  have hsum_pos : 0 < a₀ + a₁ := add_pos ha0 ha1
  have hα0 : a₁ / (a₀ + a₁) ≠ 0 := by positivity
  have h1α : 1 - a₁ / (a₀ + a₁) = a₀ / (a₀ + a₁) := by
    field_simp [hsum_pos.ne']
    ring
  have hα1 : a₁ / (a₀ + a₁) ≠ 1 := by
    intro h
    have : 1 - a₁ / (a₀ + a₁) = 0 := by rw [h, sub_self]
    rw [h1α] at this
    exact (div_pos ha0 hsum_pos).ne' this
  have hd := hasDerivAt_entropyObj (a₀ := a₀) (a₁ := a₁) hα0 hα1
  have hzero : Real.log (a₁ / a₀) + Real.log (1 - a₁ / (a₀ + a₁)) -
      Real.log (a₁ / (a₀ + a₁)) = 0 := by
    rw [h1α, Real.log_div ha1.ne' ha0.ne', Real.log_div ha0.ne' hsum_pos.ne',
      Real.log_div ha1.ne' hsum_pos.ne']
    ring
  rwa [hzero] at hd

/-- Strict uniqueness of the maximizer `α = a₁ / (a₀ + a₁)` on `[0, 1]`. -/
theorem entropyObj_lt_at_opt {a₀ a₁ x : ℝ} (ha0 : 0 < a₀) (ha1 : 0 < a₁)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ a₁ / (a₀ + a₁)) :
    entropyObj a₀ a₁ x < entropyObj a₀ a₁ (a₁ / (a₀ + a₁)) := by
  have hsum_pos : 0 < a₀ + a₁ := add_pos ha0 ha1
  have hα : a₁ / (a₀ + a₁) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hsum_pos).mpr (by linarith)⟩
  have hconv := strictConcaveOn_entropyObj a₀ a₁
  have hderiv := hasDerivAt_entropyObj_opt ha0 ha1
  rcases lt_trichotomy x (a₁ / (a₀ + a₁)) with hlt | heq | hgt
  · have hslope := hconv.lt_slope_of_hasDerivAt hx hα hlt hderiv
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hslope
    linarith
  · exact absurd heq hne
  · have hslope := hconv.slope_lt_of_hasDerivAt hα hx hgt hderiv
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at hslope
    linarith

/-- Global maximization of `entropyObj a₀ a₁` on `[0, 1]` at `α = a₁ / (a₀ + a₁)`. -/
theorem entropyObj_le_at_opt {a₀ a₁ x : ℝ} (ha0 : 0 < a₀) (ha1 : 0 < a₁)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    entropyObj a₀ a₁ x ≤ entropyObj a₀ a₁ (a₁ / (a₀ + a₁)) := by
  by_cases heq : x = a₁ / (a₀ + a₁)
  · rw [heq]
  · exact (entropyObj_lt_at_opt ha0 ha1 hx heq).le

/-- Exact value of `entropyObj a₀ a₁` at `α = a₁ / (a₀ + a₁)`: `log ((a₀ + a₁) / a₀)`. -/
theorem entropyObj_opt_eq {a₀ a₁ : ℝ} (ha0 : 0 < a₀) (ha1 : 0 < a₁) :
    entropyObj a₀ a₁ (a₁ / (a₀ + a₁)) = Real.log ((a₀ + a₁) / a₀) := by
  have hsum_pos : 0 < a₀ + a₁ := add_pos ha0 ha1
  let α := a₁ / (a₀ + a₁)
  have h1α : 1 - α = a₀ / (a₀ + a₁) := by
    dsimp [α]
    field_simp [hsum_pos.ne']
    ring
  rw [entropyObj_apply, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def]
  change α * Real.log (a₁ / a₀) + (-α * Real.log α + -(1 - α) * Real.log (1 - α)) =
    Real.log ((a₀ + a₁) / a₀)
  rw [h1α, Real.log_div ha1.ne' ha0.ne', Real.log_div hsum_pos.ne' ha0.ne']
  have hlogα : Real.log α = Real.log a₁ - Real.log (a₀ + a₁) :=
    Real.log_div ha1.ne' hsum_pos.ne'
  have hlog1α : Real.log (a₀ / (a₀ + a₁)) = Real.log a₀ - Real.log (a₀ + a₁) :=
    Real.log_div ha0.ne' hsum_pos.ne'
  rw [hlogα, hlog1α]
  have hsum_α : α + a₀ / (a₀ + a₁) = 1 := by
    dsimp [α]
    field_simp [hsum_pos.ne']
    ring
  calc α * (Real.log a₁ - Real.log a₀) +
        (-α * (Real.log a₁ - Real.log (a₀ + a₁)) +
          -(a₀ / (a₀ + a₁)) * (Real.log a₀ - Real.log (a₀ + a₁)))
      = (α + a₀ / (a₀ + a₁)) * (Real.log (a₀ + a₁) - Real.log a₀) := by ring
    _ = Real.log (a₀ + a₁) - Real.log a₀ := by rw [hsum_α, one_mul]

/-- Optimal exponential value `exp (entropyObj a₀ a₁ (a₁ / (a₀ + a₁))) * a₀ = a₀ + a₁`. -/
theorem exp_entropyObj_opt_mul {a₀ a₁ : ℝ} (ha0 : 0 < a₀) (ha1 : 0 < a₁) :
    Real.exp (entropyObj a₀ a₁ (a₁ / (a₀ + a₁))) * a₀ = a₀ + a₁ := by
  have hsum_pos : 0 < a₀ + a₁ := add_pos ha0 ha1
  rw [entropyObj_opt_eq ha0 ha1, Real.exp_log (div_pos hsum_pos ha0),
    div_mul_cancel₀ _ ha0.ne']

end EntropyObjective

section AsymptoticLimit

private lemma exp_binEntropy_mul_pow_eq {m w : ℕ} (hm : 0 < m) (hwm : w ≤ m)
    {a₀ a₁ : ℝ} (ha0 : 0 < a₀) (ha1 : 0 < a₁) :
    Real.exp ((m : ℝ) * Real.binEntropy ((w : ℝ) / m)) * a₀ ^ (m - w) * a₁ ^ w =
      (a₀ * Real.exp (entropyObj a₀ a₁ ((w : ℝ) / m))) ^ m := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hdiv_pos : 0 < a₁ / a₀ := div_pos ha1 ha0
  have hpow_split : a₀ ^ (m - w) * a₁ ^ w = a₀ ^ m * (a₁ / a₀) ^ w := by
    calc a₀ ^ (m - w) * a₁ ^ w
        = a₀ ^ (m - w) * (a₀ * (a₁ / a₀)) ^ w := by rw [mul_div_cancel₀ _ ha0.ne']
      _ = (a₀ ^ (m - w) * a₀ ^ w) * (a₁ / a₀) ^ w := by rw [mul_pow]; ring
      _ = a₀ ^ ((m - w) + w) * (a₁ / a₀) ^ w := by rw [← pow_add]
      _ = a₀ ^ m * (a₁ / a₀) ^ w := by rw [Nat.sub_add_cancel hwm]
  have hlog_pow :
      (a₁ / a₀) ^ w = Real.exp ((m : ℝ) * (((w : ℝ) / m) * Real.log (a₁ / a₀))) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne', Real.exp_nat_mul, Real.exp_log hdiv_pos]
  calc Real.exp ((m : ℝ) * Real.binEntropy ((w : ℝ) / m)) * a₀ ^ (m - w) * a₁ ^ w
      = Real.exp ((m : ℝ) * Real.binEntropy ((w : ℝ) / m)) *
          (a₀ ^ m * Real.exp ((m : ℝ) * (((w : ℝ) / m) * Real.log (a₁ / a₀)))) := by
        rw [mul_assoc, hpow_split, hlog_pow]
    _ = a₀ ^ m * (Real.exp ((m : ℝ) * (((w : ℝ) / m) * Real.log (a₁ / a₀))) *
          Real.exp ((m : ℝ) * Real.binEntropy ((w : ℝ) / m))) := by ring
    _ = a₀ ^ m * Real.exp ((m : ℝ) * entropyObj a₀ a₁ ((w : ℝ) / m)) := by
        rw [← Real.exp_add, ← mul_add, entropyObj_apply]
    _ = a₀ ^ m * (Real.exp (entropyObj a₀ a₁ ((w : ℝ) / m))) ^ m := by
        rw [Real.exp_nat_mul]
    _ = (a₀ * Real.exp (entropyObj a₀ a₁ ((w : ℝ) / m))) ^ m := by
        rw [← mul_pow]

/-- Exact entropy-objective upper bound on the root cardinality of any constant-weight admissible
extension (`prop:asymptotic limit`). -/
theorem root_extendedCapProduct_le_entropyObj {m n w : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hwm : w ≤ m) {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)} {S : Finset (Fin m → Fin 3)}
    (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂) (hA0 : 0 < A₀.card) (hA1 : 0 < A₁.card)
    (hcard12 : A₁.card = A₂.card) (hS : Finset.IsConstWeightAdmissible m w S) :
    ((Finset.extendedCapProduct A₀ A₁ A₂ S).card : ℝ) ^ (1 / ((m * n : ℕ) : ℝ)) ≤
      ((A₀.card : ℝ) * Real.exp (entropyObj A₀.card A₁.card ((w : ℝ) / m))) ^ (1 / (n : ℝ)) := by
  have ha0 : (0 : ℝ) < A₀.card := by positivity
  have ha1 : (0 : ℝ) < A₁.card := by positivity
  have hchoose := Real.choose_le_exp_mul_binEntropy hm hwm
  have hcard_le :
      ((Finset.extendedCapProduct A₀ A₁ A₂ S).card : ℝ) ≤
        ((A₀.card : ℝ) * Real.exp (entropyObj A₀.card A₁.card ((w : ℝ) / m))) ^ m := by
    rw [Finset.card_extendedCapProduct_of_isConstWeightAdmissible hA hcard12 hS]
    push_cast
    calc (m.choose w : ℝ) * (A₀.card : ℝ) ^ (m - w) * (A₁.card : ℝ) ^ w
        ≤ Real.exp ((m : ℝ) * Real.binEntropy ((w : ℝ) / m)) *
            (A₀.card : ℝ) ^ (m - w) * (A₁.card : ℝ) ^ w := by
          gcongr
      _ = ((A₀.card : ℝ) * Real.exp (entropyObj A₀.card A₁.card ((w : ℝ) / m))) ^ m :=
          exp_binEntropy_mul_pow_eq hm hwm ha0 ha1
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le
    (by positivity : (0 : ℝ) ≤ 1 / ((m * n : ℕ) : ℝ))
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hbase_nonneg :
      0 ≤ (A₀.card : ℝ) * Real.exp (entropyObj A₀.card A₁.card ((w : ℝ) / m)) := by positivity
  refine hrpow.trans_eq ?_
  rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hbase_nonneg, Nat.cast_mul]
  congr 1
  field_simp [hm_ne, hn_ne]

private lemma tendsto_floor_mul_div (α : ℝ) (hα : 0 ≤ α) :
    Tendsto (fun m : ℕ ↦ (Nat.floor ((m : ℝ) * α) : ℝ) / (m : ℝ)) atTop (𝓝 α) := by
  have hsub : Tendsto (fun m : ℕ ↦ α - 1 / (m : ℝ)) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlt := Nat.lt_floor_add_one ((m : ℝ) * α)
    rw [sub_le_iff_le_add]
    calc α = (m : ℝ) * α / (m : ℝ) := by field_simp [hm_pos.ne']
      _ ≤ ((Nat.floor ((m : ℝ) * α) : ℝ) + 1) / (m : ℝ) :=
          div_le_div_of_nonneg_right hlt.le hm_pos.le
      _ = (Nat.floor ((m : ℝ) * α) : ℝ) / (m : ℝ) + 1 / (m : ℝ) := add_div _ _ _
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by positivity
    exact (div_le_iff₀ hm_pos).mpr
      ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hα)).trans_eq (mul_comm _ _))

private lemma tendsto_succ_rpow_neg_inv :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / (1 * x + (-1)))) atTop (𝓝 1) :=
    tendsto_rpow_div_mul_add (-1) 1 (-1) (by norm_num)
  have hnat : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine (hlim.comp hnat).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  simp only [Function.comp_apply]
  congr 1
  ring

/-- Asymptotic optimality of constant-weight admissible extensions (`prop:asymptotic limit`):
given `0 < n`, an extendable triple `(A₀, A₁, A₂)` in `Fin n → ZMod 3` with `0 < A₀.card`,
`0 < A₁.card`, `A₁.card = A₂.card`, and any `ε > 0`, for all sufficiently large `m`,
`w = ⌊m * |A₁| / (|A₀| + |A₁|)⌋` satisfies `0 < w < m`, and every `I(m, w)` produces a cap set in
`Fin (m * n) → ZMod 3` of `(m * n)`-th root size exceeding `(|A₀| + |A₁|)^(1 / n) - ε`. -/
theorem asymptotic_limit_optimal_weight {n : ℕ} (hn : 0 < n)
    {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)} (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂)
    (hA0 : 0 < A₀.card) (hA1 : 0 < A₁.card) (hcard12 : A₁.card = A₂.card)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M,
      let w : ℕ := Nat.floor ((m : ℝ) * ((A₁.card : ℝ) / (A₀.card + A₁.card : ℝ)))
      0 < w ∧ w < m ∧
      ∀ S : Finset (Fin m → Fin 3), Finset.IsConstWeightAdmissible m w S →
        (A₀.card + A₁.card : ℝ) ^ (1 / (n : ℝ)) - ε <
          ((Finset.extendedCapProduct A₀ A₁ A₂ S).card : ℝ) ^ (1 / ((m * n : ℕ) : ℝ)) := by
  let a₀ : ℝ := A₀.card
  let a₁ : ℝ := A₁.card
  let α : ℝ := a₁ / (a₀ + a₁)
  have ha0 : 0 < a₀ := by dsimp [a₀]; positivity
  have ha1 : 0 < a₁ := by dsimp [a₁]; positivity
  have hsum_pos : 0 < a₀ + a₁ := add_pos ha0 ha1
  have hα_pos : 0 < α := div_pos ha1 hsum_pos
  have hα_lt : α < 1 := (div_lt_one hsum_pos).mpr (by linarith)
  let L : ℕ → ℝ := fun m ↦
    ((m : ℝ) + 1) ^ (-(1 : ℝ) / (m : ℝ)) *
      (a₀ * Real.exp (entropyObj a₀ a₁ ((Nat.floor ((m : ℝ) * α) : ℝ) / (m : ℝ))))
  have hratio : Tendsto (fun m : ℕ ↦ (Nat.floor ((m : ℝ) * α) : ℝ) / (m : ℝ)) atTop (𝓝 α) :=
    tendsto_floor_mul_div α hα_pos.le
  have hexp_lim :
      Tendsto (fun m : ℕ ↦
        Real.exp (entropyObj a₀ a₁ ((Nat.floor ((m : ℝ) * α) : ℝ) / (m : ℝ))))
        atTop (𝓝 (Real.exp (entropyObj a₀ a₁ α))) :=
    (Real.continuous_exp.comp (entropyObj_continuous a₀ a₁)).continuousAt.tendsto.comp hratio
  have hL_lim : Tendsto L atTop (𝓝 (1 * (a₀ * Real.exp (entropyObj a₀ a₁ α)))) :=
    tendsto_succ_rpow_neg_inv.mul (tendsto_const_nhds.mul hexp_lim)
  have hL_val : 1 * (a₀ * Real.exp (entropyObj a₀ a₁ α)) = a₀ + a₁ := by
    rw [one_mul, mul_comm, exp_entropyObj_opt_mul ha0 ha1]
  rw [hL_val] at hL_lim
  have hroot_lim :
      Tendsto (fun m : ℕ ↦ (L m) ^ (1 / (n : ℝ))) atTop (𝓝 ((a₀ + a₁) ^ (1 / (n : ℝ)))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hsum_pos.ne')).tendsto.comp hL_lim
  have hev_lt : ∀ᶠ m : ℕ in atTop,
      (a₀ + a₁) ^ (1 / (n : ℝ)) - ε < (L m) ^ (1 / (n : ℝ)) :=
    hroot_lim.eventually (eventually_gt_nhds (by linarith))
  have hev_w : ∀ᶠ m : ℕ in atTop, 1 / α ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / α))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hev_lt.and (hev_w.and (eventually_ge_atTop 1)))
  refine ⟨max M 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1), fun m hm ↦ ?_⟩
  have hmM : M ≤ m := (le_max_left M 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right M 1).trans hm
  obtain ⟨hLt, hαm, _⟩ := hM m hmM
  let w : ℕ := Nat.floor ((m : ℝ) * α)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hw_pos : 0 < w := by
    have h1m : 1 ≤ (m : ℝ) * α := by
      calc (1 : ℝ) = (1 / α) * α := by field_simp [hα_pos.ne']
        _ ≤ (m : ℝ) * α := mul_le_mul_of_nonneg_right hαm hα_pos.le
    exact Nat.floor_pos.mpr h1m
  have hw_lt : w < m := by
    have hcast : (w : ℝ) < m :=
      (Nat.floor_le (mul_nonneg hm_pos.le hα_pos.le)).trans_lt (by nlinarith)
    exact_mod_cast hcast
  refine ⟨hw_pos, hw_lt, fun S hS ↦ ?_⟩
  have hchoose := Real.exp_mul_binEntropy_div_le_choose hm1 hw_lt.le
  have hpow_eq := exp_binEntropy_mul_pow_eq hm1 hw_lt.le ha0 ha1
  have hcard_ge :
      ((m : ℝ) + 1)⁻¹ * (a₀ * Real.exp (entropyObj a₀ a₁ ((w : ℝ) / m))) ^ m ≤
        ((Finset.extendedCapProduct A₀ A₁ A₂ S).card : ℝ) := by
    rw [Finset.card_extendedCapProduct_of_isConstWeightAdmissible hA hcard12 hS]
    push_cast
    calc ((m : ℝ) + 1)⁻¹ * (a₀ * Real.exp (entropyObj a₀ a₁ ((w : ℝ) / m))) ^ m
        = (Real.exp ((m : ℝ) * Real.binEntropy ((w : ℝ) / m)) / ((m : ℝ) + 1)) *
            a₀ ^ (m - w) * a₁ ^ w := by
          rw [← hpow_eq]
          ring
      _ ≤ (m.choose w : ℝ) * a₀ ^ (m - w) * a₁ ^ w := by
          gcongr
  have hLm_nonneg : 0 ≤ L m := by
    dsimp [L]
    positivity
  have hLm_pow :
      (L m) ^ m = ((m : ℝ) + 1)⁻¹ * (a₀ * Real.exp (entropyObj a₀ a₁ ((w : ℝ) / m))) ^ m := by
    dsimp [L, w]
    rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) + 1) ^ (-(1 : ℝ) / (m : ℝ))) m,
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hm_pos.ne', Real.rpow_neg_one]
  have hrpow_le := Real.rpow_le_rpow (pow_nonneg hLm_nonneg m) (hLm_pow.symm ▸ hcard_ge)
    (by positivity : (0 : ℝ) ≤ 1 / ((m * n : ℕ) : ℝ))
  have hLm_root :
      ((L m) ^ m) ^ (1 / ((m * n : ℕ) : ℝ)) = (L m) ^ (1 / (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast (L m) m, ← Real.rpow_mul hLm_nonneg, Nat.cast_mul]
    congr 1
    field_simp [hm_pos.ne', hn_ne]
  exact hLt.trans_le (hLm_root ▸ hrpow_le)

end AsymptoticLimit

section EdelConjectureConsequences

/-- Conditional asymptotic cap-set lower bound from `Additive.EdelAdmissibleSetConjecture`
(`prop:asymptotic limit` + `conj1`): for every extendable triple `(A₀, A₁, A₂)` in
`Fin n → ZMod 3` (`0 < n`, `0 < A₀.card`, `0 < A₁.card`, `A₁.card = A₂.card`) and every
`0 < ε ≤ (A₀.card + A₁.card)^(1/n)`, for all sufficiently large `N` there exists a cap set in
`Fin N → ZMod 3` of size `> ((A₀.card + A₁.card)^(1/n) - ε)^N`. -/
theorem edelConjecture_implies_asymptotic_capSet
    (hConj : Additive.EdelAdmissibleSetConjecture) {n : ℕ} (hn : 0 < n)
    {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)} (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂)
    (hA0 : 0 < A₀.card) (hA1 : 0 < A₁.card) (hcard12 : A₁.card = A₂.card)
    {ε : ℝ} (hε : 0 < ε) (hεc : ε ≤ (A₀.card + A₁.card : ℝ) ^ (1 / (n : ℝ))) :
    ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M, ∃ C : Finset (Fin N → ZMod 3),
      C.IsCapSet ∧ ((A₀.card + A₁.card : ℝ) ^ (1 / (n : ℝ)) - ε) ^ N < (C.card : ℝ) := by
  let c₀ : ℝ := (A₀.card + A₁.card : ℝ) ^ (1 / (n : ℝ))
  have hc0_pos : 0 < c₀ := by
    dsimp [c₀]
    positivity
  have hε2_pos : 0 < ε / 2 := half_pos hε
  let c : ℝ := c₀ - ε / 2
  have hc_pos : 0 < c := by
    dsimp [c]
    linarith
  have hε2_le : ε / 2 ≤ c := by
    dsimp [c]
    linarith
  obtain ⟨m, hm, hopt⟩ :=
    asymptotic_limit_optimal_weight hn hA hA0 hA1 hcard12 hε2_pos
  obtain ⟨hw_pos, hw_lt, hS_bound⟩ := hopt m le_rfl
  set w : ℕ := Nat.floor ((m : ℝ) * ((A₁.card : ℝ) / (A₀.card + A₁.card : ℝ)))
  obtain ⟨S, hS⟩ := hConj m w hw_pos hw_lt
  have hB_cap : (Finset.extendedCapProduct A₀ A₁ A₂ S).IsCapSet :=
    Finset.isCapSet_extendedCapProduct hA hS.1
  have hB_root :
      c < ((Finset.extendedCapProduct A₀ A₁ A₂ S).card : ℝ) ^ (1 / ((m * n : ℕ) : ℝ)) :=
    hS_bound S hS
  have hmn_pos : 0 < m * n := mul_pos hm hn
  have hB_card :
      c ^ (m * n) ≤ ((Finset.extendedCapProduct A₀ A₁ A₂ S).card : ℝ) := by
    have hrpow := Real.rpow_le_rpow hc_pos.le hB_root.le
      (by positivity : (0 : ℝ) ≤ ((m * n : ℕ) : ℝ))
    have hmn_ne : ((m * n : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hmn_ne, Real.rpow_one,
      Real.rpow_natCast] at hrpow
    exact hrpow
  obtain ⟨M, hM, hcap⟩ :=
    exists_capSet_asymptotic_lower_bound hmn_pos hc_pos hε2_pos hε2_le hB_cap hB_card
  refine ⟨M, hM, fun N hN ↦ ?_⟩
  obtain ⟨C, hC, hC_card⟩ := hcap N hN
  have hc_eq : c - ε / 2 = c₀ - ε := by
    dsimp [c]
    ring
  exact ⟨C, hC, hc_eq ▸ hC_card⟩

/-- Unrestricted root version of `edelConjecture_implies_asymptotic_capSet`: valid for every
`ε > 0` without an upper cap on `ε`. -/
theorem edelConjecture_implies_root_capSet
    (hConj : Additive.EdelAdmissibleSetConjecture) {n : ℕ} (hn : 0 < n)
    {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)} (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂)
    (hA0 : 0 < A₀.card) (hA1 : 0 < A₁.card) (hcard12 : A₁.card = A₂.card)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M, ∃ C : Finset (Fin N → ZMod 3),
      C.IsCapSet ∧
        (A₀.card + A₁.card : ℝ) ^ (1 / (n : ℝ)) - ε < (C.card : ℝ) ^ (1 / (N : ℝ)) := by
  let c₀ : ℝ := (A₀.card + A₁.card : ℝ) ^ (1 / (n : ℝ))
  have hc0_pos : 0 < c₀ := by dsimp [c₀]; positivity
  by_cases hεc : ε ≤ c₀
  · obtain ⟨M, hM, hspec⟩ :=
      edelConjecture_implies_asymptotic_capSet hConj hn hA hA0 hA1 hcard12 hε hεc
    refine ⟨M, hM, fun N hN ↦ ?_⟩
    obtain ⟨C, hC, hlt⟩ := hspec N hN
    have hN_pos : (0 : ℝ) < N := by
      have : 0 < N := lt_of_lt_of_le hM hN
      positivity
    have hrpow := Real.rpow_lt_rpow (pow_nonneg (sub_nonneg.mpr hεc) N) hlt
      (by positivity : (0 : ℝ) < 1 / (N : ℝ))
    rw [← Real.rpow_natCast (c₀ - ε) N, ← Real.rpow_mul (sub_nonneg.mpr hεc),
      mul_one_div_cancel hN_pos.ne', Real.rpow_one] at hrpow
    exact ⟨C, hC, hrpow⟩
  · push Not at hεc
    refine ⟨1, Nat.one_pos, fun N _ ↦ ⟨{(0 : Fin N → ZMod 3)}, Finset.isCapSet_singleton _, ?_⟩⟩
    rw [Finset.card_singleton, Nat.cast_one, Real.one_rpow]
    linarith

/-- Optimal weight ratio `112 / (12 + 112) = 28 / 31` for the 6-dimensional extendable triple
(Remark L431). -/
theorem optRatio_12_112 : (112 : ℝ) / (12 + 112) = 28 / 31 := by
  norm_num

/-- Conditional `(124^(1/6) - ε)^N` cap-set lower bound from
`Additive.EdelAdmissibleSetConjecture` (Remark L431 + Conjecture `conj1`). -/
theorem edelConjecture_implies_124_limit
    (hConj : Additive.EdelAdmissibleSetConjecture) {A₀ A₁ A₂ : Finset (Fin 6 → ZMod 3)}
    (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂)
    (h0 : A₀.card = 12) (h1 : A₁.card = 112) (h2 : A₂.card = 112)
    {ε : ℝ} (hε : 0 < ε) (hεc : ε ≤ (124 : ℝ) ^ (1 / 6 : ℝ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M, ∃ C : Finset (Fin N → ZMod 3),
      C.IsCapSet ∧ ((124 : ℝ) ^ (1 / 6 : ℝ) - ε) ^ N < (C.card : ℝ) := by
  have hsum : (A₀.card + A₁.card : ℝ) ^ (1 / ((6 : ℕ) : ℝ)) = (124 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [h0, h1]
    norm_num
  have hres := edelConjecture_implies_asymptotic_capSet hConj (by omega : 0 < 6) hA
    (by omega) (by omega) (h1.trans h2.symm) hε (hsum.symm ▸ hεc)
  simpa only [hsum] using hres

/-- Unrestricted root version of `edelConjecture_implies_124_limit` (Remark L431 + `conj1`). -/
theorem edelConjecture_implies_124_root_limit
    (hConj : Additive.EdelAdmissibleSetConjecture) {A₀ A₁ A₂ : Finset (Fin 6 → ZMod 3)}
    (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂)
    (h0 : A₀.card = 12) (h1 : A₁.card = 112) (h2 : A₂.card = 112)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M, ∃ C : Finset (Fin N → ZMod 3),
      C.IsCapSet ∧ (124 : ℝ) ^ (1 / 6 : ℝ) - ε < (C.card : ℝ) ^ (1 / (N : ℝ)) := by
  have hsum : (A₀.card + A₁.card : ℝ) ^ (1 / ((6 : ℕ) : ℝ)) = (124 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [h0, h1]
    norm_num
  have hres := edelConjecture_implies_root_capSet hConj (by omega : 0 < 6) hA
    (by omega) (by omega) (h1.trans h2.symm) hε
  simpa only [hsum] using hres

/-- Conditional `2.233^N` cap-set lower bound from `Additive.EdelAdmissibleSetConjecture`
(Conjecture `conj1`). -/
theorem edelConjecture_implies_2233
    (hConj : Additive.EdelAdmissibleSetConjecture) {A₀ A₁ A₂ : Finset (Fin 6 → ZMod 3)}
    (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂)
    (h0 : A₀.card = 12) (h1 : A₁.card = 112) (h2 : A₂.card = 112) :
    ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M, ∃ C : Finset (Fin N → ZMod 3),
      C.IsCapSet ∧ (2.233 : ℝ) ^ N < (C.card : ℝ) := by
  have hpow_lt : (2.233 : ℝ) ^ 6 < 124 := by norm_num
  have hlt : (2.233 : ℝ) < (124 : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hpow_lt (by norm_num : (0 : ℝ) < 1 / 6)
    rw [← Real.rpow_natCast (2.233 : ℝ) 6, ← Real.rpow_mul (by positivity),
      show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  let ε : ℝ := (124 : ℝ) ^ (1 / 6 : ℝ) - 2.233
  have hε_pos : 0 < ε := sub_pos.mpr hlt
  have hεc : ε ≤ (124 : ℝ) ^ (1 / 6 : ℝ) := by
    dsimp [ε]
    linarith
  obtain ⟨M, hM, hspec⟩ := edelConjecture_implies_124_limit hConj hA h0 h1 h2 hε_pos hεc
  have heq : (124 : ℝ) ^ (1 / 6 : ℝ) - ε = 2.233 := by
    dsimp [ε]
    ring
  refine ⟨M, hM, fun N hN ↦ ?_⟩
  obtain ⟨C, hC, hltC⟩ := hspec N hN
  exact ⟨C, hC, heq ▸ hltC⟩

end EdelConjectureConsequences

section UnconditionalFamilies

private lemma two_mul_card_union₃_add_card_inter₃ {α : Type*} [DecidableEq α]
    (A B C : Finset α)
    (hcov : ∀ x ∈ A ∪ B ∪ C, (x ∈ A ∧ x ∈ B) ∨ (x ∈ B ∧ x ∈ C) ∨ (x ∈ A ∧ x ∈ C)) :
    2 * (A ∪ B ∪ C).card + (A ∩ B ∩ C).card = A.card + B.card + C.card := by
  let U := A ∪ B ∪ C
  let I := A ∩ B ∩ C
  have hAU : A ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hBU : B ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hCU : C ⊆ U := Finset.subset_union_right
  have hIU : I ⊆ U := (Finset.inter_subset_left.trans Finset.inter_subset_left).trans hAU
  have hsum_ind : ∀ X : Finset α, X ⊆ U → ∑ x ∈ U, (if x ∈ X then 1 else 0) = X.card := by
    intro X hXU
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hXU hx, hx⟩⟩
  have hsum_eq :
      ∑ x ∈ U, (2 + (if x ∈ I then 1 else 0)) =
        ∑ x ∈ U, ((if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) +
          (if x ∈ C then 1 else 0)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hc := hcov x hx
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;>
      simp [I, hA, hB, hC] at hc ⊢
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm U.card 2,
    hsum_ind I hIU] at hsum_eq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    hsum_ind A hAU, hsum_ind B hBU, hsum_ind C hCU] at hsum_eq
  exact hsum_eq

private lemma card_union₃_ge_succ_of_ne {α : Type*} [DecidableEq α] {w : ℕ}
    {A B C : Finset α} (hA : A.card = w) (hB : B.card = w) (hne : A ≠ B) :
    w + 1 ≤ (A ∪ B ∪ C).card := by
  have hnot : ¬ B ⊆ A :=
    fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by rw [hA, hB])).symm
  obtain ⟨x, hxB, hxA⟩ := Finset.not_subset.mp hnot
  have hsub : insert x A ⊆ A ∪ B ∪ C := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyA
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxB)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyA)
  calc w + 1 = (insert x A).card := by rw [Finset.card_insert_of_notMem hxA, hA]
    _ ≤ (A ∪ B ∪ C).card := Finset.card_le_card hsub

private lemma subset_orderEmbOfFin_char {m K : ℕ} {U X : Finset (Fin m)}
    (hU : U.card = K) (hXU : X ⊆ U) (hX : X.card = K - 1) (hK : 1 ≤ K) :
    ∃ i₀ : Fin K,
      (∀ j : Fin K, U.orderEmbOfFin hU j ∈ X ↔ j ≠ i₀) ∧
      (∀ j : Fin K, (X.filter (· < U.orderEmbOfFin hU j)).card =
        (Finset.univ.filter fun r : Fin K ↦ r ≠ i₀ ∧ r < j).card) := by
  let u := U.orderEmbOfFin hU
  have hsdiff : (U \ X).card = 1 := by
    rw [Finset.card_sdiff_of_subset hXU, hU, hX]
    omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hsdiff
  have hx₀_mem : x₀ ∈ U \ X := hx₀ ▸ Finset.mem_singleton_self x₀
  have hx₀U : x₀ ∈ U := (Finset.mem_sdiff.mp hx₀_mem).1
  have himg : Finset.univ.image u = U := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact Finset.orderEmbOfFin_mem U hU j
    · rw [Finset.card_image_of_injective _ u.injective, Finset.card_univ, Fintype.card_fin, hU]
  have hx₀_img : x₀ ∈ Finset.univ.image u := himg.symm ▸ hx₀U
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hx₀_img
  have hmem : ∀ j : Fin K, u j ∈ X ↔ j ≠ i₀ := by
    intro j
    constructor
    · intro hj rfl
      rw [hi₀] at hj
      exact (Finset.mem_sdiff.mp hx₀_mem).2 hj
    · intro hne
      by_contra hj
      have hs : u j ∈ U \ X := Finset.mem_sdiff.mpr ⟨Finset.orderEmbOfFin_mem U hU j, hj⟩
      rw [hx₀, Finset.mem_singleton, ← hi₀] at hs
      exact hne (u.injective hs)
  refine ⟨i₀, hmem, fun j ↦ ?_⟩
  have hfilt : X.filter (· < u j) =
      (Finset.univ.filter fun r : Fin K ↦ r ≠ i₀ ∧ r < j).image u := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hyX, hyj⟩
      have hy_img : y ∈ Finset.univ.image u := himg.symm ▸ hXU hyX
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy_img
      exact ⟨r, ⟨(hmem r).mp hyX, u.lt_iff_lt.mp hyj⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hrj⟩, rfl⟩
      exact ⟨(hmem r).mpr hr, u.lt_iff_lt.mpr hrj⟩
  rw [hfilt, Finset.card_image_of_injective _ u.injective]

private lemma ne_of_orderEmbOfFin_mem {m K : ℕ} {U X Y : Finset (Fin m)}
    (hU : U.card = K) (hXU : X ⊆ U) (hYU : Y ⊆ U) (hXY : X ≠ Y) {ix iy : Fin K}
    (hXm : ∀ j : Fin K, U.orderEmbOfFin hU j ∈ X ↔ j ≠ ix)
    (hYm : ∀ j : Fin K, U.orderEmbOfFin hU j ∈ Y ↔ j ≠ iy) :
    ix ≠ iy := by
  intro heq
  subst heq
  apply hXY
  have himg : Finset.univ.image (U.orderEmbOfFin hU) = U := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      exact Finset.orderEmbOfFin_mem _ hU j
    · rw [Finset.card_image_of_injective _ (U.orderEmbOfFin hU).injective,
        Finset.card_univ, Fintype.card_fin, hU]
  ext y
  constructor
  · intro hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hXU hy)
    exact (hYm j).mpr ((hXm j).mp hy)
  · intro hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hYU hy)
    exact (hXm j).mpr ((hYm j).mp hy)

private lemma constWeight_of_pattern {m w : ℕ}
    (vec : Finset (Fin m) → Fin m → Fin 3)
    (hsupp : ∀ A : Finset (Fin m), ∀ k : Fin m, vec A k ≠ 0 ↔ k ∈ A)
    (hgood : ∀ A B C : Finset (Fin m),
      A.card = w → B.card = w → C.card = w →
      A ≠ B → B ≠ C → A ≠ C →
      (∀ x ∈ A ∪ B ∪ C, (x ∈ A ∧ x ∈ B) ∨ (x ∈ B ∧ x ∈ C) ∨ (x ∈ A ∧ x ∈ C)) →
      ∃ k : Fin m, Ternary.IsGoodTriple (vec A k) (vec B k) (vec C k)) :
    ∃ S : Finset (Fin m → Fin 3), Finset.IsConstWeightAdmissible m w S := by
  have hvec_inj : Function.Injective vec := by
    intro A B h
    ext k
    rw [← hsupp A k, ← hsupp B k, h]
  refine ⟨(Finset.univ.powersetCard w).image vec, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs s' hs' hne
    rcases Finset.mem_image.mp hs with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hs' with ⟨B, hB, rfl⟩
    rw [Finset.mem_powersetCard] at hA hB
    have hAB : A ≠ B := fun h ↦ hne (congrArg vec h)
    have hnotBA : ¬ B ⊆ A := fun hsub ↦
      hAB (Finset.eq_of_subset_of_card_le hsub (by rw [hA.2, hB.2])).symm
    have hnotAB : ¬ A ⊆ B := fun hsub ↦
      hAB (Finset.eq_of_subset_of_card_le hsub (by rw [hA.2, hB.2]))
    obtain ⟨i, hiB, hiA⟩ := Finset.not_subset.mp hnotBA
    obtain ⟨j, hjA, hjB⟩ := Finset.not_subset.mp hnotAB
    refine ⟨⟨i, ?_, (hsupp B i).mpr hiB⟩, ⟨j, (hsupp A j).mpr hjA, ?_⟩⟩
    · by_contra h0; exact hiA ((hsupp A i).mp h0)
    · by_contra h0; exact hjB ((hsupp B j).mp h0)
  · intro s hs s' hs' s'' hs'' h12 h23 h13
    rcases Finset.mem_image.mp hs with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hs' with ⟨B, hB, rfl⟩
    rcases Finset.mem_image.mp hs'' with ⟨C, hC, rfl⟩
    rw [Finset.mem_powersetCard] at hA hB hC
    have hAB : A ≠ B := fun h ↦ h12 (congrArg vec h)
    have hBC : B ≠ C := fun h ↦ h23 (congrArg vec h)
    have hAC : A ≠ C := fun h ↦ h13 (congrArg vec h)
    by_cases hcov : ∀ x ∈ A ∪ B ∪ C, (x ∈ A ∧ x ∈ B) ∨ (x ∈ B ∧ x ∈ C) ∨ (x ∈ A ∧ x ∈ C)
    · exact hgood A B C hA.2 hB.2 hC.2 hAB hBC hAC hcov
    · push Not at hcov
      obtain ⟨k, hkU, hnot⟩ := hcov
      by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B <;> by_cases hkC : k ∈ C
      · simp_all
      · simp_all
      · simp_all
      · exact ⟨k, Or.inr (Or.inr (Or.inl ⟨(hsupp A k).mpr hkA,
          by_contra fun h ↦ hkB ((hsupp B k).mp h),
          by_contra fun h ↦ hkC ((hsupp C k).mp h)⟩))⟩
      · simp_all
      · exact ⟨k, Or.inr (Or.inl ⟨by_contra fun h ↦ hkA ((hsupp A k).mp h),
          (hsupp B k).mpr hkB,
          by_contra fun h ↦ hkC ((hsupp C k).mp h)⟩)⟩
      · exact ⟨k, Or.inl ⟨by_contra fun h ↦ hkA ((hsupp A k).mp h),
          by_contra fun h ↦ hkB ((hsupp B k).mp h),
          (hsupp C k).mpr hkC⟩⟩
      · refine False.elim ?_
        rcases Finset.mem_union.mp hkU with hABk | hkC'
        · rcases Finset.mem_union.mp hABk with hkA' | hkB'
          · exact hkA hkA'
          · exact hkB hkB'
        · exact hkC hkC'
  · rw [Finset.card_image_of_injective _ hvec_inj, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨A, hA, rfl⟩
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.ternaryWeight_def]
    have hfilt : (Finset.univ.filter fun k : Fin m ↦ vec A k ≠ 0) = A := by
      ext k
      simp [hsupp A k]
    rw [hfilt, hA.2]

private def pat2 (i j : Fin 3) : Fin 3 :=
  if j = i then 0
  else if (Finset.univ.filter fun r : Fin 3 ↦ r ≠ i ∧ r < j).card = 0 then 1 else 2

private lemma pat2_good :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      ∃ j : Fin 3, Ternary.IsGoodTriple (pat2 a j) (pat2 b j) (pat2 c j) := by
  decide

private def weightTwoVec (m : ℕ) (A : Finset (Fin m)) (k : Fin m) : Fin 3 :=
  if k ∈ A then (if (A.filter (· < k)).card = 0 then 1 else 2) else 0

/-- Unconditional existence of `I(m, 2)` for every `m : ℕ` (Remark L439): orienting each
2-subset `{i < j}` with `1` at `i` and `2` at `j`. -/
theorem exists_constWeightAdmissible_two (m : ℕ) :
    ∃ S : Finset (Fin m → Fin 3), Finset.IsConstWeightAdmissible m 2 S := by
  refine constWeight_of_pattern (weightTwoVec m) ?_ ?_
  · intro A k
    by_cases hk : k ∈ A
    · by_cases h0 : (A.filter (· < k)).card = 0 <;> simp [weightTwoVec, hk, h0]
    · simp [weightTwoVec, hk]
  · intro A B C hA hB hC hAB hBC hAC hcov
    have hsum := two_mul_card_union₃_add_card_inter₃ A B C hcov
    have hge := card_union₃_ge_succ_of_ne (C := C) hA hB hAB
    have hU : (A ∪ B ∪ C).card = 3 := by omega
    have hAU : A ⊆ A ∪ B ∪ C := Finset.subset_union_left.trans Finset.subset_union_left
    have hBU : B ⊆ A ∪ B ∪ C := Finset.subset_union_right.trans Finset.subset_union_left
    have hCU : C ⊆ A ∪ B ∪ C := Finset.subset_union_right
    obtain ⟨ia, hAmem, hArank⟩ := subset_orderEmbOfFin_char hU hAU (by rw [hA]) (by omega)
    obtain ⟨ib, hBmem, hBrank⟩ := subset_orderEmbOfFin_char hU hBU (by rw [hB]) (by omega)
    obtain ⟨ic, hCmem, hCrank⟩ := subset_orderEmbOfFin_char hU hCU (by rw [hC]) (by omega)
    have hab : ia ≠ ib := ne_of_orderEmbOfFin_mem hU hAU hBU hAB hAmem hBmem
    have hbc : ib ≠ ic := ne_of_orderEmbOfFin_mem hU hBU hCU hBC hBmem hCmem
    have hac : ia ≠ ic := ne_of_orderEmbOfFin_mem hU hAU hCU hAC hAmem hCmem
    obtain ⟨j, hj⟩ := pat2_good ia ib ic hab hbc hac
    refine ⟨(A ∪ B ∪ C).orderEmbOfFin hU j, ?_⟩
    have hpat : ∀ {X : Finset (Fin m)} {ix : Fin 3},
        (∀ t : Fin 3, (A ∪ B ∪ C).orderEmbOfFin hU t ∈ X ↔ t ≠ ix) →
        (X.filter (· < (A ∪ B ∪ C).orderEmbOfFin hU j)).card =
          (Finset.univ.filter fun r : Fin 3 ↦ r ≠ ix ∧ r < j).card →
        weightTwoVec m X ((A ∪ B ∪ C).orderEmbOfFin hU j) = pat2 ix j := by
      intro X ix hXm hXr
      by_cases hji : j = ix
      · have hnot : (A ∪ B ∪ C).orderEmbOfFin hU j ∉ X := by
          rw [hXm]
          exact not_not.mpr hji
        rw [weightTwoVec, pat2]
        split_ifs
        rfl
      · have hmem : (A ∪ B ∪ C).orderEmbOfFin hU j ∈ X := (hXm j).mpr hji
        rw [weightTwoVec, pat2]
        simp only [hXr]
        split_ifs <;> rfl
    rw [hpat hAmem (hArank j), hpat hBmem (hBrank j), hpat hCmem (hCrank j)]
    exact hj

private def pat3 (i j : Fin 4) : Fin 3 :=
  if j = i then 0
  else if (Finset.univ.filter fun r : Fin 4 ↦ r ≠ i ∧ r < j).card = 1 then 2 else 1

private lemma pat3_good :
    ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      ∃ j : Fin 4, Ternary.IsGoodTriple (pat3 a j) (pat3 b j) (pat3 c j) := by
  decide

private def weightThreeVec (m : ℕ) (A : Finset (Fin m)) (k : Fin m) : Fin 3 :=
  if k ∈ A then (if (A.filter (· < k)).card = 1 then 2 else 1) else 0

/-- Unconditional existence of `I(m, 3)` for every `m : ℕ` (Remark L439): orienting each
3-subset `{i < j < k}` as `(1, 2, 1)`. -/
theorem exists_constWeightAdmissible_three (m : ℕ) :
    ∃ S : Finset (Fin m → Fin 3), Finset.IsConstWeightAdmissible m 3 S := by
  refine constWeight_of_pattern (weightThreeVec m) ?_ ?_
  · intro A k
    by_cases hk : k ∈ A
    · by_cases h1 : (A.filter (· < k)).card = 1 <;> simp [weightThreeVec, hk, h1]
    · simp [weightThreeVec, hk]
  · intro A B C hA hB hC hAB hBC hAC hcov
    have hsum := two_mul_card_union₃_add_card_inter₃ A B C hcov
    have hge := card_union₃_ge_succ_of_ne (C := C) hA hB hAB
    have hU : (A ∪ B ∪ C).card = 4 := by omega
    have hAU : A ⊆ A ∪ B ∪ C := Finset.subset_union_left.trans Finset.subset_union_left
    have hBU : B ⊆ A ∪ B ∪ C := Finset.subset_union_right.trans Finset.subset_union_left
    have hCU : C ⊆ A ∪ B ∪ C := Finset.subset_union_right
    obtain ⟨ia, hAmem, hArank⟩ := subset_orderEmbOfFin_char hU hAU (by rw [hA]) (by omega)
    obtain ⟨ib, hBmem, hBrank⟩ := subset_orderEmbOfFin_char hU hBU (by rw [hB]) (by omega)
    obtain ⟨ic, hCmem, hCrank⟩ := subset_orderEmbOfFin_char hU hCU (by rw [hC]) (by omega)
    have hab : ia ≠ ib := ne_of_orderEmbOfFin_mem hU hAU hBU hAB hAmem hBmem
    have hbc : ib ≠ ic := ne_of_orderEmbOfFin_mem hU hBU hCU hBC hBmem hCmem
    have hac : ia ≠ ic := ne_of_orderEmbOfFin_mem hU hAU hCU hAC hAmem hCmem
    obtain ⟨j, hj⟩ := pat3_good ia ib ic hab hbc hac
    refine ⟨(A ∪ B ∪ C).orderEmbOfFin hU j, ?_⟩
    have hpat : ∀ {X : Finset (Fin m)} {ix : Fin 4},
        (∀ t : Fin 4, (A ∪ B ∪ C).orderEmbOfFin hU t ∈ X ↔ t ≠ ix) →
        (X.filter (· < (A ∪ B ∪ C).orderEmbOfFin hU j)).card =
          (Finset.univ.filter fun r : Fin 4 ↦ r ≠ ix ∧ r < j).card →
        weightThreeVec m X ((A ∪ B ∪ C).orderEmbOfFin hU j) = pat3 ix j := by
      intro X ix hXm hXr
      by_cases hji : j = ix
      · have hnot : (A ∪ B ∪ C).orderEmbOfFin hU j ∉ X := by
          rw [hXm]
          exact not_not.mpr hji
        rw [weightThreeVec, pat3]
        split_ifs
        rfl
      · have hmem : (A ∪ B ∪ C).orderEmbOfFin hU j ∈ X := (hXm j).mpr hji
        rw [weightThreeVec, pat3]
        simp only [hXr]
        split_ifs <;> rfl
    rw [hpat hAmem (hArank j), hpat hBmem (hBrank j), hpat hCmem (hCrank j)]
    exact hj

/-- Collection of all unconditional constant-weight admissible families cited in Remark L439:
`I(m, 0)`, `I(m, 1)`, `I(m, 2)`, `I(m, 3)`, `\tilde{I}(m, m - 1)` (`m ≥ 2`), and `I(m, m)`. -/
theorem exists_constWeightAdmissible_known (m : ℕ) :
    (∃ S, Finset.IsConstWeightAdmissible m 0 S) ∧
    (∃ S, Finset.IsConstWeightAdmissible m 1 S) ∧
    (∃ S, Finset.IsConstWeightAdmissible m 2 S) ∧
    (∃ S, Finset.IsConstWeightAdmissible m 3 S) ∧
    (2 ≤ m → ∃ S, Finset.IsConstWeightRecAdmissible m (m - 1) S) ∧
    (∃ S, Finset.IsConstWeightAdmissible m m S) :=
  ⟨Finset.exists_constWeightAdmissible_zero m,
   Finset.exists_constWeightAdmissible_one m,
   exists_constWeightAdmissible_two m,
   exists_constWeightAdmissible_three m,
   fun hm ↦ Finset.exists_constWeightRecAdmissible_pred hm,
   Finset.exists_constWeightAdmissible_self m⟩

end UnconditionalFamilies

end Papers.arxiv_2209_10045
