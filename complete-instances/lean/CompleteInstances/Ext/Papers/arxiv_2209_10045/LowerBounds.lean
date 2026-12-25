-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/LowerBounds.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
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

public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.CapSet
public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.ExtendedCapProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import CompleteInstances.Ext.Papers.arxiv_2209_10045.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CompleteInstances.Ext.Papers.arxiv_2209_10045.Asymptotics
import CompleteInstances.Ext.Papers.arxiv_2209_10045.DesignCap
import CompleteInstances.Ext.Papers.arxiv_2209_10045.WitnessI10_6
import CompleteInstances.Ext.Papers.arxiv_2209_10045.WitnessI11_6
import CompleteInstances.Ext.Papers.arxiv_2209_10045.WitnessI11_7
import CompleteInstances.Ext.Papers.arxiv_2209_10045.WitnessS0

/-!
# Explicit Cap-Set Lower Bounds and Meta-Extended Construction for `arXiv:2209.10045`

This module formalizes the concrete cap-set lower bounds and main theorems from Sections 1–4 of
Fred Tyrrell, *New Lower Bounds for Cap Sets* (`arXiv:2209.10045`), all under standard Lean axioms:

1. **Computer-Assisted Admissible Sets (`computer caps`)**: Combined existence of `I(11, 7)`,
   `I(11, 6)`, and `I(10, 6)` verified via `WitnessI11_7`, `WitnessI11_6`, and `WitnessI10_6`.
2. **Dimension-396 Bound (`thm:396`, Remark `otherbounds`)**: Explicit cap set in
   `Fin 396 → ZMod 3` of size `Nat.choose 11 7 * 6 ^ 4 * 12 ^ 4 * 112 ^ 62`, asymptotic bound
   `2.217981^m < |C|` for large `m`, and explicit constructions from `I(10, 6)` (`Fin 420`) and
   `I(11, 6)` (`Fin 462`) with `Ĩ(7, 6)`, proving both beat Edel's `480`-dimensional bound while
   remaining strictly below the `396`-dimensional rate.
3. **Meta-Extended Admissible Set (`T' ⊆ Fin 1562 → Fin 3`, Lemma L366)**: Meta-extending the
   collection `(setS0, setI11_7, setS2)` from `WitnessS0` by `Ĩ(142, 141)` yields an admissible
   set `T'` of size `142 * 37 * Nat.choose 11 7 ^ 141` and constant weight `990`.
4. **Main Theorem (`main`, Remark L380–383)**: Extending the `36`-dimensional extendable collection
   from `Ĩ(6, 5)` and `(capA0, capA1, capA2)` by `T'` yields a cap set in `Fin 56232 → ZMod 3`
   of size `Nat.choose 11 7 ^ 141 * 6 ^ 572 * 12 ^ 572 * 112 ^ 8800 * 37 * 142`, strictly
   improving `thm:396`, yielding `(2.218021 : ℝ)^m < |C|` for all sufficiently large `m`, and
   showing why the `(I(11, 6), |S₀| ≤ 20)` meta-extendable family cannot beat `2.218021`.
5. **Conditional `124^{1/6}` / `2.233` Bounds**: Specialization of Section 4's conditional results
   under `Additive.EdelAdmissibleSetConjecture` directly to `(capA0, capA1, capA2)`.
6. **Source Discrepancy Witnesses**: Compiling verification that the displayed `6×10` matrix at
   `main.tex:247–254` fails the `(6, 3, 2)`-design property before swapping row 3 columns 5 and 6
   to match `L256`, and that the `56232`-dimensional cap set has `19,455` digits
   (`≈ 2.2067 × 10^19454`) rather than `2.21 × 10^19455` (`L381`).

## Main declarations

* `Papers.arxiv_2209_10045.card_extendedCapProduct_of_constWeight`: cardinality of an admissible
  constant-weight extended product without requiring size `m.choose w`.
* `Papers.arxiv_2209_10045.lemma_computer_caps`: existence of `I(11, 7)`, `I(11, 6)`, and
  `I(10, 6)`.
* `Papers.arxiv_2209_10045.theorem_396`, `Papers.arxiv_2209_10045.theorem_396_asymptotic`,
  `Papers.arxiv_2209_10045.theorem_396_root_asymptotic`,
  `Papers.arxiv_2209_10045.remark_otherbounds`: `thm:396` and `otherbounds`.
* `Papers.arxiv_2209_10045.lemma_T'_1562`: Lemma L366 (`T' ⊆ Fin 1562 → Fin 3`).
* `Papers.arxiv_2209_10045.theorem_main`, `Papers.arxiv_2209_10045.theorem_main_root`,
  `Papers.arxiv_2209_10045.cap56232_beats_cap396`,
  `Papers.arxiv_2209_10045.remark_meta_I11_6_lt_main`: Theorem `main` and Remark L380–383.
* `Papers.arxiv_2209_10045.design_edelConjecture_implies_124_limit`,
  `Papers.arxiv_2209_10045.design_edelConjecture_implies_2233`: concrete conditional bounds.
* `Papers.arxiv_2209_10045.displayedMatrixEntry`,
  `Papers.arxiv_2209_10045.erratum_displayedMatrix_not_design`,
  `Papers.arxiv_2209_10045.erratum_remark381_orderOfMagnitude`: formal errata witnesses.

## Source correspondence

Formalizes `main.tex` Theorem `main` (L72–76, L376–379), Lemma `computer caps` (L230–232),
Theorem `thm:396` (L269–276), Remark `otherbounds` (L277–279), Lemma L366 (L366–373),
Remark L380–383, and concrete specialization of Section 4 (`L430–436`).

## Formalization Notes

Documents two concrete discrepancies in `main.tex`:
(1) the displayed `6×10` matrix at L247–254 swaps `(3, 5)` and `(3, 6)` relative to the
`(6, 3, 2)`-design block list at L256;
(2) Remark L381 writes `|A| ≈ 2.21 × 10^{19455}`, whereas the exact size from Theorem `main` has
`19,455` decimal digits (`2.206698... × 10^{19454} < 10^{19455}`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_10045

section CardinalityAndHelpers

/-- Cardinality of `extendedCapProduct A₀ A₁ A₂ S` whenever `(A₀, A₁, A₂)` is extendable,
`A₁.card = A₂.card`, and `S` is an admissible set of constant ternary weight `w`. Unlike
`Finset.card_extendedCapProduct_of_isConstWeightAdmissible`, this does not require
`S.card = m.choose w` (needed for the meta-extended set `T' ⊆ Fin 1562 → Fin 3`). -/
theorem card_extendedCapProduct_of_constWeight {m n w : ℕ}
    {A₀ A₁ A₂ : Finset (Fin n → ZMod 3)} {S : Finset (Fin m → Fin 3)}
    (hA : Finset.IsExtendableCapTriple A₀ A₁ A₂) (hcard12 : A₁.card = A₂.card)
    (hS : S.IsAdmissibleTernary) (hw : ∀ s ∈ S, Finset.ternaryWeight s = w) :
    (Finset.extendedCapProduct A₀ A₁ A₂ S).card =
      S.card * A₀.card ^ (m - w) * A₁.card ^ w := by
  rw [Finset.extendedCapProduct_def, Finset.card_biUnion
    (Finset.pairwiseDisjoint_extendedCapBlock hA.disjoint_zero_one hA.disjoint_zero_two hS)]
  have hblock :
      ∀ s ∈ S, (Finset.extendedCapBlock A₀ A₁ A₂ s).card = A₀.card ^ (m - w) * A₁.card ^ w := by
    intro s hs
    rw [Finset.card_extendedCapBlock]
    let nz : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ s i ≠ 0
    have hnz_card : nz.card = w := hw s hs
    have hz_card : (Finset.univ \ nz).card = m - w := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ nz), Finset.card_univ, Fintype.card_fin,
        hnz_card]
    rw [← Finset.prod_sdiff (Finset.subset_univ nz), mul_comm]
    have hprod0 : ∏ i ∈ Finset.univ \ nz,
        (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).card = A₀.card ^ (m - w) := by
      calc ∏ i ∈ Finset.univ \ nz, (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).card
          = ∏ _i ∈ Finset.univ \ nz, A₀.card := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have h0 : s i = 0 := by
              have hmem := (Finset.mem_sdiff.mp hi).2
              simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
              exact hmem
            simp [h0]
        _ = A₀.card ^ (m - w) := by rw [Finset.prod_const, hz_card]
    have hprod1 : ∏ i ∈ nz, (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).card =
        A₁.card ^ w := by
      calc ∏ i ∈ nz, (match s i with | 0 => A₀ | 1 => A₁ | 2 => A₂).card
          = ∏ _i ∈ nz, A₁.card := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : s i ≠ 0 := (Finset.mem_filter.mp hi).2
            match hsi : s i with
            | 0 => exact absurd hsi hne
            | 1 => rfl
            | 2 => exact hcard12.symm
        _ = A₁.card ^ w := by rw [Finset.prod_const, hnz_card]
    exact (congrArg₂ (· * ·) hprod1 hprod0).trans (mul_comm _ _)
  rw [Finset.sum_congr rfl hblock, Finset.sum_const, smul_eq_mul, mul_assoc]

private lemma capSet_of_pred_ext_and_constWeight {k m w : ℕ} (hk : 2 ≤ k)
    {T : Finset (Fin m → Fin 3)} (hT : Finset.IsConstWeightAdmissible m w T) :
    ∃ A : Finset (Fin (m * (k * 6)) → ZMod 3),
      A.IsCapSet ∧
      A.card = m.choose w * (k * 12) ^ (m - w) * 112 ^ ((k - 1) * (m - w) + k * w) := by
  obtain ⟨S, hS⟩ := Finset.exists_constWeightRecAdmissible_pred hk
  let B : Finset (Fin (k * 6) → ZMod 3) := Finset.extendedCapProduct capA0 capA1 capA2 S
  have hB_ext : Finset.IsExtendableCapTriple B (capA1.capPow k) (capA2.capPow k) :=
    Finset.isExtendableCapTriple_extendedCapProduct isExtendableCapTriple_design hS.1
  have hB_card : B.card = k * 12 * 112 ^ (k - 1) := by
    have hk1 : k - (k - 1) = 1 := by omega
    have hk_choose : k.choose (k - 1) = k := by
      rw [Nat.choose_symm (by omega : 1 ≤ k), Nat.choose_one_right]
    rw [Finset.card_extendedCapProduct_of_isConstWeightAdmissible isExtendableCapTriple_design
      (card_capA1.trans card_capA2.symm) hS.isConstWeightAdmissible, hk_choose, hk1,
      pow_one, card_capA0, card_capA1]
  have hpow_eq : (capA1.capPow k).card = (capA2.capPow k).card := by
    rw [Finset.card_capPow, Finset.card_capPow, card_capA1, card_capA2]
  let C : Finset (Fin (m * (k * 6)) → ZMod 3) :=
    Finset.extendedCapProduct B (capA1.capPow k) (capA2.capPow k) T
  refine ⟨C, Finset.isCapSet_extendedCapProduct hB_ext hT.1, ?_⟩
  rw [Finset.card_extendedCapProduct_of_isConstWeightAdmissible hB_ext hpow_eq hT, hB_card,
    Finset.card_capPow, card_capA1]
  calc m.choose w * (k * 12 * 112 ^ (k - 1)) ^ (m - w) * (112 ^ k) ^ w
      = m.choose w * ((k * 12) ^ (m - w) * (112 ^ (k - 1)) ^ (m - w)) * 112 ^ (k * w) := by
        rw [mul_pow, pow_mul]
    _ = m.choose w * (k * 12) ^ (m - w) * (112 ^ ((k - 1) * (m - w)) * 112 ^ (k * w)) := by
        rw [pow_mul]; ring
    _ = m.choose w * (k * 12) ^ (m - w) * 112 ^ ((k - 1) * (m - w) + k * w) := by
        rw [pow_add]

private lemma qpow_norm_lt {a m₁ m₂ : ℚ} {e₁ e₂ : ℕ} (s k : ℕ) (hk : k ≠ 0) (ha : 0 ≤ a)
    (h1 : a < m₁ * (10 : ℚ) ^ e₁) (h2 : m₁ ^ k < m₂ * (10 : ℚ) ^ s) (he : e₂ = e₁ * k + s) :
    a ^ k < m₂ * (10 : ℚ) ^ e₂ := by
  have hp := pow_lt_pow_left₀ h1 ha hk
  rw [mul_pow, ← pow_mul] at hp
  have hmul : m₁ ^ k * (10 : ℚ) ^ (e₁ * k) < (m₂ * (10 : ℚ) ^ s) * (10 : ℚ) ^ (e₁ * k) :=
    mul_lt_mul_of_pos_right h2 (by positivity)
  have hfin : (m₂ * (10 : ℚ) ^ s) * (10 : ℚ) ^ (e₁ * k) = m₂ * (10 : ℚ) ^ e₂ := by
    rw [he, pow_add]
    ring
  exact hfin ▸ hp.trans hmul

private lemma qpow_norm_gt {a m₁ m₂ : ℚ} {e₁ e₂ : ℕ} (s k : ℕ) (hk : k ≠ 0) (hm₁ : 0 ≤ m₁)
    (h1 : m₁ * (10 : ℚ) ^ e₁ < a) (h2 : m₂ * (10 : ℚ) ^ s < m₁ ^ k) (he : e₂ = e₁ * k + s) :
    m₂ * (10 : ℚ) ^ e₂ < a ^ k := by
  have hbase : 0 ≤ m₁ * (10 : ℚ) ^ e₁ := by positivity
  have hp := pow_lt_pow_left₀ h1 hbase hk
  rw [mul_pow, ← pow_mul] at hp
  have hmul : (m₂ * (10 : ℚ) ^ s) * (10 : ℚ) ^ (e₁ * k) < m₁ ^ k * (10 : ℚ) ^ (e₁ * k) :=
    mul_lt_mul_of_pos_right h2 (by positivity)
  have hfin : (m₂ * (10 : ℚ) ^ s) * (10 : ℚ) ^ (e₁ * k) = m₂ * (10 : ℚ) ^ e₂ := by
    rw [he, pow_add]
    ring
  exact hfin ▸ hmul.trans hp

private lemma qmul_norm_gt {a b c m₁ m₂ : ℚ} {e₁ e₂ e₃ : ℕ} (s : ℕ)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (h1 : m₁ * (10 : ℚ) ^ e₁ < a) (h2 : m₂ * (10 : ℚ) ^ e₂ < b)
    (h3 : c * (10 : ℚ) ^ s < m₁ * m₂) (he : e₃ = e₁ + e₂ + s) :
    c * (10 : ℚ) ^ e₃ < a * b := by
  have hm1_pos : 0 ≤ m₁ * (10 : ℚ) ^ e₁ := by positivity
  have hm2_pos : 0 ≤ m₂ * (10 : ℚ) ^ e₂ := by positivity
  have hmul : (m₁ * (10 : ℚ) ^ e₁) * (m₂ * (10 : ℚ) ^ e₂) < a * b :=
    mul_lt_mul' h1.le h2 hm2_pos (lt_of_le_of_lt hm1_pos h1)
  have heq : (m₁ * (10 : ℚ) ^ e₁) * (m₂ * (10 : ℚ) ^ e₂) =
      (m₁ * m₂) * (10 : ℚ) ^ (e₁ + e₂) := by
    rw [pow_add]; ring
  have h6 : (c * (10 : ℚ) ^ s) * (10 : ℚ) ^ (e₁ + e₂) <
      (m₁ * m₂) * (10 : ℚ) ^ (e₁ + e₂) :=
    mul_lt_mul_of_pos_right h3 (by positivity)
  have hpow : (c * (10 : ℚ) ^ s) * (10 : ℚ) ^ (e₁ + e₂) = c * (10 : ℚ) ^ e₃ := by
    rw [he, pow_add]; ring
  exact (hpow ▸ h6).trans (heq ▸ hmul)

private lemma qmul_norm_lt {a b c m₁ m₂ : ℚ} {e₁ e₂ e₃ : ℕ} (s : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a < m₁ * (10 : ℚ) ^ e₁) (h2 : b < m₂ * (10 : ℚ) ^ e₂)
    (h3 : m₁ * m₂ < c * (10 : ℚ) ^ s) (he : e₃ = e₁ + e₂ + s) :
    a * b < c * (10 : ℚ) ^ e₃ := by
  have hmul : a * b < (m₁ * (10 : ℚ) ^ e₁) * (m₂ * (10 : ℚ) ^ e₂) :=
    mul_lt_mul' h1.le h2 hb (lt_of_le_of_lt ha h1)
  have heq : (m₁ * (10 : ℚ) ^ e₁) * (m₂ * (10 : ℚ) ^ e₂) =
      (m₁ * m₂) * (10 : ℚ) ^ (e₁ + e₂) := by
    rw [pow_add]; ring
  have h4' : (m₁ * m₂) * (10 : ℚ) ^ (e₁ + e₂) < (c * (10 : ℚ) ^ s) * (10 : ℚ) ^ (e₁ + e₂) :=
    mul_lt_mul_of_pos_right h3 (by positivity)
  have hpow : (c * (10 : ℚ) ^ s) * (10 : ℚ) ^ (e₁ + e₂) = c * (10 : ℚ) ^ e₃ := by
    rw [he, pow_add]; ring
  rw [hpow] at h4'
  exact hmul.trans (heq ▸ h4')

private lemma rpow_root_lt_of_pow_lt {a b d p q A B : ℕ}
    (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) (hm : a = d * p) (hn : b = d * q)
    (hpow : A ^ q < B ^ p) :
    (A : ℝ) ^ (1 / (a : ℝ)) < (B : ℝ) ^ (1 / (b : ℝ)) := by
  have hpowR : ((A : ℝ) ^ q) < ((B : ℝ) ^ p) := by exact_mod_cast hpow
  have hexp_pos : (0 : ℝ) < 1 / ((d * p * q : ℕ) : ℝ) := by
    have : 0 < d * p * q := mul_pos (mul_pos hd hp) hq
    positivity
  have hrpow := Real.rpow_lt_rpow (by positivity) hpowR hexp_pos
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  have lhs_eq : ((A : ℝ) ^ q) ^ (1 / ((d * p * q : ℕ) : ℝ)) = (A : ℝ) ^ (1 / (a : ℝ)) := by
    rw [← Real.rpow_natCast (A : ℝ) q, ← Real.rpow_mul (Nat.cast_nonneg _), hm]
    congr 1
    push_cast
    field_simp [hd_ne, hp_ne, hq_ne]
  have rhs_eq : ((B : ℝ) ^ p) ^ (1 / ((d * p * q : ℕ) : ℝ)) = (B : ℝ) ^ (1 / (b : ℝ)) := by
    rw [← Real.rpow_natCast (B : ℝ) p, ← Real.rpow_mul (Nat.cast_nonneg _), hn]
    congr 1
    push_cast
    field_simp [hd_ne, hp_ne, hq_ne]
  rwa [lhs_eq, rhs_eq] at hrpow

end CardinalityAndHelpers

section Section2Bounds

/-- Existence of the three computer-discovered admissible sets (`computer caps`): `I(11, 7)`,
`I(11, 6)`, and `I(10, 6)`. -/
theorem lemma_computer_caps :
    (∃ S : Finset (Fin 11 → Fin 3), Finset.IsConstWeightAdmissible 11 7 S) ∧
    (∃ S : Finset (Fin 11 → Fin 3), Finset.IsConstWeightAdmissible 11 6 S) ∧
    (∃ S : Finset (Fin 10 → Fin 3), Finset.IsConstWeightAdmissible 10 6 S) :=
  ⟨exists_constWeightAdmissible_11_7,
   exists_constWeightAdmissible_11_6,
   exists_constWeightAdmissible_10_6⟩

/-- Exact cardinality of the 396-dimensional cap set in `thm:396`. -/
def card396 : ℕ :=
  Nat.choose 11 7 * 6 ^ 4 * 12 ^ 4 * 112 ^ 62

theorem card396_def :
    card396 = Nat.choose 11 7 * 6 ^ 4 * 12 ^ 4 * 112 ^ 62 := by
  unfold card396; rfl

/-- Exact cardinality of the 420-dimensional cap set built from `Ĩ(7, 6)` and `I(10, 6)`
(`otherbounds`). -/
def card420 : ℕ :=
  Nat.choose 10 6 * 7 ^ 4 * 12 ^ 4 * 112 ^ 66

theorem card420_def :
    card420 = Nat.choose 10 6 * 7 ^ 4 * 12 ^ 4 * 112 ^ 66 := by
  unfold card420; rfl

/-- Exact cardinality of the 462-dimensional cap set built from `Ĩ(7, 6)` and `I(11, 6)`
(`otherbounds`). -/
def card462 : ℕ :=
  Nat.choose 11 6 * 7 ^ 5 * 12 ^ 5 * 112 ^ 72

theorem card462_def :
    card462 = Nat.choose 11 6 * 7 ^ 5 * 12 ^ 5 * 112 ^ 72 := by
  unfold card462; rfl

/-- Exact cardinality of Edel's 480-dimensional cap-set construction using `Ĩ(8, 7)` and `I(10, 5)`
(`otherbounds`). -/
def cardEdel480 : ℕ :=
  Nat.choose 10 5 * 8 ^ 5 * 12 ^ 5 * 112 ^ 75

theorem cardEdel480_def :
    cardEdel480 = Nat.choose 10 5 * 8 ^ 5 * 12 ^ 5 * 112 ^ 75 := by
  unfold cardEdel480; rfl

private lemma card396_factor_alg (x : ℚ) :
    (330 : ℚ) * 6 ^ 4 * 12 ^ 4 * x ^ 62 = (330 * 6 ^ 4 * 12 ^ 4 * x ^ 2) * (x ^ 10) ^ 6 := by
  ring

private lemma card396_pos : 0 < card396 := by
  rw [card396_def]
  exact mul_pos (mul_pos (mul_pos (Nat.choose_pos (by omega)) (by norm_num)) (by norm_num))
    (pow_pos (by norm_num) 62)

private lemma card396_bounds :
    (998530471 / 100000000 : ℚ) * (10 : ℚ) ^ 136 < (card396 : ℚ) ∧
    (card396 : ℚ) < (998530501 / 100000000 : ℚ) * (10 : ℚ) ^ 136 := by
  have hc_choose : Nat.choose 11 7 = 330 := by decide
  have hcard_eq : (card396 : ℚ) =
      ((330 * 6 ^ 4 * 12 ^ 4 * 112 ^ 2 : ℚ)) * ((112 : ℚ) ^ 10) ^ 6 := by
    rw [card396_def, hc_choose]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (62 : ℕ) = 2 + 10 * 6 from rfl, pow_add, pow_mul]
    simp only [mul_assoc]
  have hc_lo : (1738201 / 1562500 : ℚ) * (10 : ℚ) ^ 14 <
      (330 * 6 ^ 4 * 12 ^ 4 * 112 ^ 2 : ℚ) := by norm_num
  have hc_hi : (330 * 6 ^ 4 * 12 ^ 4 * 112 ^ 2 : ℚ) <
      (22248973 / 20000000 : ℚ) * (10 : ℚ) ^ 14 := by norm_num
  have hb1_lo : (15529241 / 5000000 : ℚ) * (10 : ℚ) ^ 20 < (112 : ℚ) ^ 10 := by norm_num
  have hb1_hi : (112 : ℚ) ^ 10 < (310584821 / 100000000 : ℚ) * (10 : ℚ) ^ 20 := by norm_num
  have hb2_lo : (897596919 / 100000000 : ℚ) * (10 : ℚ) ^ 122 < ((112 : ℚ) ^ 10) ^ 6 :=
    qpow_norm_gt 2 6 (by omega) (by norm_num) hb1_lo (by norm_num) rfl
  have hb2_hi : ((112 : ℚ) ^ 10) ^ 6 < (897596937 / 100000000 : ℚ) * (10 : ℚ) ^ 122 :=
    qpow_norm_lt 2 6 (by omega) (by positivity) hb1_hi (by norm_num) rfl
  rw [hcard_eq]
  refine ⟨?_, ?_⟩
  · exact qmul_norm_gt 0 (by norm_num) (by norm_num) hc_lo hb2_lo (by norm_num) rfl
  · exact qmul_norm_lt 0 (by positivity) (by positivity) hc_hi hb2_hi (by norm_num) rfl

private lemma card420_lo :
    (185236227 / 100000000 : ℚ) * (10 : ℚ) ^ 145 < (card420 : ℚ) := by
  have hc_choose : Nat.choose 10 6 = 210 := by decide
  have hcard_eq : (card420 : ℚ) =
      ((210 * 7 ^ 4 * 12 ^ 4 : ℚ)) * ((112 : ℚ) ^ 11) ^ 6 := by
    rw [card420_def, hc_choose]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (66 : ℕ) = 11 * 6 from rfl, pow_mul]
  have hc_lo : (20910597 / 20000000 : ℚ) * (10 : ℚ) ^ 10 <
      (210 * 7 ^ 4 * 12 ^ 4 : ℚ) := by norm_num
  have hb1_lo : (347854999 / 100000000 : ℚ) * (10 : ℚ) ^ 22 < (112 : ℚ) ^ 11 := by norm_num
  have hb2_lo : (177169717 / 100000000 : ℚ) * (10 : ℚ) ^ 135 < ((112 : ℚ) ^ 11) ^ 6 :=
    qpow_norm_gt 3 6 (by omega) (by norm_num) hb1_lo (by norm_num) rfl
  rw [hcard_eq]
  exact qmul_norm_gt 0 (by norm_num) (by norm_num) hc_lo hb2_lo (by norm_num) rfl

private lemma card462_lo :
    (675672163 / 100000000 : ℚ) * (10 : ℚ) ^ 159 < (card462 : ℚ) := by
  have hc_choose : Nat.choose 11 6 = 462 := by decide
  have hcard_eq : (card462 : ℚ) =
      ((462 * 7 ^ 5 * 12 ^ 5 * 112 ^ 2 : ℚ)) * ((112 : ℚ) ^ 10) ^ 7 := by
    rw [card462_def, hc_choose]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (72 : ℕ) = 2 + 10 * 7 from rfl, pow_add, pow_mul]
    simp only [mul_assoc]
  have hc_lo : (242367537 / 100000000 : ℚ) * (10 : ℚ) ^ 16 <
      (462 * 7 ^ 5 * 12 ^ 5 * 112 ^ 2 : ℚ) := by norm_num
  have hb1_lo : (15529241 / 5000000 : ℚ) * (10 : ℚ) ^ 20 < (112 : ℚ) ^ 10 := by norm_num
  have hb2_lo : (278779977 / 100000000 : ℚ) * (10 : ℚ) ^ 143 < ((112 : ℚ) ^ 10) ^ 7 :=
    qpow_norm_gt 3 7 (by omega) (by norm_num) hb1_lo (by norm_num) rfl
  rw [hcard_eq]
  exact qmul_norm_gt 0 (by norm_num) (by norm_num) hc_lo hb2_lo (by norm_num) rfl

/-- Theorem `thm:396`: there exists a cap set `A ⊆ Fin 396 → ZMod 3` of size
`Nat.choose 11 7 * 6 ^ 4 * 12 ^ 4 * 112 ^ 62`. -/
theorem theorem_396 :
    ∃ A : Finset (Fin 396 → ZMod 3),
      A.IsCapSet ∧ A.card = Nat.choose 11 7 * 6 ^ 4 * 12 ^ 4 * 112 ^ 62 := by
  obtain ⟨A, hA, hcard⟩ :=
    capSet_of_pred_ext_and_constWeight (by omega : 2 ≤ 6) isConstWeightAdmissible_setI11_7
  refine ⟨A, hA, ?_⟩
  rw [hcard, show 11 - 7 = 4 from rfl, show (6 - 1) * 4 + 6 * 7 = 62 from rfl, mul_pow,
    ← mul_assoc]

private lemma rate_396_gt :
    ((22179815 / 10000000 : ℚ) ^ 396) < (card396 : ℚ) := by
  have h1 : ((22179815 / 10000000 : ℚ) * (10 : ℚ) ^ 0) ^ 11 <
      (639053347 / 100000000 : ℚ) * (10 : ℚ) ^ 3 := by norm_num
  have h1' : (22179815 / 10000000 : ℚ) ^ 11 < (639053347 / 100000000 : ℚ) * (10 : ℚ) ^ 3 := by
    simpa using h1
  have h2 : ((22179815 / 10000000 : ℚ) ^ 11) ^ 6 <
      (68111851 / 10000000 : ℚ) * (10 : ℚ) ^ 22 :=
    qpow_norm_lt 4 6 (by omega) (by positivity) h1' (by norm_num) rfl
  have h3 : (((22179815 / 10000000 : ℚ) ^ 11) ^ 6) ^ 6 <
      (499236237 / 50000000 : ℚ) * (10 : ℚ) ^ 136 :=
    qpow_norm_lt 4 6 (by omega) (by positivity) h2 (by norm_num) rfl
  have heq : (((22179815 / 10000000 : ℚ) ^ 11) ^ 6) ^ 6 = (22179815 / 10000000 : ℚ) ^ 396 := by
    rw [← pow_mul, ← pow_mul, show 11 * 6 * 6 = 396 from rfl]
  have hcmp : (499236237 / 50000000 : ℚ) * (10 : ℚ) ^ 136 <
      (998530471 / 100000000 : ℚ) * (10 : ℚ) ^ 136 :=
    mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 136)
  exact ((heq ▸ h3).trans hcmp).trans card396_bounds.1

private lemma pow_2217981_lt_card396 : (2.217981 : ℝ) ^ 396 < (card396 : ℝ) := by
  have h1 : (2217981 / 1000000 : ℚ) ≤ (22179815 / 10000000 : ℚ) := by norm_num
  have hpow : (2217981 / 1000000 : ℚ) ^ 396 ≤ (22179815 / 10000000 : ℚ) ^ 396 :=
    pow_le_pow_left₀ (by norm_num) h1 396
  have hlt : (2217981 / 1000000 : ℚ) ^ 396 < (card396 : ℚ) := hpow.trans_lt rate_396_gt
  have hr : ((2217981 / 1000000 : ℚ) : ℝ) = (2.217981 : ℝ) := by norm_num
  have hR : ((2217981 / 1000000 : ℚ) : ℝ) ^ 396 < (card396 : ℝ) := by exact_mod_cast hlt
  exact hr ▸ hR

/-- Quantitative growth-rate bound for `thm:396` / Remark `otherbounds`:
`2.217981 < card396 ^ (1 / 396)`. -/
theorem root_396_gt : (2.217981 : ℝ) < (card396 : ℝ) ^ (1 / (396 : ℝ)) := by
  have hrpow := Real.rpow_lt_rpow (by positivity) pow_2217981_lt_card396
    (by positivity : (0 : ℝ) < 1 / (396 : ℝ))
  rw [← Real.rpow_natCast (2.217981 : ℝ) 396, ← Real.rpow_mul (by norm_num)] at hrpow
  have hmul : ((396 : ℕ) : ℝ) * (1 / (396 : ℝ)) = 1 := by norm_num
  rwa [hmul, Real.rpow_one] at hrpow

/-- Asymptotic lower bound from `thm:396`: for all sufficiently large `m`, there is a cap set in
`Fin m → ZMod 3` of size strictly exceeding `(2.217981 : ℝ) ^ m`. -/
theorem theorem_396_asymptotic :
    ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M, ∃ C : Finset (Fin m → ZMod 3),
      C.IsCapSet ∧ (2.217981 : ℝ) ^ m < (C.card : ℝ) := by
  obtain ⟨A, hA, hcard⟩ := theorem_396
  have hc_pos : (0 : ℝ) < (22179815 / 10000000 : ℝ) := by norm_num
  have hε_pos : (0 : ℝ) < (5 / 10000000 : ℝ) := by norm_num
  have hε_le : (5 / 10000000 : ℝ) ≤ (22179815 / 10000000 : ℝ) := by norm_num
  have hbound : ((22179815 / 10000000 : ℝ)) ^ 396 ≤ (A.card : ℝ) := by
    have hq : ((22179815 / 10000000 : ℚ) : ℝ) ^ 396 ≤ (card396 : ℝ) := by
      exact_mod_cast rate_396_gt.le
    have hq' : ((22179815 / 10000000 : ℚ) : ℝ) = (22179815 / 10000000 : ℝ) := by norm_num
    rw [hcard, ← card396_def]
    exact hq' ▸ hq
  obtain ⟨M, hM, hspec⟩ :=
    exists_capSet_asymptotic_lower_bound (by omega : 0 < 396) hc_pos hε_pos hε_le hA hbound
  have heq : (22179815 / 10000000 : ℝ) - (5 / 10000000 : ℝ) = (2.217981 : ℝ) := by norm_num
  refine ⟨M, hM, fun m hm ↦ ?_⟩
  obtain ⟨C, hC, hlt⟩ := hspec m hm
  exact ⟨C, hC, heq ▸ hlt⟩

/-- Root asymptotic bound from `thm:396`: `(2.217981 : ℝ) < (C.card : ℝ) ^ (1 / (m : ℝ))` for all
sufficiently large `m`. -/
theorem theorem_396_root_asymptotic :
    ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M, ∃ C : Finset (Fin m → ZMod 3),
      C.IsCapSet ∧ (2.217981 : ℝ) < (C.card : ℝ) ^ (1 / (m : ℝ)) := by
  obtain ⟨M, hM, hspec⟩ := theorem_396_asymptotic
  refine ⟨M, hM, fun m hm ↦ ?_⟩
  obtain ⟨C, hC, hlt⟩ := hspec m hm
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := lt_of_lt_of_le hM hm
    positivity
  have hrpow := Real.rpow_lt_rpow (by positivity) hlt (by positivity : (0 : ℝ) < 1 / (m : ℝ))
  rw [← Real.rpow_natCast (2.217981 : ℝ) m, ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hrpow
  exact ⟨C, hC, hrpow⟩

/-- Cap set in `Fin 420 → ZMod 3` built from `Ĩ(7, 6)` and `I(10, 6)` (`otherbounds`). -/
theorem exists_capSet_420 :
    ∃ A : Finset (Fin 420 → ZMod 3), A.IsCapSet ∧ A.card = card420 := by
  obtain ⟨A, hA, hcard⟩ :=
    capSet_of_pred_ext_and_constWeight (by omega : 2 ≤ 7) isConstWeightAdmissible_setI10_6
  refine ⟨A, hA, ?_⟩
  rw [hcard, card420_def, show 10 - 6 = 4 from rfl, show (7 - 1) * 4 + 7 * 6 = 66 from rfl,
    mul_pow, ← mul_assoc]

/-- Cap set in `Fin 462 → ZMod 3` built from `Ĩ(7, 6)` and `I(11, 6)` (`otherbounds`). -/
theorem exists_capSet_462 :
    ∃ A : Finset (Fin 462 → ZMod 3), A.IsCapSet ∧ A.card = card462 := by
  obtain ⟨A, hA, hcard⟩ :=
    capSet_of_pred_ext_and_constWeight (by omega : 2 ≤ 7) isConstWeightAdmissible_setI11_6
  refine ⟨A, hA, ?_⟩
  rw [hcard, card462_def, show 11 - 6 = 5 from rfl, show (7 - 1) * 5 + 7 * 6 = 72 from rfl,
    mul_pow, ← mul_assoc]

/-- Any `I(10, 5)` extended with `Ĩ(8, 7)` on `(capA0, capA1, capA2)` yields a cap set in
`Fin 480 → ZMod 3` of Edel's size `cardEdel480`. -/
theorem edel480_of_constWeightAdmissible_10_5 {T : Finset (Fin 10 → Fin 3)}
    (hT : Finset.IsConstWeightAdmissible 10 5 T) :
    ∃ A : Finset (Fin 480 → ZMod 3), A.IsCapSet ∧ A.card = cardEdel480 := by
  obtain ⟨A, hA, hcard⟩ :=
    capSet_of_pred_ext_and_constWeight (by omega : 2 ≤ 8) hT
  refine ⟨A, hA, ?_⟩
  rw [hcard, cardEdel480_def, show 10 - 5 = 5 from rfl, show (8 - 1) * 5 + 8 * 5 = 75 from rfl,
    mul_pow, ← mul_assoc]

private lemma edel480_vs_420_alg (x y : ℕ) :
    (252 * 8 ^ 5 * x ^ 5 * y ^ 75) ^ 7 = ((252 * 8 ^ 5) ^ 7 * x ^ 3) * (x ^ 32 * y ^ 525) ∧
    (210 * 7 ^ 4 * x ^ 4 * y ^ 66) ^ 8 = ((210 * 7 ^ 4) ^ 8 * y ^ 3) * (x ^ 32 * y ^ 525) := by
  constructor <;> ring

private lemma edel480_vs_462_alg (x y : ℚ) :
    (252 * 8 ^ 5 * x ^ 5 * y ^ 75) ^ 77 =
      ((252 * 8 ^ 5) ^ 77 * y ^ 15) * (x ^ 385 * y ^ 5760) ∧
    (462 * 7 ^ 5 * x ^ 5 * y ^ 72) ^ 80 =
      ((462 * 7 ^ 5) ^ 80 * x ^ 15) * (x ^ 385 * y ^ 5760) := by
  constructor <;> ring

private lemma c420_vs_396_alg (x y : ℚ) :
    (210 * 7 ^ 4 * x ^ 4 * y ^ 66) ^ 33 =
      ((210 * 7 ^ 4) ^ 33 * y ^ 8) * (x ^ 132 * y ^ 2170) ∧
    (330 * 6 ^ 4 * x ^ 4 * y ^ 62) ^ 35 =
      ((330 * 6 ^ 4) ^ 35 * x ^ 8) * (x ^ 132 * y ^ 2170) := by
  constructor <;> ring

private lemma c462_vs_396_alg (x y : ℕ) :
    (462 * 7 ^ 5 * x ^ 5 * y ^ 72) ^ 6 =
      ((462 * 7 ^ 5) ^ 6 * x ^ 2) * (x ^ 28 * y ^ 432) ∧
    (330 * 6 ^ 4 * x ^ 4 * y ^ 62) ^ 7 =
      ((330 * 6 ^ 4) ^ 7 * y ^ 2) * (x ^ 28 * y ^ 432) := by
  constructor <;> ring

/-- Remark `otherbounds`: both `I(10, 6)` (dimension `420`, rate `> 2.2175608`) and `I(11, 6)`
(dimension `462`, rate `> 2.217950`) strictly beat Edel's `480`-dimensional rate while remaining
strictly below the `396`-dimensional rate from `thm:396`. -/
theorem remark_otherbounds :
    (2.2175608 : ℝ) ^ 420 < (card420 : ℝ) ∧
    (2.217950 : ℝ) ^ 462 < (card462 : ℝ) ∧
    (cardEdel480 : ℝ) ^ (1 / (480 : ℝ)) < (card420 : ℝ) ^ (1 / (420 : ℝ)) ∧
    (cardEdel480 : ℝ) ^ (1 / (480 : ℝ)) < (card462 : ℝ) ^ (1 / (462 : ℝ)) ∧
    (card420 : ℝ) ^ (1 / (420 : ℝ)) < (card396 : ℝ) ^ (1 / (396 : ℝ)) ∧
    (card462 : ℝ) ^ (1 / (462 : ℝ)) < (card396 : ℝ) ^ (1 / (396 : ℝ)) := by
  have h420 : (2.2175608 : ℝ) ^ 420 < (card420 : ℝ) := by
    have h1 : (22175608 / 10000000 : ℚ) ^ 10 <
        (143788901 / 50000000 : ℚ) * (10 : ℚ) ^ 3 := by norm_num
    have h2 : ((22175608 / 10000000 : ℚ) ^ 10) ^ 7 <
        (162662529 / 100000000 : ℚ) * (10 : ℚ) ^ 24 :=
      qpow_norm_lt 3 7 (by omega) (by positivity) h1 (by norm_num) rfl
    have h3 : (((22175608 / 10000000 : ℚ) ^ 10) ^ 7) ^ 6 <
        (46308971 / 25000000 : ℚ) * (10 : ℚ) ^ 145 :=
      qpow_norm_lt 1 6 (by omega) (by positivity) h2 (by norm_num) rfl
    have heq : (((22175608 / 10000000 : ℚ) ^ 10) ^ 7) ^ 6 =
        (22175608 / 10000000 : ℚ) ^ 420 := by
      rw [← pow_mul, ← pow_mul, show 10 * 7 * 6 = 420 from rfl]
    have hcmp : (46308971 / 25000000 : ℚ) * (10 : ℚ) ^ 145 <
        (185236227 / 100000000 : ℚ) * (10 : ℚ) ^ 145 :=
      mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 145)
    have hq : (22175608 / 10000000 : ℚ) ^ 420 < (card420 : ℚ) :=
      ((heq ▸ h3).trans hcmp).trans card420_lo
    have hr : ((22175608 / 10000000 : ℚ) : ℝ) = (2.2175608 : ℝ) := by norm_num
    have hR : ((22175608 / 10000000 : ℚ) : ℝ) ^ 420 < (card420 : ℝ) := by exact_mod_cast hq
    exact hr ▸ hR
  have h462 : (2.217950 : ℝ) ^ 462 < (card462 : ℝ) := by
    have h1 : (2217950 / 1000000 : ℚ) ^ 11 <
        (638953519 / 100000000 : ℚ) * (10 : ℚ) ^ 3 := by norm_num
    have h2 : ((2217950 / 1000000 : ℚ) ^ 11) ^ 7 <
        (108698831 / 25000000 : ℚ) * (10 : ℚ) ^ 26 :=
      qpow_norm_lt 5 7 (by omega) (by positivity) h1 (by norm_num) rfl
    have h3 : (((2217950 / 1000000 : ℚ) ^ 11) ^ 7) ^ 6 <
        (675630411 / 100000000 : ℚ) * (10 : ℚ) ^ 159 :=
      qpow_norm_lt 3 6 (by omega) (by positivity) h2 (by norm_num) rfl
    have heq : (((2217950 / 1000000 : ℚ) ^ 11) ^ 7) ^ 6 =
        (2217950 / 1000000 : ℚ) ^ 462 := by
      rw [← pow_mul, ← pow_mul, show 11 * 7 * 6 = 462 from rfl]
    have hcmp : (675630411 / 100000000 : ℚ) * (10 : ℚ) ^ 159 <
        (675672163 / 100000000 : ℚ) * (10 : ℚ) ^ 159 :=
      mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 159)
    have hq : (2217950 / 1000000 : ℚ) ^ 462 < (card462 : ℚ) :=
      ((heq ▸ h3).trans hcmp).trans card462_lo
    have hr : ((2217950 / 1000000 : ℚ) : ℝ) = (2.217950 : ℝ) := by norm_num
    have hR : ((2217950 / 1000000 : ℚ) : ℝ) ^ 462 < (card462 : ℝ) := by exact_mod_cast hq
    exact hr ▸ hR
  have hc10_5 : Nat.choose 10 5 = 252 := by decide
  have hc10_6 : Nat.choose 10 6 = 210 := by decide
  have hc11_6 : Nat.choose 11 6 = 462 := by decide
  have hc11_7 : Nat.choose 11 7 = 330 := by decide
  refine ⟨h420, h462, ?_, ?_, ?_, ?_⟩
  · refine rpow_root_lt_of_pow_lt (d := 60) (p := 8) (q := 7) (by omega) (by omega) (by omega)
      rfl rfl ?_
    obtain ⟨hL, hR⟩ := edel480_vs_420_alg 12 112
    rw [cardEdel480_def, card420_def, hc10_5, hc10_6, hL, hR]
    have hcore : (252 * 8 ^ 5) ^ 7 * 12 ^ 3 < (210 * 7 ^ 4) ^ 8 * 112 ^ 3 := by norm_num
    exact mul_lt_mul_of_pos_right hcore
      (mul_pos (pow_pos (by norm_num) 32) (pow_pos (by norm_num) 525))
  · refine rpow_root_lt_of_pow_lt (d := 6) (p := 80) (q := 77) (by omega) (by omega) (by omega)
      rfl rfl ?_
    obtain ⟨hL, hR⟩ := edel480_vs_462_alg 12 112
    have hQ : (cardEdel480 : ℚ) ^ 77 < (card462 : ℚ) ^ 80 := by
      rw [cardEdel480_def, card462_def, hc10_5, hc11_6]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hL, hR]
      have hA0 : ((252 : ℚ) * 8 ^ 5) < (5161 / 625 : ℚ) * (10 : ℚ) ^ 6 := by norm_num
      have hA1 : ((252 : ℚ) * 8 ^ 5) ^ 7 < (26181 / 10000 : ℚ) * (10 : ℚ) ^ 48 :=
        qpow_norm_lt 6 7 (by omega) (by positivity) hA0 (by norm_num) rfl
      have hA2 : (((252 : ℚ) * 8 ^ 5) ^ 7) ^ 11 < (19807 / 5000 : ℚ) * (10 : ℚ) ^ 532 :=
        qpow_norm_lt 4 11 (by omega) (by positivity) hA1 (by norm_num) rfl
      have hA77 : ((252 : ℚ) * 8 ^ 5) ^ 77 < (19807 / 5000 : ℚ) * (10 : ℚ) ^ 532 := by
        rw [show (77 : ℕ) = 7 * 11 from rfl, pow_mul]
        exact hA2
      have h112_5 : (112 : ℚ) ^ 5 < (2203 / 1250 : ℚ) * (10 : ℚ) ^ 10 := by norm_num
      have h112_15 : ((112 : ℚ) ^ 5) ^ 3 < (27371 / 5000 : ℚ) * (10 : ℚ) ^ 30 :=
        qpow_norm_lt 0 3 (by omega) (by positivity) h112_5 (by norm_num) rfl
      have h112_15' : (112 : ℚ) ^ 15 < (27371 / 5000 : ℚ) * (10 : ℚ) ^ 30 := by
        rw [show (15 : ℕ) = 5 * 3 from rfl, pow_mul]
        exact h112_15
      have hLHS : ((252 : ℚ) * 8 ^ 5) ^ 77 * (112 : ℚ) ^ 15 <
          (220 : ℚ) * (10 : ℚ) ^ 562 :=
        qmul_norm_lt 0 (by positivity) (by positivity) hA77 h112_15' (by norm_num) rfl
      have hB0 : (4853 / 625 : ℚ) * (10 : ℚ) ^ 6 < ((462 : ℚ) * 7 ^ 5) := by norm_num
      have hB1 : (6607 / 5000 : ℚ) * (10 : ℚ) ^ 55 < ((462 : ℚ) * 7 ^ 5) ^ 8 :=
        qpow_norm_gt 7 8 (by omega) (by norm_num) hB0 (by norm_num) rfl
      have hB2 : (1623 / 1000 : ℚ) * (10 : ℚ) ^ 551 < (((462 : ℚ) * 7 ^ 5) ^ 8) ^ 10 :=
        qpow_norm_gt 1 10 (by omega) (by norm_num) hB1 (by norm_num) rfl
      have hB80 : (1623 / 1000 : ℚ) * (10 : ℚ) ^ 551 < ((462 : ℚ) * 7 ^ 5) ^ 80 := by
        rw [show (80 : ℕ) = 8 * 10 from rfl, pow_mul]
        exact hB2
      have h12_5 : (24883 / 10000 : ℚ) * (10 : ℚ) ^ 5 < (12 : ℚ) ^ 5 := by norm_num
      have h12_15 : (7703 / 5000 : ℚ) * (10 : ℚ) ^ 16 < ((12 : ℚ) ^ 5) ^ 3 :=
        qpow_norm_gt 1 3 (by omega) (by norm_num) h12_5 (by norm_num) rfl
      have h12_15' : (7703 / 5000 : ℚ) * (10 : ℚ) ^ 16 < (12 : ℚ) ^ 15 := by
        rw [show (15 : ℕ) = 5 * 3 from rfl, pow_mul]
        exact h12_15
      have hRHS : (2 : ℚ) * (10 : ℚ) ^ 567 <
          ((462 : ℚ) * 7 ^ 5) ^ 80 * (12 : ℚ) ^ 15 :=
        qmul_norm_gt 0 (by norm_num) (by norm_num) hB80 h12_15' (by norm_num) rfl
      have hgap : (220 : ℚ) * (10 : ℚ) ^ 562 < (2 : ℚ) * (10 : ℚ) ^ 567 := by
        rw [show (567 : ℕ) = 5 + 562 from rfl, pow_add, ← mul_assoc]
        exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 562)
      have hcore := (hLHS.trans hgap).trans hRHS
      exact mul_lt_mul_of_pos_right hcore
        (mul_pos (pow_pos (by norm_num) 385) (pow_pos (by norm_num) 5760))
    exact_mod_cast hQ
  · refine rpow_root_lt_of_pow_lt (d := 12) (p := 35) (q := 33) (by omega) (by omega) (by omega)
      rfl rfl ?_
    obtain ⟨hL, hR⟩ := c420_vs_396_alg 12 112
    have hQ : (card420 : ℚ) ^ 33 < (card396 : ℚ) ^ 35 := by
      rw [card420_def, card396_def, hc10_6, hc11_7]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hL, hR]
      have hA0 : ((210 : ℚ) * 7 ^ 4) < (25211 / 5000 : ℚ) * (10 : ℚ) ^ 5 := by norm_num
      have hA1 : ((210 : ℚ) * 7 ^ 4) ^ 3 < (641 / 500 : ℚ) * (10 : ℚ) ^ 17 :=
        qpow_norm_lt 2 3 (by omega) (by positivity) hA0 (by norm_num) rfl
      have hA2 : (((210 : ℚ) * 7 ^ 4) ^ 3) ^ 11 < (7687 / 5000 : ℚ) * (10 : ℚ) ^ 188 :=
        qpow_norm_lt 1 11 (by omega) (by positivity) hA1 (by norm_num) rfl
      have hA33 : ((210 : ℚ) * 7 ^ 4) ^ 33 < (7687 / 5000 : ℚ) * (10 : ℚ) ^ 188 := by
        rw [show (33 : ℕ) = 3 * 11 from rfl, pow_mul]
        exact hA2
      have h112_8 : (112 : ℚ) ^ 8 < (619 / 250 : ℚ) * (10 : ℚ) ^ 16 := by norm_num
      have hLHS : ((210 : ℚ) * 7 ^ 4) ^ 33 * (112 : ℚ) ^ 8 <
          (4 : ℚ) * (10 : ℚ) ^ 204 :=
        qmul_norm_lt 0 (by positivity) (by positivity) hA33 h112_8 (by norm_num) rfl
      have hB0 : (42767 / 10000 : ℚ) * (10 : ℚ) ^ 5 < ((330 : ℚ) * 6 ^ 4) := by norm_num
      have hB1 : (7153 / 5000 : ℚ) * (10 : ℚ) ^ 28 < ((330 : ℚ) * 6 ^ 4) ^ 5 :=
        qpow_norm_gt 3 5 (by omega) (by norm_num) hB0 (by norm_num) rfl
      have hB2 : (12263 / 10000 : ℚ) * (10 : ℚ) ^ 197 < (((330 : ℚ) * 6 ^ 4) ^ 5) ^ 7 :=
        qpow_norm_gt 1 7 (by omega) (by norm_num) hB1 (by norm_num) rfl
      have hB35 : (12263 / 10000 : ℚ) * (10 : ℚ) ^ 197 < ((330 : ℚ) * 6 ^ 4) ^ 35 := by
        rw [show (35 : ℕ) = 5 * 7 from rfl, pow_mul]
        exact hB2
      have h12_8 : (21499 / 5000 : ℚ) * (10 : ℚ) ^ 8 < (12 : ℚ) ^ 8 := by norm_num
      have hRHS : (5 : ℚ) * (10 : ℚ) ^ 205 < ((330 : ℚ) * 6 ^ 4) ^ 35 * (12 : ℚ) ^ 8 :=
        qmul_norm_gt 0 (by norm_num) (by norm_num) hB35 h12_8 (by norm_num) rfl
      have hgap : (4 : ℚ) * (10 : ℚ) ^ 204 < (5 : ℚ) * (10 : ℚ) ^ 205 := by
        rw [show (205 : ℕ) = 1 + 204 from rfl, pow_add, pow_one, ← mul_assoc]
        exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 204)
      have hcore := (hLHS.trans hgap).trans hRHS
      exact mul_lt_mul_of_pos_right hcore
        (mul_pos (pow_pos (by norm_num) 132) (pow_pos (by norm_num) 2170))
    exact_mod_cast hQ
  · refine rpow_root_lt_of_pow_lt (d := 66) (p := 7) (q := 6) (by omega) (by omega) (by omega)
      rfl rfl ?_
    obtain ⟨hL, hR⟩ := c462_vs_396_alg 12 112
    rw [card462_def, card396_def, hc11_6, hc11_7, hL, hR]
    have hcore : (462 * 7 ^ 5) ^ 6 * 12 ^ 2 < (330 * 6 ^ 4) ^ 7 * 112 ^ 2 := by norm_num
    exact mul_lt_mul_of_pos_right hcore
      (mul_pos (pow_pos (by norm_num) 28) (pow_pos (by norm_num) 432))

end Section2Bounds

section Section3Main

/-- Lemma L366: there exists an admissible set `T' ⊆ Fin 1562 → Fin 3` of cardinality
`142 * 37 * Nat.choose 11 7 ^ 141` in which every vector has weight `990`. -/
theorem lemma_T'_1562 :
    ∃ T' : Finset (Fin 1562 → Fin 3),
      T'.IsAdmissibleTernary ∧
      T'.card = 142 * 37 * Nat.choose 11 7 ^ 141 ∧
      (∀ t ∈ T', Finset.ternaryWeight t = 990) := by
  obtain ⟨T, hT⟩ := Finset.exists_constWeightRecAdmissible_pred (m := 142) (by omega : 2 ≤ 142)
  have hT_adm : Finset.IsConstWeightAdmissible 142 141 T := hT.isConstWeightAdmissible
  let T' : Finset (Fin 1562 → Fin 3) := metaCapProduct setS0 setI11_7 setS2 T
  refine ⟨T', isAdmissibleTernary_metaCapProduct isMetaExtendable_setS0_setI11_7 hT_adm.1, ?_, ?_⟩
  · have hcard := card_metaCapProduct_of_constWeight isMetaExtendable_setS0_setI11_7
      (isConstWeightAdmissible_setI11_7.2.1.trans isConstWeightAdmissible_setS2.2.1.symm) hT_adm
    change T'.card = Nat.choose 142 141 * setS0.card ^ (142 - 141) * setI11_7.card ^ 141 at hcard
    have hch : Nat.choose 142 141 = 142 := Nat.choose_succ_self_right 141
    rw [hcard, hch, card_setS0, isConstWeightAdmissible_setI11_7.2.1]
    ring
  · intro t ht
    have hwt := ternaryWeight_mem_metaCapProduct (r := 142) (m := 11) (w₀ := 3) (w₁ := 7)
      (w := 141) ternaryWeight_setS0 isConstWeightAdmissible_setI11_7.2.2
      isConstWeightAdmissible_setS2.2.2 hT_adm.2.2 (x := t) ht
    rw [hwt]

/-- Exact cardinality of the `56232`-dimensional cap set in Theorem `main`. -/
def card56232 : ℕ :=
  Nat.choose 11 7 ^ 141 * 6 ^ 572 * 12 ^ 572 * 112 ^ 8800 * 37 * 142

theorem card56232_def :
    card56232 = Nat.choose 11 7 ^ 141 * 6 ^ 572 * 12 ^ 572 * 112 ^ 8800 * 37 * 142 := by
  unfold card56232; rfl

private lemma card56232_combine_alg (c a b d : ℕ) :
    (142 * 37 * c ^ 141) * (a * b * d ^ 5) ^ 572 * (d ^ 6) ^ 990 =
      c ^ 141 * a ^ 572 * b ^ 572 * d ^ 8800 * 37 * 142 := by
  ring

/-- First part of Theorem `main`: there exists a cap set in `Fin 56232 → ZMod 3` of size
`Nat.choose 11 7 ^ 141 * 6 ^ 572 * 12 ^ 572 * 112 ^ 8800 * 37 * 142`. -/
theorem exists_capSet_56232 :
    ∃ A : Finset (Fin 56232 → ZMod 3), A.IsCapSet ∧ A.card = card56232 := by
  obtain ⟨S, hS⟩ := Finset.exists_constWeightRecAdmissible_pred (m := 6) (by omega : 2 ≤ 6)
  let B : Finset (Fin (6 * 6) → ZMod 3) := Finset.extendedCapProduct capA0 capA1 capA2 S
  have hB_ext : Finset.IsExtendableCapTriple B (capA1.capPow 6) (capA2.capPow 6) :=
    Finset.isExtendableCapTriple_extendedCapProduct isExtendableCapTriple_design hS.1
  have hB_card : B.card = 6 * 12 * 112 ^ 5 := by
    rw [Finset.card_extendedCapProduct_of_isConstWeightAdmissible isExtendableCapTriple_design
      (card_capA1.trans card_capA2.symm) hS.isConstWeightAdmissible, card_capA0, card_capA1]
    have h6 : Nat.choose 6 (6 - 1) = 6 := by decide
    have h6' : 6 - (6 - 1) = 1 := by omega
    rw [h6, h6']
    ring
  have hpow_eq : (capA1.capPow 6).card = (capA2.capPow 6).card := by
    rw [Finset.card_capPow, Finset.card_capPow, card_capA1, card_capA2]
  obtain ⟨T', hT'_adm, hT'_card, hT'_wt⟩ := lemma_T'_1562
  let C₀ : Finset (Fin (1562 * (6 * 6)) → ZMod 3) :=
    Finset.extendedCapProduct B (capA1.capPow 6) (capA2.capPow 6) T'
  refine ⟨C₀, Finset.isCapSet_extendedCapProduct hB_ext hT'_adm, ?_⟩
  have hC_card := card_extendedCapProduct_of_constWeight hB_ext hpow_eq hT'_adm hT'_wt
  change C₀.card = T'.card * B.card ^ (1562 - 990) * (capA1.capPow 6).card ^ 990 at hC_card
  rw [show 1562 - 990 = 572 from rfl] at hC_card
  rw [hC_card, hT'_card, hB_card, Finset.card_capPow, card_capA1, card56232_def]
  exact card56232_combine_alg (Nat.choose 11 7) 6 12 112

private lemma card56232_ratio_alg (a b c d : ℕ) :
    (c ^ 141 * a ^ 572 * b ^ 572 * d ^ 8800 * 37 * 142) * (c * d ^ 4) =
      (c * a ^ 4 * b ^ 4 * d ^ 62) ^ 142 * (37 * 142 * a ^ 4 * b ^ 4) := by
  ring

private lemma card56232_ratio_nat :
    card56232 * (330 * 112 ^ 4) =
      card396 ^ 142 * (37 * 142 * 6 ^ 4 * 12 ^ 4) := by
  have hc : Nat.choose 11 7 = 330 := by decide
  rw [card56232_def, card396_def, hc]
  exact card56232_ratio_alg 6 12 330 112

private lemma card56232_ratio_id :
    (card56232 : ℚ) * ((330 : ℚ) * 112 ^ 4) =
      (card396 : ℚ) ^ 142 * ((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) := by
  have h := congrArg (Nat.cast (R := ℚ)) card56232_ratio_nat
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

private lemma rate_56232_gt :
    ((22180211 / 10000000 : ℚ) ^ 56232) < (card56232 : ℚ) := by
  have h1 : (22180211 / 10000000 : ℚ) ^ 11 <
      (127835773 / 20000000 : ℚ) * (10 : ℚ) ^ 3 := by norm_num
  have h2 : ((22180211 / 10000000 : ℚ) ^ 11) ^ 6 <
      (136384317 / 20000000 : ℚ) * (10 : ℚ) ^ 22 :=
    qpow_norm_lt 4 6 (by omega) (by positivity) h1 (by norm_num) rfl
  have h3 : (((22180211 / 10000000 : ℚ) ^ 11) ^ 6) ^ 6 <
      (20111137 / 20000000 : ℚ) * (10 : ℚ) ^ 137 :=
    qpow_norm_lt 5 6 (by omega) (by positivity) h2 (by norm_num) rfl
  have h396_norm : (22180211 / 10000000 : ℚ) ^ 396 <
      (20111137 / 2000000 : ℚ) * (10 : ℚ) ^ 136 := by
    rw [show (396 : ℕ) = 11 * 6 * 6 from rfl, pow_mul, pow_mul]
    calc (((22180211 / 10000000 : ℚ) ^ 11) ^ 6) ^ 6
        < (20111137 / 20000000 : ℚ) * (10 : ℚ) ^ 137 := h3
      _ = (20111137 / 2000000 : ℚ) * (10 : ℚ) ^ 136 := by
          rw [show (137 : ℕ) = 1 + 136 from rfl, pow_add, pow_one, ← mul_assoc]
          exact congrArg (· * (10 : ℚ) ^ 136) (by norm_num)
  have hcmp : (20111137 / 2000000 : ℚ) * (10 : ℚ) ^ 136 <
      ((998530471 / 100000000 : ℚ) * (10 : ℚ) ^ 136) * (20141 / 20000 : ℚ) := by
    have hcoeff : (20111137 / 2000000 : ℚ) <
        (998530471 / 100000000 : ℚ) * (20141 / 20000 : ℚ) := by norm_num
    calc (20111137 / 2000000 : ℚ) * (10 : ℚ) ^ 136
        < ((998530471 / 100000000 : ℚ) * (20141 / 20000 : ℚ)) * (10 : ℚ) ^ 136 :=
          mul_lt_mul_of_pos_right hcoeff (pow_pos (by norm_num) 136)
      _ = ((998530471 / 100000000 : ℚ) * (10 : ℚ) ^ 136) * (20141 / 20000 : ℚ) := by
          rw [mul_right_comm]
  have h396 : (22180211 / 10000000 : ℚ) ^ 396 < (card396 : ℚ) * (20141 / 20000 : ℚ) := by
    calc (22180211 / 10000000 : ℚ) ^ 396
        < (20111137 / 2000000 : ℚ) * (10 : ℚ) ^ 136 := h396_norm
      _ < ((998530471 / 100000000 : ℚ) * (10 : ℚ) ^ 136) * (20141 / 20000 : ℚ) := hcmp
      _ < (card396 : ℚ) * (20141 / 20000 : ℚ) :=
          mul_lt_mul_of_pos_right card396_bounds.1 (by norm_num)
  have hr2 : (20141 / 20000 : ℚ) ^ 2 < 101414971 / 100000000 := by norm_num
  have hr14 : ((20141 / 20000 : ℚ) ^ 2) ^ 7 < 13791913 / 12500000 := by
    exact (pow_lt_pow_left₀ hr2 (by positivity) (by omega : 7 ≠ 0)).trans (by norm_num)
  have hr140 : (((20141 / 20000 : ℚ) ^ 2) ^ 7) ^ 10 < 66847469 / 25000000 := by
    exact (pow_lt_pow_left₀ hr14 (by positivity) (by omega : 10 ≠ 0)).trans (by norm_num)
  have hr142 : (20141 / 20000 : ℚ) ^ 142 <
      ((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4) := by
    rw [show (142 : ℕ) = 2 * 7 * 10 + 2 from rfl, pow_add, pow_mul, pow_mul]
    have hmul := mul_lt_mul'' hr140 hr2 (by positivity) (by positivity)
    have hR : (66847469 / 25000000 : ℚ) * (101414971 / 100000000 : ℚ) <
        ((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4) := by norm_num
    exact hmul.trans hR
  have h142 : ((22180211 / 10000000 : ℚ) ^ 396) ^ 142 <
      ((card396 : ℚ) * (20141 / 20000 : ℚ)) ^ 142 :=
    pow_lt_pow_left₀ h396 (pow_nonneg (by norm_num) 396) (by omega)
  rw [show (56232 : ℕ) = 396 * 142 from rfl, pow_mul]
  have hcard396_pos : (0 : ℚ) < (card396 : ℚ) := by exact_mod_cast card396_pos
  have hr_rhs : ((card396 : ℚ) * (20141 / 20000 : ℚ)) ^ 142 <
      (card396 : ℚ) ^ 142 * (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4)) := by
    rw [mul_pow]
    exact mul_lt_mul_of_pos_left hr142 (pow_pos hcard396_pos 142)
  have hlt := h142.trans hr_rhs
  have hden : (0 : ℚ) < 330 * 112 ^ 4 := by norm_num
  rw [← mul_div_assoc, lt_div_iff₀ hden, ← card56232_ratio_id, mul_lt_mul_iff_left₀ hden] at hlt
  exact hlt

private lemma pow_2218021_lt_card56232 : (2.218021 : ℝ) ^ 56232 < (card56232 : ℝ) := by
  have h1 : (2218021 / 1000000 : ℚ) ≤ (22180211 / 10000000 : ℚ) := by norm_num
  have hpow : (2218021 / 1000000 : ℚ) ^ 56232 ≤ (22180211 / 10000000 : ℚ) ^ 56232 :=
    pow_le_pow_left₀ (by norm_num) h1 56232
  have hlt : (2218021 / 1000000 : ℚ) ^ 56232 < (card56232 : ℚ) := hpow.trans_lt rate_56232_gt
  have hr : ((2218021 / 1000000 : ℚ) : ℝ) = (2.218021 : ℝ) := by norm_num
  have hR : ((2218021 / 1000000 : ℚ) : ℝ) ^ 56232 < (card56232 : ℝ) := by exact_mod_cast hlt
  exact hr ▸ hR

/-- Exact growth-rate inequality for Theorem `main`: `2.218021 < card56232 ^ (1 / 56232)`. -/
theorem root_56232_gt : (2.218021 : ℝ) < (card56232 : ℝ) ^ (1 / (56232 : ℝ)) := by
  have hrpow := Real.rpow_lt_rpow (by positivity) pow_2218021_lt_card56232
    (by positivity : (0 : ℝ) < 1 / (56232 : ℝ))
  rw [← Real.rpow_natCast (2.218021 : ℝ) 56232, ← Real.rpow_mul (by norm_num)] at hrpow
  have hmul : ((56232 : ℕ) : ℝ) * (1 / (56232 : ℝ)) = 1 := by norm_num
  rwa [hmul, Real.rpow_one] at hrpow

/-- **Theorem `main`**: there is a cap set in `Fin 56232 → ZMod 3` of size
`Nat.choose 11 7 ^ 141 * 6 ^ 572 * 12 ^ 572 * 112 ^ 8800 * 37 * 142`, and hence for all
sufficiently large `n`, there is a cap set `A ⊆ Fin n → ZMod 3` of size `> (2.218021 : ℝ) ^ n`. -/
theorem theorem_main :
    (∃ A : Finset (Fin 56232 → ZMod 3),
      A.IsCapSet ∧
      A.card = Nat.choose 11 7 ^ 141 * 6 ^ 572 * 12 ^ 572 * 112 ^ 8800 * 37 * 142) ∧
    (∃ M : ℕ, 0 < M ∧ ∀ n ≥ M, ∃ A : Finset (Fin n → ZMod 3),
      A.IsCapSet ∧ (2.218021 : ℝ) ^ n < (A.card : ℝ)) := by
  obtain ⟨A₀, hA₀, hcard₀⟩ := exists_capSet_56232
  refine ⟨⟨A₀, hA₀, hcard₀.trans card56232_def⟩, ?_⟩
  have hc_pos : (0 : ℝ) < (22180211 / 10000000 : ℝ) := by norm_num
  have hε_pos : (0 : ℝ) < (1 / 10000000 : ℝ) := by norm_num
  have hε_le : (1 / 10000000 : ℝ) ≤ (22180211 / 10000000 : ℝ) := by norm_num
  have hbound : ((22180211 / 10000000 : ℝ)) ^ 56232 ≤ (A₀.card : ℝ) := by
    have hq : ((22180211 / 10000000 : ℚ) : ℝ) ^ 56232 ≤ (card56232 : ℝ) := by
      exact_mod_cast rate_56232_gt.le
    have hr : ((22180211 / 10000000 : ℚ) : ℝ) = (22180211 / 10000000 : ℝ) := by norm_num
    rw [hcard₀]
    exact hr ▸ hq
  obtain ⟨M, hM, hspec⟩ :=
    exists_capSet_asymptotic_lower_bound (by omega : 0 < 56232) hc_pos hε_pos hε_le hA₀ hbound
  have heq : (22180211 / 10000000 : ℝ) - (1 / 10000000 : ℝ) = (2.218021 : ℝ) := by norm_num
  refine ⟨M, hM, fun n hn ↦ ?_⟩
  obtain ⟨C, hC, hlt⟩ := hspec n hn
  exact ⟨C, hC, heq ▸ hlt⟩

/-- Root asymptotic version of Theorem `main`: `(2.218021 : ℝ) < (A.card : ℝ) ^ (1 / (n : ℝ))`
for all sufficiently large `n`. -/
theorem theorem_main_root :
    ∃ M : ℕ, 0 < M ∧ ∀ n ≥ M, ∃ A : Finset (Fin n → ZMod 3),
      A.IsCapSet ∧ (2.218021 : ℝ) < (A.card : ℝ) ^ (1 / (n : ℝ)) := by
  obtain ⟨_, M, hM, hspec⟩ := theorem_main
  refine ⟨M, hM, fun n hn ↦ ?_⟩
  obtain ⟨A, hA, hlt⟩ := hspec n hn
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le hM hn
    positivity
  have hrpow := Real.rpow_lt_rpow (by positivity) hlt (by positivity : (0 : ℝ) < 1 / (n : ℝ))
  rw [← Real.rpow_natCast (2.218021 : ℝ) n, ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hrpow
  exact ⟨A, hA, hrpow⟩

/-- Strict improvement of Theorem `main` over `thm:396` (Remark L381):
`card396 ^ (1 / 396) < card56232 ^ (1 / 56232)`. -/
theorem cap56232_beats_cap396 :
    (card396 : ℝ) ^ (1 / (396 : ℝ)) < (card56232 : ℝ) ^ (1 / (56232 : ℝ)) := by
  refine rpow_root_lt_of_pow_lt (d := 396) (p := 1) (q := 142) (by omega) (by omega) (by omega)
    rfl rfl ?_
  rw [pow_one]
  have hQ : (card396 : ℚ) ^ 142 < (card56232 : ℚ) := by
    have hlt : (330 : ℚ) * 112 ^ 4 < 37 * 142 * 6 ^ 4 * 12 ^ 4 := by norm_num
    have hcard396_pos : (0 : ℚ) < (card396 : ℚ) ^ 142 :=
      pow_pos (by exact_mod_cast card396_pos) 142
    have hmul : (card396 : ℚ) ^ 142 * (330 * 112 ^ 4) <
        (card396 : ℚ) ^ 142 * (37 * 142 * 6 ^ 4 * 12 ^ 4) :=
      mul_lt_mul_of_pos_left hlt hcard396_pos
    rw [← card56232_ratio_id] at hmul
    exact lt_of_mul_lt_mul_right hmul (by norm_num : (0 : ℚ) ≤ 330 * 112 ^ 4)
  exact_mod_cast hQ

private lemma nat_mul_nine_tenths_pow_le (r : ℕ) : (r : ℝ) * (9 / 10 : ℝ) ^ r ≤ 10 := by
  induction r with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 9
    · have hk_le : (k : ℝ) + 1 ≤ 9 := by exact_mod_cast hk
      have hpow_le : (9 / 10 : ℝ) ^ (k + 1) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      push_cast
      nlinarith
    · have hk9 : (9 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_lt hk
      have hstep : (k + 1 : ℝ) * (9 / 10 : ℝ) ≤ (k : ℝ) := by linarith
      calc ((k + 1 : ℕ) : ℝ) * (9 / 10 : ℝ) ^ (k + 1)
          = ((k + 1 : ℝ) * (9 / 10 : ℝ)) * (9 / 10 : ℝ) ^ k := by
            push_cast; ring
        _ ≤ (k : ℝ) * (9 / 10 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ ≤ 10 := ih

private lemma bval_hi_norm :
    (462 * 72 ^ 5 * 112 ^ 61 : ℚ) < (898677447 / 100000000 : ℚ) * (10 : ℚ) ^ 136 := by
  have hval : (462 * 72 ^ 5 * 112 ^ 61 : ℚ) =
      (462 * 72 ^ 5 * 112 : ℚ) * ((112 : ℚ) ^ 10) ^ 6 := by
    rw [show (61 : ℕ) = 1 + 10 * 6 from rfl, pow_add, pow_one, pow_mul, ← mul_assoc]
  have hc_hi : (462 * 72 ^ 5 * 112 : ℚ) <
      (50060189 / 50000000 : ℚ) * (10 : ℚ) ^ 14 := by norm_num
  have hb1_hi : (112 : ℚ) ^ 10 < (310584821 / 100000000 : ℚ) * (10 : ℚ) ^ 20 := by norm_num
  have hb2_hi : ((112 : ℚ) ^ 10) ^ 6 < (897596937 / 100000000 : ℚ) * (10 : ℚ) ^ 122 :=
    qpow_norm_lt 2 6 (by omega) (by positivity) hb1_hi (by norm_num) rfl
  rw [hval]
  exact qmul_norm_lt 0 (by positivity) (by positivity) hc_hi hb2_hi (by norm_num) rfl

/-- Remark L382: any meta-extendable collection `(S₀, S₁, S₂)` with `S₀ ⊆ Fin 11 → Fin 3` of
weight `2` and size `≤ 20` and `S₁, S₂` constant-weight admissible `I(11, 6)` (`size = 462`), when
meta-extended by `Ĩ(r, r - 1)` (`r ≥ 2`) and applied to `(B₃₆, capA1⁶, capA2⁶)`, produces a cap
set in `Fin (396 * r) → ZMod 3` of exact cardinality
`r * S₀.card * Nat.choose 11 6 ^ (r - 1) * (6 * 12) ^ (5 * r + 4) * 112 ^ (61 * r - 4)` whose
root growth rate is strictly below `2.218021 < card56232^(1/56232)`. -/
theorem remark_meta_I11_6_lt_main {r : ℕ} (hr : 2 ≤ r)
    {S₀ S₁ S₂ : Finset (Fin 11 → Fin 3)} (hS : IsMetaExtendable S₀ S₁ S₂)
    (hS0_card : S₀.card ≤ 20) (hS0_wt : ∀ s ∈ S₀, Finset.ternaryWeight s = 2)
    (hS1 : Finset.IsConstWeightAdmissible 11 6 S₁)
    (hS2 : Finset.IsConstWeightAdmissible 11 6 S₂) :
    ∃ A : Finset (Fin (396 * r) → ZMod 3),
      A.IsCapSet ∧
      A.card = r * S₀.card * Nat.choose 11 6 ^ (r - 1) *
        (6 * 12) ^ (5 * r + 4) * 112 ^ (61 * r - 4) ∧
      (A.card : ℝ) ^ (1 / ((396 * r : ℕ) : ℝ)) <
        (card56232 : ℝ) ^ (1 / (56232 : ℝ)) := by
  obtain ⟨S6, hS6⟩ := Finset.exists_constWeightRecAdmissible_pred (m := 6) (by omega : 2 ≤ 6)
  let B : Finset (Fin (6 * 6) → ZMod 3) := Finset.extendedCapProduct capA0 capA1 capA2 S6
  have hB_ext : Finset.IsExtendableCapTriple B (capA1.capPow 6) (capA2.capPow 6) :=
    Finset.isExtendableCapTriple_extendedCapProduct isExtendableCapTriple_design hS6.1
  have hB_card : B.card = 72 * 112 ^ 5 := by
    rw [Finset.card_extendedCapProduct_of_isConstWeightAdmissible isExtendableCapTriple_design
      (card_capA1.trans card_capA2.symm) hS6.isConstWeightAdmissible, card_capA0, card_capA1]
    have h6 : Nat.choose 6 (6 - 1) = 6 := by decide
    have h6' : 6 - (6 - 1) = 1 := by omega
    rw [h6, h6']
    ring
  have hpow_eq : (capA1.capPow 6).card = (capA2.capPow 6).card := by
    rw [Finset.card_capPow, Finset.card_capPow, card_capA1, card_capA2]
  obtain ⟨T, hT⟩ := Finset.exists_constWeightRecAdmissible_pred hr
  have hT_adm : Finset.IsConstWeightAdmissible r (r - 1) T := hT.isConstWeightAdmissible
  let T' : Finset (Fin (r * 11) → Fin 3) := metaCapProduct S₀ S₁ S₂ T
  have hT'_adm : T'.IsAdmissibleTernary := isAdmissibleTernary_metaCapProduct hS hT_adm.1
  have hT'_card : T'.card = r * S₀.card * 462 ^ (r - 1) := by
    have hc := card_metaCapProduct_of_constWeight hS (hS1.2.1.trans hS2.2.1.symm) hT_adm
    have hch : r.choose (r - 1) = r := by
      rw [show r = (r - 1) + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ r)).symm]
      exact Nat.choose_succ_self_right (r - 1)
    have h11 : Nat.choose 11 6 = 462 := by decide
    have hrr : r - (r - 1) = 1 := by omega
    rw [hc, hch, hrr, pow_one, hS1.2.1, h11]
  have hT'_wt : ∀ t ∈ T', Finset.ternaryWeight t = 6 * r - 4 := by
    intro t ht
    have hw := ternaryWeight_mem_metaCapProduct (r := r) (m := 11) (w₀ := 2) (w₁ := 6)
      (w := r - 1) hS0_wt hS1.2.2 hS2.2.2 hT_adm.2.2 ht
    omega
  have hdim_eq : r * 11 * (6 * 6) = 396 * r := by ring
  let eFin : (Fin (r * 11 * (6 * 6)) → ZMod 3) ≃ (Fin (396 * r) → ZMod 3) :=
    Equiv.piCongrLeft (fun _ ↦ ZMod 3) (Fin.castOrderIso hdim_eq).toEquiv
  let A₀ : Finset (Fin (r * 11 * (6 * 6)) → ZMod 3) :=
    Finset.extendedCapProduct B (capA1.capPow 6) (capA2.capPow 6) T'
  let A : Finset (Fin (396 * r) → ZMod 3) := A₀.map eFin.toEmbedding
  have hA_cap : A.IsCapSet := by
    have h0 : A₀.IsCapSet := Finset.isCapSet_extendedCapProduct hB_ext hT'_adm
    intro x hx y hy z hz hxyz
    simp only [A, Finset.mem_map, Equiv.toEmbedding_apply] at hx hy hz
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    rcases hz with ⟨z', hz', rfl⟩
    have hsum : x' + y' + z' = 0 := by
      ext i
      have hi := congrFun hxyz (Fin.castOrderIso hdim_eq i)
      simpa [eFin, Equiv.piCongrLeft_apply] using hi
    obtain ⟨h1, h2⟩ := h0 x' hx' y' hy' z' hz' hsum
    exact ⟨congrArg eFin h1, congrArg eFin h2⟩
  have hA_card :
      A.card = T'.card * B.card ^ (r * 11 - (6 * r - 4)) * (capA1.capPow 6).card ^ (6 * r - 4) := by
    rw [Finset.card_map]
    exact card_extendedCapProduct_of_constWeight hB_ext hpow_eq hT'_adm hT'_wt
  have hw_exp1 : r * 11 - (6 * r - 4) = 5 * r + 4 := by omega
  have hw_exp2 : 5 * (5 * r + 4) + 6 * (6 * r - 4) = 61 * r - 4 := by omega
  have hA_exact :
      A.card = r * S₀.card * Nat.choose 11 6 ^ (r - 1) *
        (6 * 12) ^ (5 * r + 4) * 112 ^ (61 * r - 4) := by
    have hc11 : Nat.choose 11 6 = 462 := by decide
    rw [hA_card, hT'_card, hB_card, Finset.card_capPow, card_capA1, hw_exp1, hc11]
    calc (r * S₀.card * 462 ^ (r - 1)) * (72 * 112 ^ 5) ^ (5 * r + 4) *
            (112 ^ 6) ^ (6 * r - 4)
        = r * S₀.card * 462 ^ (r - 1) * ((6 * 12) ^ (5 * r + 4) *
            (112 ^ (5 * (5 * r + 4)) * 112 ^ (6 * (6 * r - 4)))) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show (72 : ℕ) = 6 * 12 from rfl]
          ring
      _ = r * S₀.card * 462 ^ (r - 1) * (6 * 12) ^ (5 * r + 4) * 112 ^ (61 * r - 4) := by
          rw [← pow_add, hw_exp2]
          ring
  refine ⟨A, hA_cap, hA_exact, ?_⟩
  have hcard_le_Q : (A.card : ℝ) < (2.218021 : ℝ) ^ (396 * r) := by
    have hr1 : 1 ≤ r := by omega
    have hr61 : 4 ≤ 61 * r := by omega
    have hcard_nat :
        A.card * (462 * 112 ^ 4) ≤ r * (20 * 72 ^ 4) * (462 * 72 ^ 5 * 112 ^ 61) ^ r := by
      rw [hA_card, hT'_card, hB_card, Finset.card_capPow, card_capA1, hw_exp1]
      calc (r * S₀.card * 462 ^ (r - 1)) * (72 * 112 ^ 5) ^ (5 * r + 4) *
              (112 ^ 6) ^ (6 * r - 4) * (462 * 112 ^ 4)
          ≤ (r * 20 * 462 ^ (r - 1)) * (72 * 112 ^ 5) ^ (5 * r + 4) *
              (112 ^ 6) ^ (6 * r - 4) * (462 * 112 ^ 4) := by gcongr
        _ = r * 20 * (462 ^ (r - 1) * 462) * 72 ^ (5 * r + 4) *
            (112 ^ (5 * (5 * r + 4) + 6 * (6 * r - 4)) * 112 ^ 4) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
        _ = r * 20 * 462 ^ r * (72 ^ 4 * 72 ^ (5 * r)) * 112 ^ (61 * r) := by
            rw [← pow_succ, Nat.sub_add_cancel hr1, hw_exp2, ← pow_add, Nat.sub_add_cancel hr61]
            ring
        _ = r * (20 * 72 ^ 4) * (462 * 72 ^ 5 * 112 ^ 61) ^ r := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    have hBval : (462 * 72 ^ 5 * 112 ^ 61 : ℝ) < (9 / 10 : ℝ) * (2.218021 : ℝ) ^ 396 := by
      have hl1 : (639178547 / 100000000 : ℚ) * (10 : ℚ) ^ 3 <
          (2218021 / 1000000 : ℚ) ^ 11 := by norm_num
      have hl2 : (681919549 / 100000000 : ℚ) * (10 : ℚ) ^ 22 <
          ((2218021 / 1000000 : ℚ) ^ 11) ^ 6 :=
        qpow_norm_gt 4 6 (by omega) (by norm_num) hl1 (by norm_num) rfl
      have hl3 : (50276941 / 50000000 : ℚ) * (10 : ℚ) ^ 137 <
          (((2218021 / 1000000 : ℚ) ^ 11) ^ 6) ^ 6 :=
        qpow_norm_gt 5 6 (by omega) (by norm_num) hl2 (by norm_num) rfl
      have h396_lo : (50276941 / 5000000 : ℚ) * (10 : ℚ) ^ 136 <
          (2218021 / 1000000 : ℚ) ^ 396 := by
        rw [show (396 : ℕ) = 11 * 6 * 6 from rfl, pow_mul, pow_mul]
        calc (50276941 / 5000000 : ℚ) * (10 : ℚ) ^ 136
            = (50276941 / 50000000 : ℚ) * (10 : ℚ) ^ 137 := by
              rw [show (137 : ℕ) = 1 + 136 from rfl, pow_add, pow_one, ← mul_assoc]
              exact congrArg (· * (10 : ℚ) ^ 136) (by norm_num)
          _ < (((2218021 / 1000000 : ℚ) ^ 11) ^ 6) ^ 6 := hl3
      have hcmp : (898677447 / 100000000 : ℚ) * (10 : ℚ) ^ 136 <
          (9 / 10 : ℚ) * ((50276941 / 5000000 : ℚ) * (10 : ℚ) ^ 136) := by
        have hc : (898677447 / 100000000 : ℚ) < (9 / 10 : ℚ) * (50276941 / 5000000 : ℚ) := by
          norm_num
        calc (898677447 / 100000000 : ℚ) * (10 : ℚ) ^ 136
            < ((9 / 10 : ℚ) * (50276941 / 5000000 : ℚ)) * (10 : ℚ) ^ 136 :=
              mul_lt_mul_of_pos_right hc (pow_pos (by norm_num) 136)
          _ = (9 / 10 : ℚ) * ((50276941 / 5000000 : ℚ) * (10 : ℚ) ^ 136) := by
              rw [mul_assoc]
      have hq : (462 * 72 ^ 5 * 112 ^ 61 : ℚ) <
          (9 / 10 : ℚ) * (2218021 / 1000000 : ℚ) ^ 396 :=
        bval_hi_norm.trans (hcmp.trans (mul_lt_mul_of_pos_left h396_lo (by norm_num)))
      have hR : ((462 * 72 ^ 5 * 112 ^ 61 : ℚ) : ℝ) <
          ((9 / 10 : ℚ) : ℝ) * ((2218021 / 1000000 : ℚ) : ℝ) ^ 396 := by exact_mod_cast hq
      have hr0 : ((2218021 / 1000000 : ℚ) : ℝ) = (2.218021 : ℝ) := by norm_num
      have hr1 : ((9 / 10 : ℚ) : ℝ) = (9 / 10 : ℝ) := by norm_num
      have hl : ((462 * 72 ^ 5 * 112 ^ 61 : ℚ) : ℝ) = (462 * 72 ^ 5 * 112 ^ 61 : ℝ) := by
        simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
      exact hl ▸ hr1 ▸ hr0 ▸ hR
    have hcoeff : ((20 * 72 ^ 4 : ℕ) : ℝ) / ((462 * 112 ^ 4 : ℕ) : ℝ) < (1 / 100 : ℝ) := by
      norm_num
    have hcardR : (A.card : ℝ) * ((462 * 112 ^ 4 : ℕ) : ℝ) ≤
        (r : ℝ) * ((20 * 72 ^ 4 : ℕ) : ℝ) * ((9 / 10 : ℝ) * (2.218021 : ℝ) ^ 396) ^ r := by
      have h1 : (A.card : ℝ) * ((462 * 112 ^ 4 : ℕ) : ℝ) ≤
          (r : ℝ) * ((20 * 72 ^ 4 : ℕ) : ℝ) * (462 * 72 ^ 5 * 112 ^ 61 : ℝ) ^ r := by
        exact_mod_cast hcard_nat
      have h2 : (462 * 72 ^ 5 * 112 ^ 61 : ℝ) ^ r ≤
          ((9 / 10 : ℝ) * (2.218021 : ℝ) ^ 396) ^ r :=
        pow_le_pow_left₀ (by positivity) hBval.le r
      calc (A.card : ℝ) * ((462 * 112 ^ 4 : ℕ) : ℝ)
          ≤ (r : ℝ) * ((20 * 72 ^ 4 : ℕ) : ℝ) * (462 * 72 ^ 5 * 112 ^ 61 : ℝ) ^ r := h1
        _ ≤ (r : ℝ) * ((20 * 72 ^ 4 : ℕ) : ℝ) *
            ((9 / 10 : ℝ) * (2.218021 : ℝ) ^ 396) ^ r := by gcongr
    have hden_pos : (0 : ℝ) < ((462 * 112 ^ 4 : ℕ) : ℝ) := by norm_num
    have hdiv : (A.card : ℝ) ≤
        (((20 * 72 ^ 4 : ℕ) : ℝ) / ((462 * 112 ^ 4 : ℕ) : ℝ)) *
          ((r : ℝ) * (9 / 10 : ℝ) ^ r) * (2.218021 : ℝ) ^ (396 * r) := by
      rw [mul_pow, ← pow_mul] at hcardR
      refine le_of_mul_le_mul_right ?_ hden_pos
      calc (A.card : ℝ) * ((462 * 112 ^ 4 : ℕ) : ℝ)
          ≤ (r : ℝ) * ((20 * 72 ^ 4 : ℕ) : ℝ) *
              ((9 / 10 : ℝ) ^ r * (2.218021 : ℝ) ^ (396 * r)) := hcardR
        _ = ((((20 * 72 ^ 4 : ℕ) : ℝ) / ((462 * 112 ^ 4 : ℕ) : ℝ)) *
              ((r : ℝ) * (9 / 10 : ℝ) ^ r) * (2.218021 : ℝ) ^ (396 * r)) *
              ((462 * 112 ^ 4 : ℕ) : ℝ) := by
            field_simp [hden_pos.ne']
    have hprod_lt :
        (((20 * 72 ^ 4 : ℕ) : ℝ) / ((462 * 112 ^ 4 : ℕ) : ℝ)) *
          ((r : ℝ) * (9 / 10 : ℝ) ^ r) < 1 := by
      have h9 : (r : ℝ) * (9 / 10 : ℝ) ^ r ≤ 10 := nat_mul_nine_tenths_pow_le r
      have hnonneg : 0 ≤ (r : ℝ) * (9 / 10 : ℝ) ^ r := by positivity
      calc (((20 * 72 ^ 4 : ℕ) : ℝ) / ((462 * 112 ^ 4 : ℕ) : ℝ)) * ((r : ℝ) * (9 / 10 : ℝ) ^ r)
          ≤ (((20 * 72 ^ 4 : ℕ) : ℝ) / ((462 * 112 ^ 4 : ℕ) : ℝ)) * 10 := by gcongr
        _ < (1 / 100 : ℝ) * 10 := by gcongr
        _ < 1 := by norm_num
    have hrpow_pos : (0 : ℝ) < (2.218021 : ℝ) ^ (396 * r) := by positivity
    calc (A.card : ℝ)
        ≤ (((20 * 72 ^ 4 : ℕ) : ℝ) / ((462 * 112 ^ 4 : ℕ) : ℝ)) *
            ((r : ℝ) * (9 / 10 : ℝ) ^ r) * (2.218021 : ℝ) ^ (396 * r) := hdiv
      _ < 1 * (2.218021 : ℝ) ^ (396 * r) := mul_lt_mul_of_pos_right hprod_lt hrpow_pos
      _ = (2.218021 : ℝ) ^ (396 * r) := one_mul _
  have h396r_pos : (0 : ℝ) < ((396 * r : ℕ) : ℝ) := by
    have : 0 < 396 * r := by omega
    positivity
  have hA_root : (A.card : ℝ) ^ (1 / ((396 * r : ℕ) : ℝ)) < (2.218021 : ℝ) := by
    have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hcard_le_Q
      (by positivity : (0 : ℝ) < 1 / ((396 * r : ℕ) : ℝ))
    rwa [← Real.rpow_natCast (2.218021 : ℝ) (396 * r), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel h396r_pos.ne', Real.rpow_one] at hrpow
  exact hA_root.trans root_56232_gt

end Section3Main

section Section4Specialization

/-- Concrete conditional `(124^(1/6) - ε)^N` lower bound from `Additive.EdelAdmissibleSetConjecture`
applied to `(capA0, capA1, capA2)` (`Remark L431` + `conj1`). -/
theorem design_edelConjecture_implies_124_limit (hConj : Additive.EdelAdmissibleSetConjecture)
    {ε : ℝ} (hε : 0 < ε) (hεc : ε ≤ (124 : ℝ) ^ (1 / 6 : ℝ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M, ∃ C : Finset (Fin N → ZMod 3),
      C.IsCapSet ∧ ((124 : ℝ) ^ (1 / 6 : ℝ) - ε) ^ N < (C.card : ℝ) :=
  edelConjecture_implies_124_limit hConj isExtendableCapTriple_design
    card_capA0 card_capA1 card_capA2 hε hεc

/-- Concrete conditional root lower bound from `Additive.EdelAdmissibleSetConjecture` applied to
`(capA0, capA1, capA2)` (`Remark L431` + `conj1`). -/
theorem design_edelConjecture_implies_124_root_limit (hConj : Additive.EdelAdmissibleSetConjecture)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M, ∃ C : Finset (Fin N → ZMod 3),
      C.IsCapSet ∧ (124 : ℝ) ^ (1 / 6 : ℝ) - ε < (C.card : ℝ) ^ (1 / (N : ℝ)) :=
  edelConjecture_implies_124_root_limit hConj isExtendableCapTriple_design
    card_capA0 card_capA1 card_capA2 hε

/-- Concrete conditional `2.233^N` lower bound from `Additive.EdelAdmissibleSetConjecture`
applied to `(capA0, capA1, capA2)` (`conj1`). -/
theorem design_edelConjecture_implies_2233 (hConj : Additive.EdelAdmissibleSetConjecture) :
    ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M, ∃ C : Finset (Fin N → ZMod 3),
      C.IsCapSet ∧ (2.233 : ℝ) ^ N < (C.card : ℝ) :=
  edelConjecture_implies_2233 hConj isExtendableCapTriple_design
    card_capA0 card_capA1 card_capA2

end Section4Specialization

section SourceErrataWitnesses

/-- Entry `(r, c)` of the literal `6×10` matrix displayed in `main.tex:247–254`. -/
def displayedMatrixEntry : Fin 6 → Fin 10 → Bool
  | 0 => ![true, true, true, true, true, false, false, false, false, false]
  | 1 => ![true, true, false, false, false, true, true, true, false, false]
  | 2 => ![true, false, true, false, true, false, false, false, true, true]
  | 3 => ![false, true, false, true, false, false, true, false, true, true]
  | 4 => ![false, false, true, false, true, false, true, true, true, false]
  | 5 => ![false, false, false, true, true, true, false, true, false, true]

/-- Compiling erratum witness for `main.tex:247–254`: the literal displayed `6×10` matrix has
column 5 of weight `4`, column 6 of weight `2`, rows 1 and 3 overlapping in `3` columns, and rows
2 and 3 overlapping in `1` column, so it is not a `(6, 3, 2)`-design incidence matrix until entries
`(3, 5)` and `(3, 6)` are swapped to match the block list `156, 236` at `main.tex:256`. -/
theorem erratum_displayedMatrix_not_design :
    (Finset.univ.filter fun r : Fin 6 ↦ displayedMatrixEntry r 4 = true).card = 4 ∧
    (Finset.univ.filter fun r : Fin 6 ↦ displayedMatrixEntry r 5 = true).card = 2 ∧
    (Finset.univ.filter fun c : Fin 10 ↦
      displayedMatrixEntry 0 c = true ∧ displayedMatrixEntry 2 c = true).card = 3 ∧
    (Finset.univ.filter fun c : Fin 10 ↦
      displayedMatrixEntry 1 c = true ∧ displayedMatrixEntry 2 c = true).card = 1 := by
  decide

/-- Compiling erratum witness and sharp repair for `main.tex:381`: `card56232` has `19,455` decimal
digits (`≈ 2.2067 × 10^{19454}`), satisfying `220669 * 10^19449 < card56232 < 220671 * 10^19449`
and in particular `card56232 < 10^19455 < 2.21 × 10^{19455}`. -/
theorem erratum_remark381_orderOfMagnitude :
    220669 * 10 ^ 19449 < card56232 ∧
    card56232 < 220671 * 10 ^ 19449 ∧
    card56232 < 10 ^ 19455 := by
  obtain ⟨hN_lo, hN_hi⟩ := card396_bounds
  have ha_lo : (197951707 / 20000000 : ℚ) * (10 : ℚ) ^ 958 < (card396 : ℚ) ^ 7 :=
    qpow_norm_gt 6 7 (by omega) (by norm_num) hN_lo (by norm_num) rfl
  have hb_lo : (90217867 / 10000000 : ℚ) * (10 : ℚ) ^ 9589 < ((card396 : ℚ) ^ 7) ^ 10 :=
    qpow_norm_gt 9 10 (by omega) (by norm_num) ha_lo (by norm_num) rfl
  have h70_lo : (90217867 / 10000000 : ℚ) * (10 : ℚ) ^ 9589 < (card396 : ℚ) ^ 70 := by
    rw [show (70 : ℕ) = 7 * 10 from rfl, pow_mul]
    exact hb_lo
  have hc_lo : (225213223 / 25000000 : ℚ) * (10 : ℚ) ^ 9726 <
      (card396 : ℚ) ^ 70 * (card396 : ℚ) :=
    qmul_norm_gt 1 (by norm_num) (by norm_num) h70_lo hN_lo (by norm_num) rfl
  have h71_lo : (225213223 / 25000000 : ℚ) * (10 : ℚ) ^ 9726 < (card396 : ℚ) ^ 71 := by
    rw [show (71 : ℕ) = 70 + 1 from rfl, pow_add, pow_one]
    exact hc_lo
  have h142_lo : (811535933 / 100000000 : ℚ) * (10 : ℚ) ^ 19453 < (card396 : ℚ) ^ 142 := by
    rw [show (142 : ℕ) = 71 * 2 from rfl, pow_mul]
    exact qpow_norm_gt 1 2 (by omega) (by norm_num) h71_lo (by norm_num) rfl
  have ha_hi : (card396 : ℚ) ^ 7 < (197951749 / 20000000 : ℚ) * (10 : ℚ) ^ 958 :=
    qpow_norm_lt 6 7 (by omega) (Nat.cast_nonneg _) hN_hi (by norm_num) rfl
  have hb_hi : ((card396 : ℚ) ^ 7) ^ 10 < (180436117 / 20000000 : ℚ) * (10 : ℚ) ^ 9589 :=
    qpow_norm_lt 9 10 (by omega) (pow_nonneg (Nat.cast_nonneg _) 7) ha_hi (by norm_num) rfl
  have h70_hi : (card396 : ℚ) ^ 70 < (180436117 / 20000000 : ℚ) * (10 : ℚ) ^ 9589 := by
    rw [show (70 : ℕ) = 7 * 10 from rfl, pow_mul]
    exact hb_hi
  have hc_hi : (card396 : ℚ) ^ 70 * (card396 : ℚ) <
      (56303427 / 6250000 : ℚ) * (10 : ℚ) ^ 9726 :=
    qmul_norm_lt 1 (pow_nonneg (Nat.cast_nonneg _) 70) (Nat.cast_nonneg _) h70_hi hN_hi
      (by norm_num) rfl
  have h71_hi : (card396 : ℚ) ^ 71 < (56303427 / 6250000 : ℚ) * (10 : ℚ) ^ 9726 := by
    rw [show (71 : ℕ) = 70 + 1 from rfl, pow_add, pow_one]
    exact hc_hi
  have h142_hi : (card396 : ℚ) ^ 142 < (811539429 / 100000000 : ℚ) * (10 : ℚ) ^ 19453 := by
    rw [show (142 : ℕ) = 71 * 2 from rfl, pow_mul]
    exact qpow_norm_lt 1 2 (by omega) (pow_nonneg (Nat.cast_nonneg _) 71) h71_hi (by norm_num) rfl
  have hr_lo : (220669 / 10000 : ℚ) <
      (811535933 / 100000000 : ℚ) *
        (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4)) := by norm_num
  have hr_hi : (811539429 / 100000000 : ℚ) *
      (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4)) <
      (220671 / 10000 : ℚ) := by norm_num
  have hden_pos : (0 : ℚ) < 330 * 112 ^ 4 := by norm_num
  have h56_loQ : (220669 : ℚ) * (10 : ℚ) ^ 19449 < (card56232 : ℚ) := by
    have hmul : (220669 / 10000 : ℚ) * (10 : ℚ) ^ 19453 <
        (card396 : ℚ) ^ 142 * (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4)) := by
      calc (220669 / 10000 : ℚ) * (10 : ℚ) ^ 19453
          < ((811535933 / 100000000 : ℚ) *
              (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4))) *
              (10 : ℚ) ^ 19453 := mul_lt_mul_of_pos_right hr_lo (pow_pos (by norm_num) 19453)
        _ = ((811535933 / 100000000 : ℚ) * (10 : ℚ) ^ 19453) *
              (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4)) := by
            rw [mul_right_comm]
        _ < (card396 : ℚ) ^ 142 *
              (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4)) :=
            mul_lt_mul_of_pos_right h142_lo (by norm_num)
    rw [← mul_div_assoc, lt_div_iff₀ hden_pos, ← card56232_ratio_id] at hmul
    have h4 : (220669 : ℚ) * (10 : ℚ) ^ 19449 =
        (220669 / 10000 : ℚ) * (10 : ℚ) ^ 19453 := by
      rw [show (19453 : ℕ) = 4 + 19449 from rfl, pow_add, ← mul_assoc]
      exact congrArg (· * (10 : ℚ) ^ 19449) (by norm_num)
    rw [h4]
    exact lt_of_mul_lt_mul_right hmul (by norm_num)
  have h56_hiQ : (card56232 : ℚ) < (220671 : ℚ) * (10 : ℚ) ^ 19449 := by
    have hmul : (card396 : ℚ) ^ 142 *
        (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4)) <
        (220671 / 10000 : ℚ) * (10 : ℚ) ^ 19453 := by
      calc (card396 : ℚ) ^ 142 *
            (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4))
          < ((811539429 / 100000000 : ℚ) * (10 : ℚ) ^ 19453) *
              (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4)) :=
            mul_lt_mul_of_pos_right h142_hi (by norm_num)
        _ = ((811539429 / 100000000 : ℚ) *
              (((37 : ℚ) * 142 * 6 ^ 4 * 12 ^ 4) / ((330 : ℚ) * 112 ^ 4))) *
              (10 : ℚ) ^ 19453 := by
            rw [mul_right_comm]
        _ < (220671 / 10000 : ℚ) * (10 : ℚ) ^ 19453 :=
            mul_lt_mul_of_pos_right hr_hi (pow_pos (by norm_num) 19453)
    rw [← mul_div_assoc, div_lt_iff₀ hden_pos, ← card56232_ratio_id] at hmul
    have h4 : (220671 : ℚ) * (10 : ℚ) ^ 19449 =
        (220671 / 10000 : ℚ) * (10 : ℚ) ^ 19453 := by
      rw [show (19453 : ℕ) = 4 + 19449 from rfl, pow_add, ← mul_assoc]
      exact congrArg (· * (10 : ℚ) ^ 19449) (by norm_num)
    rw [h4]
    exact lt_of_mul_lt_mul_right hmul (by norm_num)
  have hlo : 220669 * 10 ^ 19449 < card56232 := by exact_mod_cast h56_loQ
  have hhi : card56232 < 220671 * 10 ^ 19449 := by exact_mod_cast h56_hiQ
  have h10 : card56232 < 10 ^ 19455 := by
    calc card56232 < 220671 * 10 ^ 19449 := hhi
      _ < 10 ^ 6 * 10 ^ 19449 := by
          exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 19449)
      _ = 10 ^ 19455 := by rw [← pow_add]
  exact ⟨hlo, hhi, h10⟩

end SourceErrataWitnesses

end Papers.arxiv_2209_10045
