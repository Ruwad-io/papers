-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/DesignCap.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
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
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The 6-Dimensional `(6, 3, 2)`-Design Extendable Cap-Set Triple for `arXiv:2209.10045`

This module formalizes Lemma  of Fred Tyrrell, *New Lower Bounds for Cap
Sets* (`arXiv:2209.10045`), constructing the extendable collection `(capA0, capA1, capA2)` of cap
sets in `Fin 6 → ZMod 3` with `|capA0| = 12`, `|capA1| = |capA2| = 112`, `|capA1 ∩ capA2| = 32`,
and `capA1 + capA2 = univ \ capA0`.

All cap-set, sumset, and cardinality proofs avoid brute-force decidability on the 729-element
space `Fin 6 → ZMod 3`; instead, combinatorial support-mask lemmas are verified on the 64-element
Boolean cube `Fin 6 → Bool` and lifted structurally via support fibers and `ZMod 2`
coordinate-flip parity.

## Main declarations

* `Papers.arxiv_2209_10045.designSupports`, `Papers.arxiv_2209_10045.designSupports'`:
  the 10 blocks of the `(6, 3, 2)`-design on `Fin 6` and its 10 complementary weight-3 blocks,
  with `card_designSupports`, `weight_mem_designSupports`, and `designSupports_pair_count`.
* `Papers.arxiv_2209_10045.designD`, `Papers.arxiv_2209_10045.designD'`,
  `Papers.arxiv_2209_10045.designR`, `Papers.arxiv_2209_10045.designR'`:
  weight-3 design classes (`|D| = |D'| = 80`) and weight-6 parity classes (`|R| = |R'| = 32`).
* `Papers.arxiv_2209_10045.capA0`, `Papers.arxiv_2209_10045.capA1`,
  `Papers.arxiv_2209_10045.capA2`: the 6-dimensional extendable triple (`|A₀| = 12`,
  `|A₁| = |A₂| = 112`, `|A₁ ∩ A₂| = 32`).
* `Papers.arxiv_2209_10045.isCapSet_capA0`, `Papers.arxiv_2209_10045.isCapSet_capA1`,
  `Papers.arxiv_2209_10045.isCapSet_capA2`, `Papers.arxiv_2209_10045.capA1_add_capA2`,
  `Papers.arxiv_2209_10045.isExtendableCapTriple_design`,
  `Papers.arxiv_2209_10045.exists_extendableCapTriple_dim6`:
  cap-set, sumset, and extendability theorems.

## Source correspondence

Corresponds to `main.tex` Section 2, Lemma
 (L239–266), using the explicit 10-block `(6, 3, 2)`-design support list
`123, 124, 135, 146, 156, 236, 245, 256, 345, 346` from L256 (in the displayed 6×10 matrix at
L247–254, row 3 swaps columns 5 and 6 relative to the explicit block list).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_10045

section BooleanDesign

/-- The 10 weight-3 support masks on `Fin 6` forming a `(6, 3, 2)`-design (0-indexed from
`123, 124, 135, 146, 156, 236, 245, 256, 345, 346`). -/
def designSupports : Finset (Fin 6 → Bool) :=
  { fun i : Fin 6 ↦ i == 0 || i == 1 || i == 2,
    fun i : Fin 6 ↦ i == 0 || i == 1 || i == 3,
    fun i : Fin 6 ↦ i == 0 || i == 2 || i == 4,
    fun i : Fin 6 ↦ i == 0 || i == 3 || i == 5,
    fun i : Fin 6 ↦ i == 0 || i == 4 || i == 5,
    fun i : Fin 6 ↦ i == 1 || i == 2 || i == 5,
    fun i : Fin 6 ↦ i == 1 || i == 3 || i == 4,
    fun i : Fin 6 ↦ i == 1 || i == 4 || i == 5,
    fun i : Fin 6 ↦ i == 2 || i == 3 || i == 4,
    fun i : Fin 6 ↦ i == 2 || i == 3 || i == 5 }

theorem designSupports_def :
    designSupports =
      { fun i : Fin 6 ↦ i == 0 || i == 1 || i == 2,
        fun i : Fin 6 ↦ i == 0 || i == 1 || i == 3,
        fun i : Fin 6 ↦ i == 0 || i == 2 || i == 4,
        fun i : Fin 6 ↦ i == 0 || i == 3 || i == 5,
        fun i : Fin 6 ↦ i == 0 || i == 4 || i == 5,
        fun i : Fin 6 ↦ i == 1 || i == 2 || i == 5,
        fun i : Fin 6 ↦ i == 1 || i == 3 || i == 4,
        fun i : Fin 6 ↦ i == 1 || i == 4 || i == 5,
        fun i : Fin 6 ↦ i == 2 || i == 3 || i == 4,
        fun i : Fin 6 ↦ i == 2 || i == 3 || i == 5 } := by
  rw [designSupports]

/-- The remaining 10 weight-3 support masks on `Fin 6` (`weight 3 \ designSupports`, equal to
the pointwise complement of `designSupports`). -/
def designSupports' : Finset (Fin 6 → Bool) :=
  (Finset.univ.filter fun b : Fin 6 → Bool ↦
    (Finset.univ.filter fun i : Fin 6 ↦ b i = true).card = 3) \ designSupports

theorem designSupports'_def :
    designSupports' =
      (Finset.univ.filter fun b : Fin 6 → Bool ↦
        (Finset.univ.filter fun i : Fin 6 ↦ b i = true).card = 3) \ designSupports := by
  rw [designSupports']

private def maskWeight (b : Fin 6 → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin 6 ↦ b i = true).card

private def weightMasks (w : ℕ) : Finset (Fin 6 → Bool) :=
  Finset.univ.filter fun b : Fin 6 → Bool ↦ maskWeight b = w

private def designBlock : Fin 10 → Fin 6 → Bool
  | 0 => fun i ↦ i == 0 || i == 1 || i == 2
  | 1 => fun i ↦ i == 0 || i == 1 || i == 3
  | 2 => fun i ↦ i == 0 || i == 2 || i == 4
  | 3 => fun i ↦ i == 0 || i == 3 || i == 5
  | 4 => fun i ↦ i == 0 || i == 4 || i == 5
  | 5 => fun i ↦ i == 1 || i == 2 || i == 5
  | 6 => fun i ↦ i == 1 || i == 3 || i == 4
  | 7 => fun i ↦ i == 1 || i == 4 || i == 5
  | 8 => fun i ↦ i == 2 || i == 3 || i == 4
  | 9 => fun i ↦ i == 2 || i == 3 || i == 5

private def designBlockComp (k : Fin 10) : Fin 6 → Bool :=
  fun i ↦ !(designBlock k i)

private lemma designSupports_eq_image :
    designSupports = Finset.univ.image designBlock := by
  decide

private lemma designSupports'_eq_image :
    designSupports' = Finset.univ.image designBlockComp := by
  decide

/-- `designSupports` consists of 10 blocks. -/
theorem card_designSupports : designSupports.card = 10 := by
  decide

/-- Every block in `designSupports` has weight 3. -/
theorem weight_mem_designSupports :
    ∀ b ∈ designSupports, (Finset.univ.filter fun i : Fin 6 ↦ b i = true).card = 3 := by
  rw [designSupports_eq_image]
  decide

/-- `(6, 3, 2)`-design property: every pair of distinct coordinates `{i, j}` belongs to exactly
2 blocks of `designSupports`. -/
theorem designSupports_pair_count :
    ∀ i j : Fin 6, i ≠ j →
      (designSupports.filter fun b ↦ b i = true ∧ b j = true).card = 2 := by
  rw [designSupports_eq_image]
  decide

/-- `designSupports'` consists of 10 blocks. -/
theorem card_designSupports' : designSupports'.card = 10 := by
  rw [designSupports'_eq_image]
  decide

/-- Every block in `designSupports'` has weight 3. -/
theorem weight_mem_designSupports' :
    ∀ b ∈ designSupports', (Finset.univ.filter fun i : Fin 6 ↦ b i = true).card = 3 := by
  rw [designSupports'_eq_image]
  decide

/-- Every pair of distinct coordinates `{i, j}` belongs to exactly 2 blocks of
`designSupports'`. -/
theorem designSupports'_pair_count :
    ∀ i j : Fin 6, i ≠ j →
      (designSupports'.filter fun b ↦ b i = true ∧ b j = true).card = 2 := by
  rw [designSupports'_eq_image]
  decide

/-- Membership characterization for `designSupports'`. -/
@[simp]
theorem mem_designSupports'_iff (b : Fin 6 → Bool) :
    b ∈ designSupports' ↔
      (Finset.univ.filter fun i : Fin 6 ↦ b i = true).card = 3 ∧ b ∉ designSupports := by
  simp [designSupports'_def]

private lemma disjoint_designSupports_designSupports' :
    Disjoint designSupports designSupports' := by
  rw [designSupports'_def]
  exact disjoint_sdiff_self_right

private lemma designBlock_exists_both_false :
    ∀ k₁ k₂ : Fin 10, ∃ i : Fin 6, designBlock k₁ i = false ∧ designBlock k₂ i = false := by
  decide

private lemma designBlockComp_exists_both_false :
    ∀ k₁ k₂ : Fin 10,
      ∃ i : Fin 6, designBlockComp k₁ i = false ∧ designBlockComp k₂ i = false := by
  decide

private lemma designSupports_exists_both_false :
    ∀ b₁ ∈ designSupports, ∀ b₂ ∈ designSupports, ∃ i : Fin 6, b₁ i = false ∧ b₂ i = false := by
  rw [designSupports_eq_image]
  intro b₁ hb₁ b₂ hb₂
  rcases Finset.mem_image.mp hb₁ with ⟨k₁, _, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨k₂, _, rfl⟩
  exact designBlock_exists_both_false k₁ k₂

private lemma designSupports'_exists_both_false :
    ∀ b₁ ∈ designSupports', ∀ b₂ ∈ designSupports', ∃ i : Fin 6, b₁ i = false ∧ b₂ i = false := by
  rw [designSupports'_eq_image]
  intro b₁ hb₁ b₂ hb₂
  rcases Finset.mem_image.mp hb₁ with ⟨k₁, _, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨k₂, _, rfl⟩
  exact designBlockComp_exists_both_false k₁ k₂

private lemma designBlock_no_single_true_triple :
    ∀ k₁ k₂ k₃ : Fin 10,
      (∀ i : Fin 6,
        (if designBlock k₁ i then 1 else 0) + (if designBlock k₂ i then 1 else 0) +
          (if designBlock k₃ i then 1 else 0) ≠ (1 : ℕ)) →
      k₁ = k₂ ∧ k₂ = k₃ := by
  decide

private lemma designBlockComp_no_single_true_triple :
    ∀ k₁ k₂ k₃ : Fin 10,
      (∀ i : Fin 6,
        (if designBlockComp k₁ i then 1 else 0) + (if designBlockComp k₂ i then 1 else 0) +
          (if designBlockComp k₃ i then 1 else 0) ≠ (1 : ℕ)) →
      k₁ = k₂ ∧ k₂ = k₃ := by
  decide

private lemma designSupports_no_single_true_triple :
    ∀ b₁ ∈ designSupports, ∀ b₂ ∈ designSupports, ∀ b₃ ∈ designSupports,
      (∀ i : Fin 6,
        (if b₁ i then 1 else 0) + (if b₂ i then 1 else 0) + (if b₃ i then 1 else 0) ≠ (1 : ℕ)) →
      b₁ = b₂ ∧ b₂ = b₃ := by
  rw [designSupports_eq_image]
  intro b₁ hb₁ b₂ hb₂ b₃ hb₃ hcount
  rcases Finset.mem_image.mp hb₁ with ⟨k₁, _, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨k₂, _, rfl⟩
  rcases Finset.mem_image.mp hb₃ with ⟨k₃, _, rfl⟩
  obtain ⟨rfl, rfl⟩ := designBlock_no_single_true_triple k₁ k₂ k₃ hcount
  exact ⟨rfl, rfl⟩

private lemma designSupports'_no_single_true_triple :
    ∀ b₁ ∈ designSupports', ∀ b₂ ∈ designSupports', ∀ b₃ ∈ designSupports',
      (∀ i : Fin 6,
        (if b₁ i then 1 else 0) + (if b₂ i then 1 else 0) + (if b₃ i then 1 else 0) ≠ (1 : ℕ)) →
      b₁ = b₂ ∧ b₂ = b₃ := by
  rw [designSupports'_eq_image]
  intro b₁ hb₁ b₂ hb₂ b₃ hb₃ hcount
  rcases Finset.mem_image.mp hb₁ with ⟨k₁, _, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨k₂, _, rfl⟩
  rcases Finset.mem_image.mp hb₃ with ⟨k₃, _, rfl⟩
  obtain ⟨rfl, rfl⟩ := designBlockComp_no_single_true_triple k₁ k₂ k₃ hcount
  exact ⟨rfl, rfl⟩

private lemma designBlock_diff_two_coords :
    ∀ k₁ k₂ : Fin 10,
      ∃ i j : Fin 6, i ≠ j ∧
        designBlock k₁ i ≠ designBlockComp k₂ i ∧
        designBlock k₁ j ≠ designBlockComp k₂ j := by
  decide

private lemma designSupports_diff_two_coords :
    ∀ b₁ ∈ designSupports, ∀ b₂ ∈ designSupports',
      ∃ i j : Fin 6, i ≠ j ∧ b₁ i ≠ b₂ i ∧ b₁ j ≠ b₂ j := by
  rw [designSupports_eq_image, designSupports'_eq_image]
  intro b₁ hb₁ b₂ hb₂
  rcases Finset.mem_image.mp hb₁ with ⟨k₁, _, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨k₂, _, rfl⟩
  exact designBlock_diff_two_coords k₁ k₂

private lemma bool_cover_of_weight_ge_two_idx :
    ∀ m : Fin 6 → Bool, 2 ≤ maskWeight m →
      ∃ k₁ k₂ : Fin 10, ∀ i : Fin 6,
        (designBlock k₁ i ≠ designBlockComp k₂ i → m i = true) ∧
        (m i = true → designBlock k₁ i = true ∨ designBlockComp k₂ i = true) := by
  decide

private lemma bool_cover_of_weight_ge_two :
    ∀ m : Fin 6 → Bool, 2 ≤ maskWeight m →
      ∃ b₁ ∈ designSupports, ∃ b₂ ∈ designSupports',
        ∀ i : Fin 6, (b₁ i ≠ b₂ i → m i = true) ∧ (m i = true → b₁ i = true ∨ b₂ i = true) := by
  intro m hm
  obtain ⟨k₁, k₂, hk⟩ := bool_cover_of_weight_ge_two_idx m hm
  refine ⟨designBlock k₁, ?_, designBlockComp k₂, ?_, hk⟩
  · rw [designSupports_eq_image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k₁)
  · rw [designSupports'_eq_image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k₂)

private def evenMasks : Finset (Fin 6 → Bool) :=
  Finset.univ.filter fun b : Fin 6 → Bool ↦ maskWeight b % 2 = 0

private def oddMasks : Finset (Fin 6 → Bool) :=
  Finset.univ.filter fun b : Fin 6 → Bool ↦ maskWeight b % 2 = 1

private lemma card_weightMasks_one : (weightMasks 1).card = 6 := by
  decide

private lemma card_evenMasks : evenMasks.card = 32 := by
  decide

private lemma card_oddMasks : oddMasks.card = 32 := by
  decide

end BooleanDesign

section VectorSets

/-- Nonzero coordinate support mask of a vector `x : Fin 6 → ZMod 3`. -/
def supportMask (x : Fin 6 → ZMod 3) : Fin 6 → Bool :=
  fun i ↦ decide (x i ≠ 0)

theorem supportMask_def (x : Fin 6 → ZMod 3) :
    supportMask x = fun i ↦ decide (x i ≠ 0) := by
  ext i
  rw [supportMask]

@[simp]
theorem supportMask_apply (x : Fin 6 → ZMod 3) (i : Fin 6) :
    supportMask x i = decide (x i ≠ 0) := by
  rw [supportMask]

/-- Weight-3 vectors in `Fin 6 → ZMod 3` whose nonzero support lies in `designSupports`. -/
def designD : Finset (Fin 6 → ZMod 3) :=
  Finset.univ.filter fun x ↦ supportMask x ∈ designSupports

theorem designD_def :
    designD = Finset.univ.filter fun x : Fin 6 → ZMod 3 ↦ supportMask x ∈ designSupports := by
  rw [designD]

@[simp]
theorem mem_designD_iff (x : Fin 6 → ZMod 3) :
    x ∈ designD ↔ supportMask x ∈ designSupports := by
  simp [designD_def]

/-- Weight-3 vectors in `Fin 6 → ZMod 3` whose nonzero support lies in `designSupports'`. -/
def designD' : Finset (Fin 6 → ZMod 3) :=
  Finset.univ.filter fun x ↦ supportMask x ∈ designSupports'

theorem designD'_def :
    designD' = Finset.univ.filter fun x : Fin 6 → ZMod 3 ↦ supportMask x ∈ designSupports' := by
  rw [designD']

@[simp]
theorem mem_designD'_iff (x : Fin 6 → ZMod 3) :
    x ∈ designD' ↔ supportMask x ∈ designSupports' := by
  simp [designD'_def]

/-- Weight-6 vectors in `Fin 6 → ZMod 3` with an even number of `1`s. -/
def designR : Finset (Fin 6 → ZMod 3) :=
  Finset.univ.filter fun x ↦
    (∀ i : Fin 6, x i ≠ 0) ∧ (Finset.univ.filter fun i : Fin 6 ↦ x i = 1).card % 2 = 0

theorem designR_def :
    designR = Finset.univ.filter fun x : Fin 6 → ZMod 3 ↦
      (∀ i : Fin 6, x i ≠ 0) ∧ (Finset.univ.filter fun i : Fin 6 ↦ x i = 1).card % 2 = 0 := by
  rw [designR]

@[simp]
theorem mem_designR_iff (x : Fin 6 → ZMod 3) :
    x ∈ designR ↔
      (∀ i : Fin 6, x i ≠ 0) ∧ Even (Finset.univ.filter fun i : Fin 6 ↦ x i = 1).card := by
  simp [designR_def, Nat.even_iff]

/-- Weight-6 vectors in `Fin 6 → ZMod 3` with an odd number of `1`s. -/
def designR' : Finset (Fin 6 → ZMod 3) :=
  Finset.univ.filter fun x ↦
    (∀ i : Fin 6, x i ≠ 0) ∧ (Finset.univ.filter fun i : Fin 6 ↦ x i = 1).card % 2 = 1

theorem designR'_def :
    designR' = Finset.univ.filter fun x : Fin 6 → ZMod 3 ↦
      (∀ i : Fin 6, x i ≠ 0) ∧ (Finset.univ.filter fun i : Fin 6 ↦ x i = 1).card % 2 = 1 := by
  rw [designR']

@[simp]
theorem mem_designR'_iff (x : Fin 6 → ZMod 3) :
    x ∈ designR' ↔
      (∀ i : Fin 6, x i ≠ 0) ∧ Odd (Finset.univ.filter fun i : Fin 6 ↦ x i = 1).card := by
  simp [designR'_def, Nat.odd_iff]

/-- Weight-1 vectors in `Fin 6 → ZMod 3`. -/
def capA0 : Finset (Fin 6 → ZMod 3) :=
  Finset.univ.filter fun x ↦ (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 1

theorem capA0_def :
    capA0 = Finset.univ.filter fun x : Fin 6 → ZMod 3 ↦
      (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 1 := by
  rw [capA0]

@[simp]
theorem mem_capA0_iff (x : Fin 6 → ZMod 3) :
    x ∈ capA0 ↔ (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 1 := by
  simp [capA0_def]

/-- The first 112-element cap set `A₁ = D ∪ R` in `Fin 6 → ZMod 3`. -/
def capA1 : Finset (Fin 6 → ZMod 3) :=
  designD ∪ designR

theorem capA1_def : capA1 = designD ∪ designR := by
  rw [capA1]

@[simp]
theorem mem_capA1_iff (x : Fin 6 → ZMod 3) : x ∈ capA1 ↔ x ∈ designD ∨ x ∈ designR := by
  simp [capA1_def]

/-- The second 112-element cap set `A₂ = D' ∪ R` in `Fin 6 → ZMod 3`. -/
def capA2 : Finset (Fin 6 → ZMod 3) :=
  designD' ∪ designR

theorem capA2_def : capA2 = designD' ∪ designR := by
  rw [capA2]

@[simp]
theorem mem_capA2_iff (x : Fin 6 → ZMod 3) : x ∈ capA2 ↔ x ∈ designD' ∨ x ∈ designR := by
  simp [capA2_def]

private lemma maskWeight_supportMask (x : Fin 6 → ZMod 3) :
    maskWeight (supportMask x) = (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card := by
  simp [maskWeight]

private lemma weight_mem_designD {x : Fin 6 → ZMod 3} (hx : x ∈ designD) :
    (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 3 := by
  rw [← maskWeight_supportMask]
  exact weight_mem_designSupports _ ((mem_designD_iff x).mp hx)

private lemma weight_mem_designD' {x : Fin 6 → ZMod 3} (hx : x ∈ designD') :
    (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 3 := by
  rw [← maskWeight_supportMask]
  exact weight_mem_designSupports' _ ((mem_designD'_iff x).mp hx)

/-- `designD'` consists of the weight-3 vectors in `Fin 6 → ZMod 3` outside `designD`. -/
theorem mem_designD'_iff_weight_notMem (x : Fin 6 → ZMod 3) :
    x ∈ designD' ↔ (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 3 ∧ x ∉ designD := by
  rw [mem_designD'_iff, mem_designSupports'_iff, mem_designD_iff]
  simp only [supportMask_apply, decide_eq_true_eq]

private def fiberMask (m : Fin 6 → Bool) : Finset (Fin 6 → ZMod 3) :=
  Fintype.piFinset fun i ↦
    if m i then ({1, 2} : Finset (ZMod 3)) else ({0} : Finset (ZMod 3))

private lemma mem_fiberMask_iff (m : Fin 6 → Bool) (x : Fin 6 → ZMod 3) :
    x ∈ fiberMask m ↔ supportMask x = m := by
  have hnz : ∀ a : ZMod 3, a ∈ ({1, 2} : Finset (ZMod 3)) ↔ a ≠ 0 := by decide
  have hz : ∀ a : ZMod 3, a ∈ ({0} : Finset (ZMod 3)) ↔ a = 0 := by decide
  simp only [fiberMask, Fintype.mem_piFinset, funext_iff, supportMask_apply]
  refine forall_congr' fun i ↦ ?_
  cases hm : m i <;> simp [hnz, hz]

private lemma card_fiberMask (m : Fin 6 → Bool) :
    (fiberMask m).card = 2 ^ maskWeight m := by
  rw [fiberMask, Fintype.card_piFinset]
  have h2 : ({1, 2} : Finset (ZMod 3)).card = 2 := by decide
  have h1 : ({0} : Finset (ZMod 3)).card = 1 := by decide
  have hprod : (∏ i : Fin 6,
      (if m i = true then ({1, 2} : Finset (ZMod 3)) else ({0} : Finset (ZMod 3))).card) =
      ∏ i : Fin 6, if m i = true then (2 : ℕ) else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hm : m i <;> simp [h1, h2]
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

private lemma filter_supportMask_eq_biUnion (S : Finset (Fin 6 → Bool)) :
    Finset.univ.filter (fun x : Fin 6 → ZMod 3 ↦ supportMask x ∈ S) = S.biUnion fiberMask := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_fiberMask_iff]
  constructor
  · intro hx
    exact ⟨supportMask x, hx, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact hm

private lemma card_filter_supportMask_const (S : Finset (Fin 6 → Bool)) {w : ℕ}
    (hw : ∀ m ∈ S, maskWeight m = w) :
    (Finset.univ.filter fun x : Fin 6 → ZMod 3 ↦ supportMask x ∈ S).card = S.card * 2 ^ w := by
  rw [filter_supportMask_eq_biUnion]
  have hdisj : (S : Set (Fin 6 → Bool)).PairwiseDisjoint fiberMask := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_fiberMask_iff] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ m ∈ S, (fiberMask m).card = 2 ^ w := fun m hm ↦ by
    rw [card_fiberMask, hw m hm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Cardinality of `designD`: `|designD| = 80`. -/
theorem card_designD : designD.card = 80 := by
  rw [designD_def, card_filter_supportMask_const designSupports weight_mem_designSupports,
    card_designSupports]
  decide

/-- Cardinality of `designD'`: `|designD'| = 80`. -/
theorem card_designD' : designD'.card = 80 := by
  rw [designD'_def, card_filter_supportMask_const designSupports' weight_mem_designSupports',
    card_designSupports']
  decide

/-- Cardinality of `capA0`: `|capA0| = 12`. -/
theorem card_capA0 : capA0.card = 12 := by
  have hEq : capA0 =
      Finset.univ.filter fun x : Fin 6 → ZMod 3 ↦ supportMask x ∈ weightMasks 1 := by
    ext x
    simp [capA0_def, weightMasks, maskWeight_supportMask]
  rw [hEq, card_filter_supportMask_const (weightMasks 1) (fun m hm ↦ (Finset.mem_filter.mp hm).2),
    card_weightMasks_one]
  decide

private def fullBoolToZMod3 (s : Fin 6 → Bool) : Fin 6 → ZMod 3 :=
  fun i ↦ if s i then 1 else 2

private lemma fullBoolToZMod3_injective : Function.Injective fullBoolToZMod3 := by
  intro s₁ s₂ h
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  ext i
  have hi := congrFun h i
  cases h1 : s₁ i <;> cases h2 : s₂ i
  · rfl
  · simp only [fullBoolToZMod3, h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
    exact absurd hi h12.symm
  · simp only [fullBoolToZMod3, h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
    exact absurd hi h12
  · rfl

private lemma countOnes_fullBoolToZMod3 (s : Fin 6 → Bool) :
    (Finset.univ.filter fun i : Fin 6 ↦ fullBoolToZMod3 s i = 1).card = maskWeight s := by
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  congr 1
  ext i
  cases hs : s i <;> simp [fullBoolToZMod3, hs, h21]

private lemma fullBoolToZMod3_ne_zero (s : Fin 6 → Bool) (i : Fin 6) :
    fullBoolToZMod3 s i ≠ 0 := by
  cases hs : s i <;> (dsimp only [fullBoolToZMod3]; rw [hs]; decide)

private lemma designR_eq_map :
    designR = evenMasks.map ⟨fullBoolToZMod3, fullBoolToZMod3_injective⟩ := by
  have hrec : ∀ a : ZMod 3, a ≠ 0 → (if decide (a = 1) then (1 : ZMod 3) else 2) = a := by
    decide
  ext x
  simp only [designR_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk, evenMasks]
  constructor
  · rintro ⟨hnz, hev⟩
    refine ⟨fun i ↦ decide (x i = 1), ?_, funext fun i ↦ hrec (x i) (hnz i)⟩
    have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ decide (x i = 1) = true) =
        Finset.univ.filter fun i : Fin 6 ↦ x i = 1 := by
      ext i; simp
    simpa [maskWeight, hfilt] using hev
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fullBoolToZMod3_ne_zero s, ?_⟩
    simpa [countOnes_fullBoolToZMod3] using hs

private lemma designR'_eq_map :
    designR' = oddMasks.map ⟨fullBoolToZMod3, fullBoolToZMod3_injective⟩ := by
  have hrec : ∀ a : ZMod 3, a ≠ 0 → (if decide (a = 1) then (1 : ZMod 3) else 2) = a := by
    decide
  ext x
  simp only [designR'_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk, oddMasks]
  constructor
  · rintro ⟨hnz, hodd⟩
    refine ⟨fun i ↦ decide (x i = 1), ?_, funext fun i ↦ hrec (x i) (hnz i)⟩
    have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ decide (x i = 1) = true) =
        Finset.univ.filter fun i : Fin 6 ↦ x i = 1 := by
      ext i; simp
    simpa [maskWeight, hfilt] using hodd
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fullBoolToZMod3_ne_zero s, ?_⟩
    simpa [countOnes_fullBoolToZMod3] using hs

/-- Cardinality of `designR`: `|designR| = 32`. -/
theorem card_designR : designR.card = 32 := by
  rw [designR_eq_map, Finset.card_map, card_evenMasks]

/-- Cardinality of `designR'`: `|designR'| = 32`. -/
theorem card_designR' : designR'.card = 32 := by
  rw [designR'_eq_map, Finset.card_map, card_oddMasks]

private lemma disjoint_weight3_designR {x : Fin 6 → ZMod 3}
    (hw : (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 3) (hr : x ∈ designR) : False := by
  have hnz := ((mem_designR_iff x).mp hr).1
  have h6 : (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 6 := by
    have : (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0) = Finset.univ := by
      ext i; simp [hnz i]
    rw [this, Finset.card_univ, Fintype.card_fin]
  omega

private lemma disjoint_designD_designR : Disjoint designD designR := by
  rw [Finset.disjoint_left]
  intro x hxD hxR
  exact disjoint_weight3_designR (weight_mem_designD hxD) hxR

private lemma disjoint_designD'_designR : Disjoint designD' designR := by
  rw [Finset.disjoint_left]
  intro x hxD' hxR
  exact disjoint_weight3_designR (weight_mem_designD' hxD') hxR

private lemma disjoint_designD_designD' : Disjoint designD designD' := by
  rw [Finset.disjoint_left]
  intro x hxD hxD'
  exact (Finset.disjoint_left.mp disjoint_designSupports_designSupports')
    ((mem_designD_iff x).mp hxD) ((mem_designD'_iff x).mp hxD')

/-- Cardinality of `capA1`: `|capA1| = 112`. -/
theorem card_capA1 : capA1.card = 112 := by
  rw [capA1_def, Finset.card_union_of_disjoint disjoint_designD_designR, card_designD,
    card_designR]

/-- Cardinality of `capA2`: `|capA2| = 112`. -/
theorem card_capA2 : capA2.card = 112 := by
  rw [capA2_def, Finset.card_union_of_disjoint disjoint_designD'_designR, card_designD',
    card_designR]

/-- Cardinality of `capA1 ∩ capA2`: `|capA1 ∩ capA2| = 32`. -/
theorem card_capA1_inter_capA2 : (capA1 ∩ capA2).card = 32 := by
  have hinter : capA1 ∩ capA2 = designR := by
    ext x
    simp only [Finset.mem_inter, mem_capA1_iff, mem_capA2_iff]
    constructor
    · rintro ⟨hxD | hxR, hxD' | hxR'⟩
      · exact absurd hxD' ((Finset.disjoint_left.mp disjoint_designD_designD') hxD)
      · exact hxR'
      · exact hxR
      · exact hxR
    · intro hxR
      exact ⟨Or.inr hxR, Or.inr hxR⟩
  rw [hinter, card_designR]

end VectorSets

section CapSetAndSumset

private lemma zmod2_flip_coord (u v : ZMod 3) (hu : u ≠ 0) (hv : v ≠ 0) :
    (if v = 1 then (1 : ZMod 2) else 0) =
      (if u = 1 then (1 : ZMod 2) else 0) + (if u ≠ v then (1 : ZMod 2) else 0) := by
  revert u v
  decide

private lemma card_filter_cast_zmod2 (p : Fin 6 → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ZMod 2) = ∑ i : Fin 6, if p i then (1 : ZMod 2) else 0 := by
  rw [Finset.sum_boole]

private lemma countOnes_zmod2_eq_add_diff {y z : Fin 6 → ZMod 3}
    (hy : ∀ i : Fin 6, y i ≠ 0) (hz : ∀ i : Fin 6, z i ≠ 0) :
    ((Finset.univ.filter fun i : Fin 6 ↦ z i = 1).card : ZMod 2) =
      ((Finset.univ.filter fun i : Fin 6 ↦ y i = 1).card : ZMod 2) +
      ((Finset.univ.filter fun i : Fin 6 ↦ y i ≠ z i).card : ZMod 2) := by
  rw [card_filter_cast_zmod2 (fun i ↦ z i = 1), card_filter_cast_zmod2 (fun i ↦ y i = 1),
    card_filter_cast_zmod2 (fun i ↦ y i ≠ z i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact zmod2_flip_coord (y i) (z i) (hy i) (hz i)

private lemma zmod3_add3_eq_zero_iff (a b c : ZMod 3) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a + b + c = 0 → a = b ∧ b = c := by
  revert a b c
  decide

private lemma zmod3_add3_not_single_nonzero (a b c : ZMod 3) (h : a + b + c = 0) :
    (if decide (a ≠ 0) then 1 else 0) + (if decide (b ≠ 0) then 1 else 0) +
      (if decide (c ≠ 0) then 1 else 0) ≠ (1 : ℕ) := by
  revert a b c
  decide

private lemma zmod3_add3_zero_left (a b c : ZMod 3) (ha : a = 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a + b + c = 0 → b ≠ c := by
  revert a b c
  decide

private lemma zmod3_add3_not_both_zero (a b c : ZMod 3) (ha : a = 0) (hb : b = 0) (hc : c ≠ 0) :
    a + b + c ≠ 0 := by
  revert a b c
  decide

private lemma zmod3_add2_eq_zero_iff_ne (a b : ZMod 3) (ha : a ≠ 0) (hb : b ≠ 0) :
    a + b = 0 ↔ a ≠ b := by
  revert a b
  decide

private lemma weight1_unique_coord {x : Fin 6 → ZMod 3} (hx : x ∈ capA0) :
    ∃ i₀ : Fin 6, x i₀ ≠ 0 ∧ ∀ j : Fin 6, x j ≠ 0 → j = i₀ := by
  rw [mem_capA0_iff, Finset.card_eq_one] at hx
  rcases hx with ⟨i₀, hi₀⟩
  refine ⟨i₀, ?_, ?_⟩
  · have hmem : i₀ ∈ Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0 := by rw [hi₀]; simp
    exact (Finset.mem_filter.mp hmem).2
  · intro j hj
    have hmem : j ∈ Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hi₀, Finset.mem_singleton] at hmem
    exact hmem

/-- `capA0` (weight-1 vectors in `Fin 6 → ZMod 3`) is a cap set. -/
theorem isCapSet_capA0 : capA0.IsCapSet := by
  intro x hx y hy z hz hxyz
  obtain ⟨ix, hx_nz, hx_uniq⟩ := weight1_unique_coord hx
  obtain ⟨iy, hy_nz, hy_uniq⟩ := weight1_unique_coord hy
  obtain ⟨iz, hz_nz, hz_uniq⟩ := weight1_unique_coord hz
  have hcount : ∀ i : Fin 6,
      (if decide (x i ≠ 0) then 1 else 0) + (if decide (y i ≠ 0) then 1 else 0) +
        (if decide (z i ≠ 0) then 1 else 0) ≠ (1 : ℕ) := fun i ↦
    zmod3_add3_not_single_nonzero (x i) (y i) (z i) (congrFun hxyz i)
  have hxy_or_xz : y ix ≠ 0 ∨ z ix ≠ 0 := by
    by_contra h0
    push Not at h0
    have hix := hcount ix
    simp [hx_nz, h0.1, h0.2] at hix
  have hixyz : ix = iy ∧ iy = iz := by
    rcases hxy_or_xz with hyx | hzx
    · have hxy_eq : ix = iy := hy_uniq ix hyx
      have hxz_eq : ix = iz := by
        by_contra hne
        have hzx0 : x iz = 0 := by by_contra h; exact hne (hx_uniq iz h).symm
        have hzy0 : y iz = 0 := by by_contra h; exact hne (hxy_eq.trans (hy_uniq iz h).symm)
        exact zmod3_add3_not_both_zero (x iz) (y iz) (z iz) hzx0 hzy0 hz_nz (congrFun hxyz iz)
      exact ⟨hxy_eq, hxy_eq.symm.trans hxz_eq⟩
    · have hxz_eq : ix = iz := hz_uniq ix hzx
      have hxy_eq : ix = iy := by
        by_contra hne
        have hsum := congrFun hxyz iy
        have hyx0 : x iy = 0 := by by_contra h; exact hne (hx_uniq iy h).symm
        have hyz0 : z iy = 0 := by by_contra h; exact hne (hxz_eq.trans (hz_uniq iy h).symm)
        have hsum' : x iy + z iy + y iy = 0 := by
          calc x iy + z iy + y iy = x iy + y iy + z iy := by ring
            _ = 0 := hsum
        exact zmod3_add3_not_both_zero (x iy) (z iy) (y iy) hyx0 hyz0 hy_nz hsum'
      exact ⟨hxy_eq, hxy_eq.symm.trans hxz_eq⟩
  rcases hixyz with ⟨hxy_i, hyz_i⟩
  have hcoord : ∀ i : Fin 6, x i = y i ∧ y i = z i := fun i ↦ by
    by_cases hi : i = ix
    · rw [hi]
      have hy0 : y ix ≠ 0 := by rw [hxy_i]; exact hy_nz
      have hz0 : z ix ≠ 0 := by rw [hxy_i, hyz_i]; exact hz_nz
      exact zmod3_add3_eq_zero_iff (x ix) (y ix) (z ix) hx_nz hy0 hz0 (congrFun hxyz ix)
    · have hx0 : x i = 0 := by by_contra h; exact hi (hx_uniq i h)
      have hy0 : y i = 0 := by by_contra h; exact hi ((hy_uniq i h).trans hxy_i.symm)
      have hz0 : z i = 0 := by
        by_contra h
        exact hi ((hz_uniq i h).trans (hxy_i.trans hyz_i).symm)
      exact ⟨hx0.trans hy0.symm, hy0.trans hz0.symm⟩
  exact ⟨funext fun i ↦ (hcoord i).1, funext fun i ↦ (hcoord i).2⟩

private lemma even_cast_zmod2 {n : ℕ} (hn : Even n) : (n : ZMod 2) = 0 := by
  obtain ⟨k, hk⟩ := hn
  rw [hk]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma no_zeroSum_oneW3_twoR {x y z : Fin 6 → ZMod 3}
    (hx : (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 3)
    (hy : y ∈ designR) (hz : z ∈ designR) (hxyz : x + y + z = 0) : False := by
  obtain ⟨hy_nz, hy_even⟩ := (mem_designR_iff y).mp hy
  obtain ⟨hz_nz, hz_even⟩ := (mem_designR_iff z).mp hz
  have hdiff_eq : (Finset.univ.filter fun i : Fin 6 ↦ y i ≠ z i) =
      Finset.univ.filter fun i : Fin 6 ↦ x i = 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_contra hx0
      have hsame := zmod3_add3_eq_zero_iff (x i) (y i) (z i) hx0 (hy_nz i) (hz_nz i)
        (congrFun hxyz i)
      exact hne hsame.2
    · intro hx0
      exact zmod3_add3_zero_left (x i) (y i) (z i) hx0 (hy_nz i) (hz_nz i) (congrFun hxyz i)
  have hzero_card : (Finset.univ.filter fun i : Fin 6 ↦ x i = 0).card = 3 := by
    have hu := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
      (p := fun i ↦ x i ≠ 0)
    have hcongr : (Finset.univ.filter fun i : Fin 6 ↦ ¬ x i ≠ 0) =
        Finset.univ.filter fun i : Fin 6 ↦ x i = 0 := by
      ext i; simp
    rw [hcongr, hx, Finset.card_univ, Fintype.card_fin] at hu
    omega
  have hpar := countOnes_zmod2_eq_add_diff hy_nz hz_nz
  rw [hdiff_eq, hzero_card, even_cast_zmod2 hy_even, even_cast_zmod2 hz_even, zero_add] at hpar
  exact absurd hpar (by decide)

private lemma isCapSet_designUnion (S : Finset (Fin 6 → Bool))
    (hwt : ∀ b ∈ S, maskWeight b = 3)
    (hpair : ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∃ i : Fin 6, b₁ i = false ∧ b₂ i = false)
    (htriple : ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ b₃ ∈ S,
      (∀ i : Fin 6,
        (if b₁ i then 1 else 0) + (if b₂ i then 1 else 0) + (if b₃ i then 1 else 0) ≠ (1 : ℕ)) →
      b₁ = b₂ ∧ b₂ = b₃) :
    ((Finset.univ.filter fun x : Fin 6 → ZMod 3 ↦ supportMask x ∈ S) ∪ designR).IsCapSet := by
  let D := Finset.univ.filter fun x : Fin 6 → ZMod 3 ↦ supportMask x ∈ S
  have htwoD_oneR : ∀ {a b c : Fin 6 → ZMod 3},
      a ∈ D → b ∈ D → c ∈ designR → a + b + c ≠ 0 := by
    intro a b c ha hb hc hsum
    have ha' : supportMask a ∈ S := (Finset.mem_filter.mp ha).2
    have hb' : supportMask b ∈ S := (Finset.mem_filter.mp hb).2
    have hc_nz := ((mem_designR_iff c).mp hc).1
    obtain ⟨i, hi1, hi2⟩ := hpair (supportMask a) ha' (supportMask b) hb'
    have ha0 : a i = 0 := by simpa [supportMask_apply] using hi1
    have hb0 : b i = 0 := by simpa [supportMask_apply] using hi2
    exact zmod3_add3_not_both_zero (a i) (b i) (c i) ha0 hb0 (hc_nz i) (congrFun hsum i)
  have honeD_twoR : ∀ {a b c : Fin 6 → ZMod 3},
      a ∈ D → b ∈ designR → c ∈ designR → a + b + c ≠ 0 := by
    intro a b c ha hb hc hsum
    have ha_wt : (Finset.univ.filter fun i : Fin 6 ↦ a i ≠ 0).card = 3 := by
      rw [← maskWeight_supportMask]
      exact hwt _ (Finset.mem_filter.mp ha).2
    exact no_zeroSum_oneW3_twoR ha_wt hb hc hsum
  intro x hx y hy z hz hxyz
  rw [Finset.mem_union] at hx hy hz
  rcases hx with hxD | hxR <;> rcases hy with hyD | hyR <;> rcases hz with hzD | hzR
  · have hx' : supportMask x ∈ S := (Finset.mem_filter.mp hxD).2
    have hy' : supportMask y ∈ S := (Finset.mem_filter.mp hyD).2
    have hz' : supportMask z ∈ S := (Finset.mem_filter.mp hzD).2
    have hcount : ∀ i : Fin 6,
        (if supportMask x i then 1 else 0) + (if supportMask y i then 1 else 0) +
          (if supportMask z i then 1 else 0) ≠ (1 : ℕ) := fun i ↦ by
      simpa [supportMask_apply] using zmod3_add3_not_single_nonzero (x i) (y i) (z i)
        (congrFun hxyz i)
    obtain ⟨hxy_m, hyz_m⟩ :=
      htriple (supportMask x) hx' (supportMask y) hy' (supportMask z) hz' hcount
    have hcoord : ∀ i : Fin 6, x i = y i ∧ y i = z i := fun i ↦ by
      have hmi1 : supportMask x i = supportMask y i := congrFun hxy_m i
      have hmi2 : supportMask y i = supportMask z i := congrFun hyz_m i
      by_cases hxi : x i = 0
      · have hfx : supportMask x i = false := by simp [hxi]
        have hfy : supportMask y i = false := hmi1.symm.trans hfx
        have hfz : supportMask z i = false := hmi2.symm.trans hfy
        have hyi : y i = 0 := by simpa [supportMask_apply] using hfy
        have hzi : z i = 0 := by simpa [supportMask_apply] using hfz
        exact ⟨hxi.trans hyi.symm, hyi.trans hzi.symm⟩
      · have htx : supportMask x i = true := by simp [hxi]
        have hty : supportMask y i = true := hmi1.symm.trans htx
        have htz : supportMask z i = true := hmi2.symm.trans hty
        have hyi : y i ≠ 0 := by simpa [supportMask_apply] using hty
        have hzi : z i ≠ 0 := by simpa [supportMask_apply] using htz
        exact zmod3_add3_eq_zero_iff (x i) (y i) (z i) hxi hyi hzi (congrFun hxyz i)
    exact ⟨funext fun i ↦ (hcoord i).1, funext fun i ↦ (hcoord i).2⟩
  · exact absurd hxyz (htwoD_oneR hxD hyD hzR)
  · exact absurd (by calc x + z + y = x + y + z := by ring
      _ = 0 := hxyz) (htwoD_oneR hxD hzD hyR)
  · exact absurd hxyz (honeD_twoR hxD hyR hzR)
  · exact absurd (by calc y + z + x = x + y + z := by ring
      _ = 0 := hxyz) (htwoD_oneR hyD hzD hxR)
  · exact absurd (by calc y + x + z = x + y + z := by ring
      _ = 0 := hxyz) (honeD_twoR hyD hxR hzR)
  · exact absurd (by calc z + x + y = x + y + z := by ring
      _ = 0 := hxyz) (honeD_twoR hzD hxR hyR)
  · have hx_nz := ((mem_designR_iff x).mp hxR).1
    have hy_nz := ((mem_designR_iff y).mp hyR).1
    have hz_nz := ((mem_designR_iff z).mp hzR).1
    have hcoord : ∀ i : Fin 6, x i = y i ∧ y i = z i := fun i ↦
      zmod3_add3_eq_zero_iff (x i) (y i) (z i) (hx_nz i) (hy_nz i) (hz_nz i) (congrFun hxyz i)
    exact ⟨funext fun i ↦ (hcoord i).1, funext fun i ↦ (hcoord i).2⟩

/-- `capA1 = designD ∪ designR` is a cap set in `Fin 6 → ZMod 3`. -/
theorem isCapSet_capA1 : capA1.IsCapSet := by
  rw [capA1_def, designD_def]
  exact isCapSet_designUnion designSupports weight_mem_designSupports
    designSupports_exists_both_false designSupports_no_single_true_triple

/-- `capA2 = designD' ∪ designR` is a cap set in `Fin 6 → ZMod 3`. -/
theorem isCapSet_capA2 : capA2.IsCapSet := by
  rw [capA2_def, designD'_def]
  exact isCapSet_designUnion designSupports' weight_mem_designSupports'
    designSupports'_exists_both_false designSupports'_no_single_true_triple

private lemma weight_ge_three_of_design_add_R {x y : Fin 6 → ZMod 3}
    (hx : (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card = 3)
    (hy : ∀ i : Fin 6, y i ≠ 0) :
    3 ≤ (Finset.univ.filter fun i : Fin 6 ↦ (x + y) i ≠ 0).card := by
  have hzero_card : (Finset.univ.filter fun i : Fin 6 ↦ x i = 0).card = 3 := by
    have hu := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
      (p := fun i ↦ x i ≠ 0)
    have hcongr : (Finset.univ.filter fun i : Fin 6 ↦ ¬ x i ≠ 0) =
        Finset.univ.filter fun i : Fin 6 ↦ x i = 0 := by
      ext i; simp
    rw [hcongr, hx, Finset.card_univ, Fintype.card_fin] at hu
    omega
  have hsub : (Finset.univ.filter fun i : Fin 6 ↦ x i = 0) ⊆
      Finset.univ.filter fun i : Fin 6 ↦ (x + y) i ≠ 0 := by
    intro i hi
    have hxi : x i = 0 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    simpa [hxi] using hy i
  exact hzero_card.symm.trans_le (Finset.card_le_card hsub)

private lemma add_notMem_capA0 {x y : Fin 6 → ZMod 3} (hx : x ∈ capA1) (hy : y ∈ capA2) :
    x + y ∉ capA0 := by
  rw [mem_capA1_iff] at hx
  rw [mem_capA2_iff] at hy
  rcases hx with hxD | hxR <;> rcases hy with hyD' | hyR
  · obtain ⟨i, j, hij, hi, hj⟩ := designSupports_diff_two_coords _
      ((mem_designD_iff x).mp hxD) _ ((mem_designD'_iff y).mp hyD')
    have hnz : ∀ k : Fin 6, supportMask x k ≠ supportMask y k → (x + y) k ≠ 0 := fun k hk ↦ by
      cases hx_k : supportMask x k <;> cases hy_k : supportMask y k
      · exact absurd (hx_k.trans hy_k.symm) hk
      · have hx0 : x k = 0 := by simpa [supportMask_apply] using hx_k
        have hy0 : y k ≠ 0 := by simpa [supportMask_apply] using hy_k
        simpa [hx0] using hy0
      · have hx0 : x k ≠ 0 := by simpa [supportMask_apply] using hx_k
        have hy0 : y k = 0 := by simpa [supportMask_apply] using hy_k
        simpa [hy0] using hx0
      · exact absurd (hx_k.trans hy_k.symm) hk
    have hsub : ({i, j} : Finset (Fin 6)) ⊆
        Finset.univ.filter fun k : Fin 6 ↦ (x + y) k ≠ 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      rcases hk with hki | hkj
      · rw [hki]; exact hnz i hi
      · rw [hkj]; exact hnz j hj
    have h2 : 2 ≤ (Finset.univ.filter fun k : Fin 6 ↦ (x + y) k ≠ 0).card := by
      have hpair : ({i, j} : Finset (Fin 6)).card = 2 := Finset.card_pair hij
      exact hpair.symm.trans_le (Finset.card_le_card hsub)
    rw [mem_capA0_iff]
    omega
  · have h3 := weight_ge_three_of_design_add_R (weight_mem_designD hxD)
      ((mem_designR_iff y).mp hyR).1
    rw [mem_capA0_iff]
    omega
  · rw [add_comm]
    have h3 := weight_ge_three_of_design_add_R (weight_mem_designD' hyD')
      ((mem_designR_iff x).mp hxR).1
    rw [mem_capA0_iff]
    omega
  · intro hA0
    rw [mem_capA0_iff] at hA0
    obtain ⟨hx_nz, hx_even⟩ := (mem_designR_iff x).mp hxR
    obtain ⟨hy_nz, hy_even⟩ := (mem_designR_iff y).mp hyR
    have hzero_card : (Finset.univ.filter fun i : Fin 6 ↦ (x + y) i = 0).card = 5 := by
      have hu := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
        (p := fun i ↦ (x + y) i ≠ 0)
      have hcongr : (Finset.univ.filter fun i : Fin 6 ↦ ¬ (x + y) i ≠ 0) =
          Finset.univ.filter fun i : Fin 6 ↦ (x + y) i = 0 := by
        ext i; simp
      rw [hcongr, hA0, Finset.card_univ, Fintype.card_fin] at hu
      omega
    have hdiff_eq : (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ y i) =
        Finset.univ.filter fun i : Fin 6 ↦ (x + y) i = 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
      exact (zmod3_add2_eq_zero_iff_ne (x i) (y i) (hx_nz i) (hy_nz i)).symm
    have hpar := countOnes_zmod2_eq_add_diff hx_nz hy_nz
    rw [hdiff_eq, hzero_card, even_cast_zmod2 hx_even, even_cast_zmod2 hy_even, zero_add] at hpar
    exact absurd hpar (by decide)

private lemma exists_add_eq_of_notMem_capA0 {z : Fin 6 → ZMod 3} (hz : z ∉ capA0) :
    ∃ x ∈ capA1, ∃ y ∈ capA2, x + y = z := by
  rw [mem_capA0_iff, ← maskWeight_supportMask] at hz
  have hwt_cases : maskWeight (supportMask z) = 0 ∨ 2 ≤ maskWeight (supportMask z) := by
    omega
  rcases hwt_cases with h0 | h2
  · have hz_zero : z = 0 := by
      ext i
      simp only [Pi.zero_apply]
      by_contra hne
      have hmem : i ∈ Finset.univ.filter fun j : Fin 6 ↦ supportMask z j = true := by
        simp [hne]
      have hpos : 0 < maskWeight (supportMask z) := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    let x : Fin 6 → ZMod 3 := fun _ ↦ 1
    let y : Fin 6 → ZMod 3 := fun _ ↦ 2
    have hxR : x ∈ designR := by
      rw [mem_designR_iff]
      refine ⟨fun _ ↦ by decide, ?_⟩
      have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ x i = 1) = Finset.univ := by
        ext i; simp [x]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      exact ⟨3, rfl⟩
    have hyR : y ∈ designR := by
      rw [mem_designR_iff]
      refine ⟨fun _ ↦ by decide, ?_⟩
      have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ y i = 1) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, y]; decide
      rw [hfilt, Finset.card_empty]
      exact ⟨0, rfl⟩
    refine ⟨x, (mem_capA1_iff x).mpr (Or.inr hxR), y, (mem_capA2_iff y).mpr (Or.inr hyR), ?_⟩
    rw [hz_zero]
    ext i
    simp only [Pi.add_apply, Pi.zero_apply, x, y]
    decide
  · obtain ⟨b₁, hb₁, b₂, hb₂, hcov⟩ := bool_cover_of_weight_ge_two (supportMask z) h2
    let x : Fin 6 → ZMod 3 := fun i ↦
      if b₁ i then (if b₂ i then (if z i = 0 then 1 else -z i) else z i) else 0
    let y : Fin 6 → ZMod 3 := fun i ↦
      if b₂ i then (if b₁ i then (if z i = 0 then 2 else -z i) else z i) else 0
    have hsup_x : supportMask x = b₁ := by
      ext i
      rcases hcov i with ⟨hdiff, _⟩
      cases h1 : b₁ i <;> cases h2 : b₂ i
      · simp [x, h1]
      · simp [x, h1]
      · have hne : b₁ i ≠ b₂ i := by simp [h1, h2]
        have hzm : z i ≠ 0 := by simpa [supportMask_apply] using hdiff hne
        simp [x, h1, h2, hzm]
      · by_cases hzi : z i = 0
        · simp [x, h1, h2, hzi]
        · have hnzi : -z i ≠ 0 := neg_ne_zero.mpr hzi
          simp [x, h1, h2, hzi, hnzi]
    have hsup_y : supportMask y = b₂ := by
      ext i
      rcases hcov i with ⟨hdiff, _⟩
      cases h1 : b₁ i <;> cases h2 : b₂ i
      · simp [y, h2]
      · have hne : b₁ i ≠ b₂ i := by simp [h1, h2]
        have hzm : z i ≠ 0 := by simpa [supportMask_apply] using hdiff hne
        simp [y, h1, h2, hzm]
      · simp [y, h2]
      · by_cases hzi : z i = 0
        · simp only [y, h1, h2, hzi, ↓reduceIte, supportMask_apply, ne_eq, decide_eq_true_eq]
          decide
        · have hnzi : -z i ≠ 0 := neg_ne_zero.mpr hzi
          simp [y, h1, h2, hzi, hnzi]
    have hsum : x + y = z := by
      ext i
      simp only [Pi.add_apply]
      rcases hcov i with ⟨_, hmem⟩
      cases h1 : b₁ i <;> cases h2 : b₂ i
      · have hzi : z i = 0 := by
          by_contra hne
          have hm : supportMask z i = true := by simp [hne]
          rcases hmem hm with h | h <;> simp [h1, h2] at h
        simp [x, y, h1, h2, hzi]
      · simp [x, y, h1, h2]
      · simp [x, y, h1, h2]
      · by_cases hzi : z i = 0
        · simp only [x, y, h1, h2, hzi, ↓reduceIte]
          decide
        · have hneg2 : ∀ a : ZMod 3, -a + -a = a := by decide
          simp [x, y, h1, h2, hzi, hneg2 (z i)]
    refine ⟨x, (mem_capA1_iff x).mpr (Or.inl ((mem_designD_iff x).mpr (hsup_x.symm ▸ hb₁))),
      y, (mem_capA2_iff y).mpr (Or.inl ((mem_designD'_iff y).mpr (hsup_y.symm ▸ hb₂))), hsum⟩

/-- Sumset characterization: `capA1 + capA2 = (Fin 6 → ZMod 3) \ capA0`. -/
theorem capA1_add_capA2 :
    ∀ z : Fin 6 → ZMod 3, (∃ x ∈ capA1, ∃ y ∈ capA2, x + y = z) ↔ z ∉ capA0 := by
  intro z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact add_notMem_capA0 hx hy
  · exact exists_add_eq_of_notMem_capA0

/-- The triple `(capA0, capA1, capA2)` in `Fin 6 → ZMod 3` is extendable. -/
theorem isExtendableCapTriple_design : Finset.IsExtendableCapTriple capA0 capA1 capA2 := by
  refine ⟨isCapSet_capA0, isCapSet_capA1, isCapSet_capA2, ?_, ?_⟩
  · intro x hx y hy z hz hsum
    have hwt_z : 3 ≤ (Finset.univ.filter fun i : Fin 6 ↦ z i ≠ 0).card := by
      rcases hz with hz1 | hz2
      · rcases (mem_capA1_iff z).mp hz1 with hzD | hzR
        · exact (weight_mem_designD hzD).ge
        · have hnz := ((mem_designR_iff z).mp hzR).1
          have h6 : (Finset.univ.filter fun i : Fin 6 ↦ z i ≠ 0).card = 6 := by
            have : (Finset.univ.filter fun i : Fin 6 ↦ z i ≠ 0) = Finset.univ := by
              ext i; simp [hnz i]
            rw [this, Finset.card_univ, Fintype.card_fin]
          omega
      · rcases (mem_capA2_iff z).mp hz2 with hzD' | hzR
        · exact (weight_mem_designD' hzD').ge
        · have hnz := ((mem_designR_iff z).mp hzR).1
          have h6 : (Finset.univ.filter fun i : Fin 6 ↦ z i ≠ 0).card = 6 := by
            have : (Finset.univ.filter fun i : Fin 6 ↦ z i ≠ 0) = Finset.univ := by
              ext i; simp [hnz i]
            rw [this, Finset.card_univ, Fintype.card_fin]
          omega
    have hzeq : z = -(x + y) := eq_neg_of_add_eq_zero_right hsum
    have hsub : (Finset.univ.filter fun i : Fin 6 ↦ z i ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0) ∪
        (Finset.univ.filter fun i : Fin 6 ↦ y i ≠ 0) := by
      intro i hi
      have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [hzeq, Pi.neg_apply, Pi.add_apply, neg_ne_zero] at hzi
      by_cases hxi : x i = 0
      · have hyi : y i ≠ 0 := by simpa [hxi] using hzi
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
    have hle : (Finset.univ.filter fun i : Fin 6 ↦ z i ≠ 0).card ≤
        (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0).card +
        (Finset.univ.filter fun i : Fin 6 ↦ y i ≠ 0).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [(mem_capA0_iff x).mp hx, (mem_capA0_iff y).mp hy] at hle
    omega
  · intro x hx y hy z hz hsum
    have hneg : -x ∈ capA0 := by
      rw [mem_capA0_iff] at hx ⊢
      have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ (-x) i ≠ 0) =
          Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0 := by
        ext i; simp
      rwa [hfilt]
    have hyz : y + z = -x := by
      apply add_eq_zero_iff_eq_neg.mp
      calc (y + z) + x = x + y + z := by ring
        _ = 0 := hsum
    exact (capA1_add_capA2 (-x)).mp ⟨y, hy, z, hz, hyz⟩ hneg

/-- Lemma : there exists an extendable collection `(A₀, A₁, A₂)` of cap
sets in `Fin 6 → ZMod 3` with `|A₀| = 12` and `|A₁| = |A₂| = 112`. -/
theorem exists_extendableCapTriple_dim6 :
    ∃ A₀ A₁ A₂ : Finset (Fin 6 → ZMod 3),
      Finset.IsExtendableCapTriple A₀ A₁ A₂ ∧
        A₀.card = 12 ∧ A₁.card = 112 ∧ A₂.card = 112 :=
  ⟨capA0, capA1, capA2, isExtendableCapTriple_design, card_capA0, card_capA1, card_capA2⟩

end CapSetAndSumset

end Papers.arxiv_2209_10045
