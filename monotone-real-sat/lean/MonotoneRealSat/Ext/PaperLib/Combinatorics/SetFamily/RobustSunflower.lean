-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/SetFamily/RobustSunflower.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`
-- (11 Dec 2026). License: Apache License 2.0 (see MonotoneRealSat/Ext/LICENSE-formal-papers-Apache-2.0.txt).
-- Modifications for Lean 4.37.0 / Mathlib v4.37.0: import paths `PaperLib.` -> `MonotoneRealSat.Ext.PaperLib.`;
-- any other change is marked `-- PORT:` on the line. Original declarations (namespace `PaperLib`) unchanged.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.UpperLower.Basic

import MonotoneRealSat.Ext.CslibFrontier.Foundations.BooleanAnalysis.Bernoulli -- PORT: path
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Sunflowers and Rao's Robust Sunflower Lemma

This module develops the theory of $r$-spread set families, $p$-biased product measures on finite
subsets, and $\varepsilon$-robust sunflowers on finite ground types `X : Type u`, and gives a
complete proof of Rao's robust sunflower lemma under standard Lean axioms.

## Main definitions

- `PaperLib.SetFamily.pBiasedWeight`, `PaperLib.SetFamily.pBiasedMeasure`,
  `PaperLib.SetFamily.cubeProb`: the $p$-biased product weight and measure on `Finset X`, and
  uniform hypercube probability on `X → Bool`.
- `PaperLib.SetFamily.starAt`, `PaperLib.SetFamily.linkAt`, `PaperLib.SetFamily.IsRSpread`:
  stars, links, and $r$-spread finite set families.
- `PaperLib.SetFamily.familyCore`: the common intersection $\bigcap_{S \in \mathcal{S}} S$ of a
  nonempty finite set family (defaulting to `∅` when `𝒮 = ∅`).
- `PaperLib.SetFamily.IsRobustSunflower`: $\varepsilon$-robust sunflowers under the uniform
  $(1/2)$-biased subset measure.

## Main results

- `PaperLib.SetFamily.pBiasedMeasure_half_eq_cubeProb`,
  `PaperLib.SetFamily.isRobustSunflower_iff_cubeProb`: identification of the $(1/2)$-biased
  subset measure with uniform Boolean-cube probability.
- `PaperLib.SetFamily.familyCore_eq_of_starAt_linkAt`: when the link `linkAt 𝒮 K` is $r$-spread
  for $r > 1$, the core of `starAt 𝒮 K` is `K`.
- `PaperLib.SetFamily.exists_robustSunflower_of_isRSpread`,
  `PaperLib.SetFamily.isRobustSunflower_of_isRSpread`: Rao's spreadness covering bound via
  iterative $p_0$-biased fragment reduction with sub-spread measures.
- `PaperLib.SetFamily.exists_robustSunflower_of_card_le`,
  `PaperLib.SetFamily.exists_robustSunflower_of_card_eq`,
  `PaperLib.SetFamily.exists_robustSunflower_general`: extraction of $\varepsilon$-robust
  sunflower subfamilies from large set families.

## References

- Anup Rao, *Coding for Sunflowers*, Approximation, Randomization, and Combinatorial Optimization
  (APPROX/RANDOM 2020), LIPIcs vol. 176, pp. 62:1–62:8, 2020,
  `doi:10.4230/LIPIcs.APPROX/RANDOM.2020.62`.
- Ryan Alweiss, Shachar Lovett, Kewen Wu, and Jiapeng Zhang, *Improved bounds for the sunflower
  lemma*, Annals of Mathematics **194** (2021), no. 3, 795–815,
  `doi:10.4007/annals.2021.194.3.5`.
-/

public section

namespace PaperLib

namespace SetFamily

open scoped BigOperators

/-! ### 1. $p$-biased product measures on `Finset X` and uniform Boolean-cube probability -/

section PBiased

/-- The $p$-biased product weight $p^{|W|} (1 - p)^{|X| - |W|}$ of a subset `W : Finset X`. -/
noncomputable def pBiasedWeight {X : Type*} [Fintype X] (p : ℝ) (W : Finset X) : ℝ :=
  p ^ W.card * (1 - p) ^ (Fintype.card X - W.card)

/-- The $p$-biased product measure of an event `E : Set (Finset X)` on `Finset X`. -/
noncomputable def pBiasedMeasure {X : Type*} [Fintype X] (p : ℝ) (E : Set (Finset X)) : ℝ :=
  by classical exact ∑ W : Finset X with W ∈ E, pBiasedWeight p W

/-- Uniform probability of a predicate `P` over the Boolean hypercube `X → Bool`. -/
noncomputable def cubeProb {X : Type*} [Fintype X] (P : (X → Bool) → Prop) : ℝ :=
  by classical exact ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ Fintype.card X

/-- Equivalence between subsets `Finset X` and Boolean indicator masks `X → Bool`. -/
private noncomputable def finsetMaskEquiv (X : Type*) [Fintype X] : Finset X ≃ (X → Bool) where
  toFun W i := by classical exact decide (i ∈ W)
  invFun s := Finset.univ.filter fun i ↦ s i = true
  left_inv W := by classical ext i; simp
  right_inv s := by classical funext i; simp

private lemma weight_finsetMaskEquiv {X : Type*} [Fintype X] (W : Finset X) :
    Cslib.BitString.weight (finsetMaskEquiv X W) = W.card := by
  classical
  change (Finset.univ.filter fun i ↦ decide (i ∈ W) = true).card = W.card
  congr 1; ext i; simp

private lemma pBiasedWeight_eq_bernoulliWeight {X : Type*} [Fintype X] (p : ℝ) (W : Finset X) :
    pBiasedWeight p W = Cslib.BitString.bernoulliWeight p (finsetMaskEquiv X W) := by
  rw [Cslib.BitString.bernoulliWeight_eq_pow_mul_pow, weight_finsetMaskEquiv, pBiasedWeight]

private lemma pBiasedMeasure_eq_bernoulliAverage {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (E : Set (Finset X)) [DecidablePred (· ∈ E)] :
    pBiasedMeasure p E = Cslib.BitString.bernoulliAverage p
      (fun s : X → Bool ↦ if (finsetMaskEquiv X).symm s ∈ E then (1 : ℝ) else 0) := by
  classical
  unfold pBiasedMeasure Cslib.BitString.bernoulliAverage
  rw [Finset.sum_filter, ← (finsetMaskEquiv X).sum_comp]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  dsimp only
  rw [Equiv.symm_apply_apply, pBiasedWeight_eq_bernoulliWeight]
  split_ifs <;> ring

/-- Nonnegativity of `pBiasedWeight` for `p ∈ [0, 1]`. -/
theorem pBiasedWeight_nonneg {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (W : Finset X) : 0 ≤ pBiasedWeight p W :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

/-- The $p$-biased weights over all subsets of `X` sum to `1`. -/
theorem sum_pBiasedWeight_eq_one {X : Type*} [Fintype X] (p : ℝ) :
    ∑ W : Finset X, pBiasedWeight p W = 1 := by
  classical
  have h := Cslib.BitString.bernoulliAverage_const (ι := X) p 1
  unfold Cslib.BitString.bernoulliAverage at h
  rw [← (finsetMaskEquiv X).sum_comp] at h
  simpa [pBiasedWeight_eq_bernoulliWeight] using h

/-- Nonnegativity of `pBiasedMeasure` for `p ∈ [0, 1]`. -/
theorem pBiasedMeasure_nonneg {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (E : Set (Finset X)) : 0 ≤ pBiasedMeasure p E := by
  classical exact Finset.sum_nonneg fun W _ ↦ pBiasedWeight_nonneg hp W

/-- Monotonicity of `pBiasedMeasure` with respect to event inclusion. -/
theorem pBiasedMeasure_mono {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {E₁ E₂ : Set (Finset X)} (h : E₁ ⊆ E₂) :
    pBiasedMeasure p E₁ ≤ pBiasedMeasure p E₂ := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun W hW ↦ ?_) fun W _ _ ↦ pBiasedWeight_nonneg hp W
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ W, h (Finset.mem_filter.mp hW).2⟩

/-- Upper bound `pBiasedMeasure p E ≤ 1` for `p ∈ [0, 1]`. -/
theorem pBiasedMeasure_le_one {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (E : Set (Finset X)) : pBiasedMeasure p E ≤ 1 := by
  classical
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun W _ _ ↦ pBiasedWeight_nonneg hp W).trans_eq (sum_pBiasedWeight_eq_one p)

/-- Measure of the empty event is `0`. -/
@[simp]
theorem pBiasedMeasure_empty {X : Type*} [Fintype X] (p : ℝ) :
    pBiasedMeasure p (∅ : Set (Finset X)) = 0 := by classical simp [pBiasedMeasure]

/-- Complement rule for `pBiasedMeasure`. -/
theorem pBiasedMeasure_compl {X : Type*} [Fintype X] (p : ℝ) (E : Set (Finset X)) :
    pBiasedMeasure p Eᶜ = 1 - pBiasedMeasure p E := by
  unfold pBiasedMeasure
  simp only [Finset.sum_filter]
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← sum_pBiasedWeight_eq_one (X := X) p]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  by_cases hW : W ∈ E <;> simp [hW]

/-- Union coupling for `pBiasedMeasure`: sampling at rate `p + q - p * q` is equivalent to taking
the union of independent `p`-biased and `q`-biased subsets. -/
theorem pBiasedMeasure_union_coupling {X : Type*} [Fintype X] [DecidableEq X]
    (p q : ℝ) (E : Set (Finset X)) :
    pBiasedMeasure (p + q - p * q) E =
      ∑ R₀ : Finset X, pBiasedWeight p R₀ * pBiasedMeasure q {W' : Finset X | R₀ ∪ W' ∈ E} := by
  classical
  rw [pBiasedMeasure_eq_bernoulliAverage, ← Cslib.BitString.bernoulliAverage_union]
  unfold Cslib.BitString.bernoulliAverage
  rw [← (finsetMaskEquiv X).sum_comp]
  refine Finset.sum_congr rfl fun R₀ _ ↦ ?_
  rw [← pBiasedWeight_eq_bernoulliWeight]; congr 1
  rw [pBiasedMeasure_eq_bernoulliAverage]; unfold Cslib.BitString.bernoulliAverage
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hUnion : (finsetMaskEquiv X).symm (fun i ↦ finsetMaskEquiv X R₀ i || s i) =
      R₀ ∪ (finsetMaskEquiv X).symm s := by ext i; simp [finsetMaskEquiv]
  simp [hUnion]

/-- Monotonicity of `pBiasedMeasure` in `p ∈ [0, 1]` for upper sets `E`. -/
theorem monotoneOn_pBiasedMeasure {X : Type*} [Fintype X]
    {E : Set (Finset X)} (hUp : IsUpperSet E) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : p ≤ q) :
    pBiasedMeasure p E ≤ pBiasedMeasure q E := by
  classical
  let f : (X → Bool) → ℝ := fun s ↦ if (finsetMaskEquiv X).symm s ∈ Eᶜ then 1 else 0
  have hAnti : Antitone f := fun s₁ s₂ hs ↦ by
    have hSub : (finsetMaskEquiv X).symm s₁ ⊆ (finsetMaskEquiv X).symm s₂ := fun i hi ↦ by
      have hi1 : s₁ i = true := by simpa [finsetMaskEquiv] using hi
      simpa [finsetMaskEquiv] using Bool.eq_true_of_true_le (hi1 ▸ hs i)
    dsimp only [f]; split_ifs with h2 h1 h1
    · exact le_rfl
    · exact absurd (fun hE1 ↦ h2 (hUp hSub hE1)) h1
    · exact zero_le_one
    · exact le_rfl
  have hLe := Cslib.BitString.bernoulliAverage_le_bernoulliAverage_of_antitone hAnti hp.1 hpq hq.2
  rw [← pBiasedMeasure_eq_bernoulliAverage q Eᶜ,
    ← pBiasedMeasure_eq_bernoulliAverage p Eᶜ,
    pBiasedMeasure_compl, pBiasedMeasure_compl] at hLe
  linarith

/-- Explicit finite-counting ratio for `cubeProb` under any `DecidablePred P`. -/
theorem cubeProb_eq_card_filter_div {X : Type*} [Fintype X] [DecidableEq X]
    (P : (X → Bool) → Prop) [DecidablePred P] :
    cubeProb P = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ Fintype.card X := by
  unfold cubeProb
  congr 2
  exact congrArg Finset.card (by ext x; simp)

/-- Congruence for `cubeProb` under pointwise equivalence of predicates. -/
theorem cubeProb_congr {X : Type*} [Fintype X] {P Q : (X → Bool) → Prop}
    (h : ∀ x, P x ↔ Q x) : cubeProb P = cubeProb Q := by
  unfold cubeProb
  congr 2
  exact congrArg Finset.card (by ext x; simp [h x])

/-- The $(1/2)$-biased product measure on `Finset X` equals the uniform hypercube probability on
`X → Bool` via indicator subsets. -/
theorem pBiasedMeasure_half_eq_cubeProb {X : Type*} [Fintype X] (P : Finset X → Prop) :
    pBiasedMeasure (1 / 2) {W : Finset X | P W} =
      cubeProb (fun x : X → Bool ↦ P (Finset.univ.filter fun i ↦ x i = true)) := by
  classical
  unfold pBiasedMeasure cubeProb
  have hWeight : ∀ W : Finset X, pBiasedWeight (1 / 2) W = ((2 : ℝ) ^ Fintype.card X)⁻¹ :=
    fun W ↦ by
    unfold pBiasedWeight
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← pow_add,
      Nat.add_sub_of_le (Finset.card_le_univ W), one_div, inv_pow]
  simp_rw [hWeight]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; congr 1; norm_cast
  refine Finset.card_bij' (fun W _ i ↦ decide (i ∈ W))
    (fun x _ ↦ Finset.univ.filter fun i ↦ x i = true)
    (fun W hW ↦ ?_) (fun x hx ↦ ?_) (fun W _ ↦ by ext i; simp) (fun x _ ↦ by funext i; simp)
  · simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at hW ⊢
    convert hW; ext i; simp
  · simpa only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] using hx

end PBiased

/-! ### 2. Stars, links, and $r$-spread set families -/

section Spread

/-- The star $\mathcal{S}[K] := \{S \in \mathcal{S} \mid K \subseteq S\}$ of a finite set family at
`K`. -/
def starAt {X : Type*} [DecidableEq X] (𝒮 : Finset (Finset X)) (K : Finset X) :
    Finset (Finset X) :=
  𝒮.filter (K ⊆ ·)

/-- Membership in `starAt 𝒮 K`. -/
@[simp]
theorem mem_starAt {X : Type*} [DecidableEq X] {𝒮 : Finset (Finset X)} {K S : Finset X} :
    S ∈ starAt 𝒮 K ↔ S ∈ 𝒮 ∧ K ⊆ S :=
  Finset.mem_filter

/-- Every star is a subfamily of `𝒮`. -/
theorem starAt_subset {X : Type*} [DecidableEq X] (𝒮 : Finset (Finset X)) (K : Finset X) :
    starAt 𝒮 K ⊆ 𝒮 :=
  Finset.filter_subset _ 𝒮

/-- The star at `∅` is the entire family `𝒮`. -/
@[simp]
theorem starAt_empty {X : Type*} [DecidableEq X] (𝒮 : Finset (Finset X)) :
    starAt 𝒮 ∅ = 𝒮 := by
  ext S
  simp

/-- The link $\mathcal{S}(K) := \{S \setminus K \mid S \in \mathcal{S},\; K \subseteq S\}$ of a
finite set family at `K`. -/
def linkAt {X : Type*} [DecidableEq X] (𝒮 : Finset (Finset X)) (K : Finset X) :
    Finset (Finset X) :=
  (starAt 𝒮 K).image (· \ K)

/-- Membership in `linkAt 𝒮 K`: `P ∈ linkAt 𝒮 K` iff `Disjoint P K` and `P ∪ K ∈ 𝒮`. -/
theorem mem_linkAt {X : Type*} [DecidableEq X] {𝒮 : Finset (Finset X)} {K P : Finset X} :
    P ∈ linkAt 𝒮 K ↔ Disjoint P K ∧ P ∪ K ∈ 𝒮 := by
  unfold linkAt
  rw [Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨hS𝒮, hKS⟩ := mem_starAt.mp hS
    exact ⟨Finset.sdiff_disjoint, (Finset.sdiff_union_of_subset hKS).symm ▸ hS𝒮⟩
  · rintro ⟨hDisj, hMem⟩
    exact ⟨P ∪ K, mem_starAt.mpr ⟨hMem, Finset.subset_union_right⟩,
      Finset.union_sdiff_cancel_right hDisj⟩

/-- Every member of `linkAt 𝒮 K` is disjoint from `K`. -/
theorem disjoint_of_mem_linkAt {X : Type*} [DecidableEq X] {𝒮 : Finset (Finset X)}
    {K P : Finset X} (h : P ∈ linkAt 𝒮 K) : Disjoint P K :=
  (mem_linkAt.mp h).1

/-- The link `linkAt 𝒮 K` has the same cardinality as the star `starAt 𝒮 K`. -/
theorem card_linkAt {X : Type*} [DecidableEq X] (𝒮 : Finset (Finset X)) (K : Finset X) :
    (linkAt 𝒮 K).card = (starAt 𝒮 K).card := by
  unfold linkAt
  refine Finset.card_image_of_injOn fun S₁ h₁ S₂ h₂ hEq ↦ ?_
  have hK₁ : K ⊆ S₁ := (mem_starAt.mp h₁).2
  have hK₂ : K ⊆ S₂ := (mem_starAt.mp h₂).2
  calc S₁ = S₁ \ K ∪ K := (Finset.sdiff_union_of_subset hK₁).symm
    _ = S₂ \ K ∪ K := by rw [hEq]
    _ = S₂ := Finset.sdiff_union_of_subset hK₂

/-- Taking the link at `∅` leaves `𝒮` unchanged. -/
@[simp]
theorem linkAt_empty {X : Type*} [DecidableEq X] (𝒮 : Finset (Finset X)) :
    linkAt 𝒮 ∅ = 𝒮 := by
  ext S
  simp [mem_linkAt]

/-- For disjoint `K` and `Y`, the star at `Y` inside `linkAt 𝒮 K` has the same cardinality as
`starAt 𝒮 (K ∪ Y)`. -/
theorem card_starAt_linkAt_of_disjoint {X : Type*} [DecidableEq X]
    (𝒮 : Finset (Finset X)) {K Y : Finset X} (hDisj : Disjoint K Y) :
    (starAt (linkAt 𝒮 K) Y).card = (starAt 𝒮 (K ∪ Y)).card := by
  refine Finset.card_bij (fun P _ ↦ P ∪ K)
    (fun P hP ↦ ?_)
    (fun P₁ h₁ P₂ h₂ hEq ↦ ?_)
    (fun S hS ↦ ?_)
  · obtain ⟨hPLink, hYP⟩ := mem_starAt.mp hP
    obtain ⟨_, hPKMem⟩ := mem_linkAt.mp hPLink
    exact mem_starAt.mpr ⟨hPKMem, Finset.union_subset Finset.subset_union_right
      (hYP.trans Finset.subset_union_left)⟩
  · have hD₁ := disjoint_of_mem_linkAt (mem_starAt.mp h₁).1
    have hD₂ := disjoint_of_mem_linkAt (mem_starAt.mp h₂).1
    calc P₁ = (P₁ ∪ K) \ K := (Finset.union_sdiff_cancel_right hD₁).symm
      _ = (P₂ ∪ K) \ K := by rw [hEq]
      _ = P₂ := Finset.union_sdiff_cancel_right hD₂
  · obtain ⟨hSMem, hKYS⟩ := mem_starAt.mp hS
    have hKS : K ⊆ S := Finset.subset_union_left.trans hKYS
    have hYSdiff : Y ⊆ S \ K := by
      intro y hy
      exact Finset.mem_sdiff.mpr ⟨hKYS (Finset.mem_union_right _ hy),
        Finset.disjoint_right.mp hDisj hy⟩
    refine ⟨S \ K, mem_starAt.mpr ⟨mem_linkAt.mpr ⟨Finset.sdiff_disjoint, ?_⟩, hYSdiff⟩,
      Finset.sdiff_union_of_subset hKS⟩
    rwa [Finset.sdiff_union_of_subset hKS]

/-- A finite set family `𝒮` is *$r$-spread* if `r > 0`, `𝒮` is nonempty, and every subset `Y` is
contained in at most `r⁻¹ ^ Y.card * 𝒮.card` members of `𝒮`. -/
def IsRSpread {X : Type*} [DecidableEq X] (r : ℝ) (𝒮 : Finset (Finset X)) : Prop :=
  0 < r ∧ 𝒮.Nonempty ∧ ∀ Y : Finset X, ((starAt 𝒮 Y).card : ℝ) ≤ r⁻¹ ^ Y.card * (𝒮.card : ℝ)

end Spread

/-! ### 3. Family cores and $\varepsilon$-robust sunflowers -/

section CoreAndDef

/-- The common intersection $\bigcap_{S \in \mathcal{S}} S$ of a nonempty finite family
`𝒮 : Finset (Finset X)`, defaulting to `∅` when `𝒮 = ∅`. -/
noncomputable def familyCore {X : Type*} [DecidableEq X] (𝒮 : Finset (Finset X)) : Finset X :=
  if h : 𝒮.Nonempty then h.choose.filter (fun x ↦ ∀ S ∈ 𝒮, x ∈ S) else ∅

/-- The family core of the empty family is `∅`. -/
@[simp]
theorem familyCore_empty {X : Type*} [DecidableEq X] :
    familyCore (∅ : Finset (Finset X)) = ∅ := by
  simp [familyCore]

/-- Membership characterization for `familyCore`: an element belongs to `familyCore 𝒮` iff
`𝒮` is nonempty and every member of `𝒮` contains it. -/
theorem mem_familyCore_iff {X : Type*} [DecidableEq X] {𝒮 : Finset (Finset X)} {x : X} :
    x ∈ familyCore 𝒮 ↔ 𝒮.Nonempty ∧ ∀ S ∈ 𝒮, x ∈ S := by
  unfold familyCore
  split_ifs with h
  · simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, hx⟩ ↦ ⟨h, hx⟩, fun ⟨_, hx⟩ ↦ ⟨hx h.choose h.choose_spec, hx⟩⟩
  · simp [h]

/-- Every member of `𝒮` contains `familyCore 𝒮`. -/
theorem familyCore_subset_of_mem {X : Type*} [DecidableEq X]
    {𝒮 : Finset (Finset X)} {S : Finset X} (hS : S ∈ 𝒮) :
    familyCore 𝒮 ⊆ S :=
  fun _ hx ↦ (mem_familyCore_iff.mp hx).2 S hS

/-- If the link `linkAt 𝒮 K` is `r`-spread for some `r > 1`, then the family core of the star
`starAt 𝒮 K` equals `K`. -/
theorem familyCore_eq_of_starAt_linkAt {X : Type*} [DecidableEq X]
    {𝒮 : Finset (Finset X)} {K : Finset X} {r : ℝ}
    (hr : 1 < r) (hLink : IsRSpread r (linkAt 𝒮 K)) :
    familyCore (starAt 𝒮 K) = K := by
  have hNeLink : (linkAt 𝒮 K).Nonempty := hLink.2.1
  have hNeStar : (starAt 𝒮 K).Nonempty := by
    rw [← Finset.card_pos, ← card_linkAt]
    exact hNeLink.card_pos
  ext x
  rw [mem_familyCore_iff]
  refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun hxK ↦ ⟨hNeStar, fun S hS ↦ (mem_starAt.mp hS).2 hxK⟩⟩
  by_contra hxK
  have hStarAll : starAt (linkAt 𝒮 K) {x} = linkAt 𝒮 K := by
    refine Finset.Subset.antisymm (starAt_subset _ _) fun P hP ↦ ?_
    refine mem_starAt.mpr ⟨hP, Finset.singleton_subset_iff.mpr ?_⟩
    obtain ⟨_, hMem⟩ := mem_linkAt.mp hP
    have hSub : x ∈ P ∪ K := hx (P ∪ K) (mem_starAt.mpr ⟨hMem, Finset.subset_union_right⟩)
    exact (Finset.mem_union.mp hSub).resolve_right hxK
  have hSpread := hLink.2.2 {x}
  rw [hStarAll, Finset.card_singleton, pow_one] at hSpread
  have hPos : (0 : ℝ) < ((linkAt 𝒮 K).card : ℝ) := by exact_mod_cast hNeLink.card_pos
  have hLeInv : 1 ≤ r⁻¹ := le_of_mul_le_mul_right (by simpa using hSpread) hPos
  have hInvLt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  linarith

/-- A finite family `𝒮 : Finset (Finset X)` is an *`ε`-robust sunflower* if `2 ≤ 𝒮.card` and a
uniform random subset `W ⊆ X` contains some petal `S \ familyCore 𝒮` (`S ∈ 𝒮`) with
probability at least `1 - ε`. -/
def IsRobustSunflower {X : Type*} [Fintype X] [DecidableEq X]
    (ε : ℝ) (𝒮 : Finset (Finset X)) : Prop :=
  2 ≤ 𝒮.card ∧
    1 - ε ≤ pBiasedMeasure (1 / 2) {W : Finset X | ∃ S ∈ 𝒮, S \ familyCore 𝒮 ⊆ W}

/-- Characterization of `IsRobustSunflower`. -/
theorem isRobustSunflower_iff {X : Type*} [Fintype X] [DecidableEq X]
    {ε : ℝ} {𝒮 : Finset (Finset X)} :
    IsRobustSunflower ε 𝒮 ↔
      2 ≤ 𝒮.card ∧
        1 - ε ≤ pBiasedMeasure (1 / 2) {W : Finset X | ∃ S ∈ 𝒮, S \ familyCore 𝒮 ⊆ W} :=
  Iff.rfl

/-- Monotonicity of `IsRobustSunflower` in the error parameter `ε`. -/
theorem IsRobustSunflower.mono_eps {X : Type*} [Fintype X] [DecidableEq X]
    {ε₁ ε₂ : ℝ} {𝒮 : Finset (Finset X)} (hε : ε₁ ≤ ε₂) (h : IsRobustSunflower ε₁ 𝒮) :
    IsRobustSunflower ε₂ 𝒮 :=
  ⟨h.1, by linarith [h.2]⟩

/-- Every `ε`-robust sunflower has cardinality at least `2`. -/
theorem IsRobustSunflower.card_ge_two {X : Type*} [Fintype X] [DecidableEq X]
    {ε : ℝ} {𝒮 : Finset (Finset X)} (h : IsRobustSunflower ε 𝒮) : 2 ≤ 𝒮.card :=
  h.1

/-- Boolean-cube probability characterization of `IsRobustSunflower`. -/
theorem isRobustSunflower_iff_cubeProb {X : Type*} [Fintype X] [DecidableEq X]
    {ε : ℝ} {𝒮 : Finset (Finset X)} :
    IsRobustSunflower ε 𝒮 ↔
      2 ≤ 𝒮.card ∧
        1 - ε ≤ cubeProb (fun x : X → Bool ↦ ∃ S ∈ 𝒮, ∀ i ∈ S \ familyCore 𝒮, x i = true) := by
  rw [isRobustSunflower_iff, pBiasedMeasure_half_eq_cubeProb]
  refine and_congr_right fun _ ↦ ?_
  rw [cubeProb_congr fun x ↦ ?_]
  simp [Finset.subset_iff]

end CoreAndDef

/-! ### 4. Rao's robust sunflower lemma via sub-spread measures -/

section RaoLemma

private noncomputable def alphaSeq (j : ℕ) : ℝ := 1 - (2⁻¹ : ℝ) ^ (j + 1)

private noncomputable def deltaSeq (j : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (j + 1)

private lemma deltaSeq_pos (j : ℕ) : 0 < deltaSeq j := by unfold deltaSeq; positivity

private lemma deltaSeq_succ_le_quarter (j : ℕ) : deltaSeq (j + 1) ≤ 1 / 4 := by
  unfold deltaSeq
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
    (show 2 ≤ j + 1 + 1 by omega)).trans_eq (by norm_num)

private lemma half_le_alphaSeq (j : ℕ) : (1 / 2 : ℝ) ≤ alphaSeq j := by
  unfold alphaSeq
  linarith [pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by positivity) (by norm_num)
    (by omega : 1 ≤ j + 1)]

private lemma alphaSeq_pos (j : ℕ) : 0 < alphaSeq j := by linarith [half_le_alphaSeq j]

private lemma alphaSeq_le_one (j : ℕ) : alphaSeq j ≤ 1 := by
  unfold alphaSeq; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) (j + 1)]

private lemma one_sub_deltaSeq_succ (j : ℕ) : 1 - deltaSeq (j + 1) = alphaSeq (j + 1) := rfl

private lemma alphaSeq_le_alphaSeq_succ_sq (j : ℕ) :
    alphaSeq j ≤ alphaSeq (j + 1) * alphaSeq (j + 1) := by
  unfold alphaSeq
  have hEq : 2 * (2⁻¹ : ℝ) ^ (j + 1 + 1) = (2⁻¹ : ℝ) ^ (j + 1) := by rw [pow_succ']; ring
  nlinarith [sq_nonneg ((2⁻¹ : ℝ) ^ (j + 1 + 1))]

private def IsSubSpreadMeasure {X : Type*} [Fintype X] [DecidableEq X]
    (α q₀ : ℝ) (j : ℕ) (μ : Finset X → ℝ) : Prop :=
  (∀ A : Finset X, 0 ≤ μ A) ∧ (∑ A : Finset X, μ A = 1) ∧
  (∀ A : Finset X, μ A ≠ 0 → A.card ≤ 2 ^ j - 1) ∧
  (∀ T : Finset X, ∑ A : Finset X with T ⊆ A, μ A ≤ q₀ ^ T.card / α)

private noncomputable def canonMem {X : Type*} (ℱ : Finset (Finset X)) (Z : Finset X) : Finset X :=
  by classical exact if h : ∃ S ∈ ℱ, S ⊆ Z then h.choose else ∅

private lemma canonMem_mem {X : Type*} {ℱ : Finset (Finset X)} {Z : Finset X}
    (h : ∃ S ∈ ℱ, S ⊆ Z) : canonMem ℱ Z ∈ ℱ := by
  classical simp only [canonMem, h, ↓reduceDIte]; exact h.choose_spec.1

private lemma canonMem_subset {X : Type*} {ℱ : Finset (Finset X)} {Z : Finset X}
    (h : ∃ S ∈ ℱ, S ⊆ Z) : canonMem ℱ Z ⊆ Z := by
  classical simp only [canonMem, h, ↓reduceDIte]; exact h.choose_spec.2

private def smallFrag {X : Type*} [DecidableEq X]
    (ℱ : Finset (Finset X)) (j : ℕ) (R₀ : Finset X) : Finset (Finset X) :=
  (ℱ.image (· \ R₀)).filter fun T ↦ T.card ≤ 2 ^ j - 1

private noncomputable def badFrag {X : Type*} [Fintype X] [DecidableEq X]
    (ℱ : Finset (Finset X)) (j : ℕ) (R₀ : Finset X) : Finset (Finset X) := by
  classical
  exact Finset.univ.filter fun T ↦
    Disjoint R₀ T ∧ 2 ^ j ≤ T.card ∧ (∃ S ∈ ℱ, S ⊆ R₀ ∪ T) ∧ T = canonMem ℱ (R₀ ∪ T) \ R₀

private lemma cover_of_smallFrag_union_badFrag {X : Type*} [Fintype X] [DecidableEq X]
    (ℱ : Finset (Finset X)) (j : ℕ) (R₀ : Finset X) :
    ∀ S ∈ ℱ, ∃ U ∈ smallFrag ℱ j R₀ ∪ badFrag ℱ j R₀, U ⊆ S := fun S hS ↦ by
  let ℱS : Finset (Finset X) := (ℱ.filter fun S' ↦ S' ⊆ R₀ ∪ S).image (· \ R₀)
  obtain ⟨T, hTMem, hTMin⟩ := Finset.exists_min_image ℱS Finset.card
    ⟨S \ R₀, Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.subset_union_right⟩, rfl⟩⟩
  obtain ⟨S', hS'Filt, rfl⟩ := Finset.mem_image.mp hTMem
  obtain ⟨hS'ℱ, hS'Sub⟩ := Finset.mem_filter.mp hS'Filt
  have hTSubS : S' \ R₀ ⊆ S := fun x hx ↦
    (Finset.mem_union.mp (hS'Sub (Finset.mem_sdiff.mp hx).1)).resolve_left
      (Finset.mem_sdiff.mp hx).2
  by_cases hSmall : (S' \ R₀).card ≤ 2 ^ j - 1
  · exact ⟨S' \ R₀, Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hS'ℱ, hSmall⟩), hTSubS⟩
  · have hCardGe : 2 ^ j ≤ (S' \ R₀).card := by have := Nat.one_le_two_pow (n := j); omega
    have hZ : ∃ R ∈ ℱ, R ⊆ R₀ ∪ (S' \ R₀) := ⟨S', hS'ℱ, fun x hx ↦ by
      by_cases hxR₀ : x ∈ R₀
      · exact Finset.mem_union_left _ hxR₀
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxR₀⟩)⟩
    have hCanonEq : S' \ R₀ = canonMem ℱ (R₀ ∪ (S' \ R₀)) \ R₀ := by
      set Sstar := canonMem ℱ (R₀ ∪ (S' \ R₀))
      have hSubT : Sstar \ R₀ ⊆ S' \ R₀ := fun x hx ↦
        (Finset.mem_union.mp (canonMem_subset hZ (Finset.mem_sdiff.mp hx).1)).resolve_left
          (Finset.mem_sdiff.mp hx).2
      have hSstarInℱ : Sstar \ R₀ ∈ ℱS := Finset.mem_image.mpr ⟨Sstar, Finset.mem_filter.mpr
        ⟨canonMem_mem hZ, (canonMem_subset hZ).trans (Finset.union_subset_union_right hTSubS)⟩, rfl⟩
      exact (Finset.eq_of_subset_of_card_le hSubT (hTMin _ hSstarInℱ)).symm
    refine ⟨S' \ R₀, Finset.mem_union_right _ ?_, hTSubS⟩
    unfold badFrag
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.disjoint_sdiff, hCardGe, hZ, hCanonEq⟩

private lemma pBiasedWeight_mul_pow_le_union {X : Type*} [Fintype X] [DecidableEq X]
    {q p₀ : ℝ} (hq : 0 < q) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) {W T : Finset X}
    (hDisj : Disjoint W T) :
    pBiasedWeight p₀ W * q ^ T.card ≤ pBiasedWeight p₀ (W ∪ T) * (q / p₀) ^ T.card := by
  have hCardU : (W ∪ T).card = W.card + T.card := Finset.card_union_of_disjoint hDisj
  have hLeUniv : (W ∪ T).card ≤ Fintype.card X := Finset.card_le_univ _
  have hSub : Fintype.card X - W.card = (Fintype.card X - (W ∪ T).card) + T.card := by omega
  have hqEq : q ^ T.card = p₀ ^ T.card * (q / p₀) ^ T.card := by
    rw [← mul_pow, mul_div_cancel₀ q hp₀.1.ne']
  rw [show pBiasedWeight p₀ W * q ^ T.card =
      pBiasedWeight p₀ (W ∪ T) * (1 - p₀) ^ T.card * (q / p₀) ^ T.card by
    unfold pBiasedWeight; rw [hSub, hCardU, hqEq, pow_add, pow_add]; ring]
  have hPowLe : (1 - p₀) ^ T.card ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp₀.2) (by linarith [hp₀.1])
  have hWNonneg : 0 ≤ pBiasedWeight p₀ (W ∪ T) := pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ (W ∪ T)
  have hRatioNonneg : 0 ≤ (q / p₀) ^ T.card := pow_nonneg (div_nonneg hq.le hp₀.1.le) _
  calc pBiasedWeight p₀ (W ∪ T) * (1 - p₀) ^ T.card * (q / p₀) ^ T.card
      ≤ pBiasedWeight p₀ (W ∪ T) * 1 * (q / p₀) ^ T.card := by gcongr
    _ = pBiasedWeight p₀ (W ∪ T) * (q / p₀) ^ T.card := by ring

private lemma j_add_two_le_two_pow_succ (j : ℕ) : j + 2 ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih => have := Nat.one_le_two_pow (n := j + 1); rw [pow_succ']; omega

private lemma bad_exp_bound (j : ℕ) :
    (2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j) * 2 ≤ (deltaSeq (j + 1)) ^ 2 := by
  have hPowPos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have hEq1 : (2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j) * 2 =
      (1 / 4 : ℝ) ^ (2 ^ (j + 1)) := by
    calc (2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j) * 2
        = (2 : ℝ) ^ (2 ^ (j + 1) - 1 + 1) * (1 / 64 : ℝ) ^ (2 ^ j) := by rw [pow_succ']; ring
      _ = ((2 : ℝ) ^ 2 * (1 / 64 : ℝ)) ^ (2 ^ j) := by
          rw [Nat.sub_add_cancel hPowPos, pow_succ', pow_mul, ← mul_pow]
      _ = ((1 / 4 : ℝ) ^ 2) ^ (2 ^ j) := by norm_num
      _ = (1 / 4 : ℝ) ^ (2 ^ (j + 1)) := by rw [← pow_mul, ← pow_succ']
  have hEq3 : (deltaSeq (j + 1)) ^ 2 = (1 / 4 : ℝ) ^ (j + 2) := by
    unfold deltaSeq; rw [← pow_mul, mul_comm (j + 2) 2, pow_mul]; norm_num
  rw [hEq1, hEq3]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (j_add_two_le_two_pow_succ j)

private lemma sum_pBiasedWeight_badFrag_le {X : Type*} [Fintype X] [DecidableEq X]
    {q₀ p₀ : ℝ} (hq₀ : 0 < q₀) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (h64 : 64 * q₀ ≤ p₀)
    (j : ℕ) (ℱ : Finset (Finset X)) (hCard : ∀ S ∈ ℱ, S.card ≤ 2 ^ (j + 1) - 1) :
    ∑ R₀ : Finset X, pBiasedWeight p₀ R₀ * (∑ T ∈ badFrag ℱ j R₀, q₀ ^ T.card) ≤
      (2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j) := by
  classical
  let P : Finset (Finset X × Finset X) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 ∈ badFrag ℱ j p.1
  let Q : Finset (Finset X × Finset X) :=
    (Finset.univ ×ˢ Finset.univ).filter fun y ↦
      (∃ S ∈ ℱ, S ⊆ y.1) ∧ y.2 ⊆ canonMem ℱ y.1 ∧ 2 ^ j ≤ y.2.card
  let Φ : Finset X × Finset X → Finset X × Finset X := fun p ↦ (p.1 ∪ p.2, p.2)
  have hInj : Set.InjOn Φ (P : Set (Finset X × Finset X)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    unfold badFrag at h1 h2
    have hD1 : Disjoint p₁.1 p₁.2 := (Finset.mem_filter.mp h1).2.1
    have hD2 : Disjoint p₂.1 p₂.2 := (Finset.mem_filter.mp h2).2.1
    obtain ⟨hU, hT⟩ := Prod.mk.inj hEq
    refine Prod.ext ?_ hT
    calc p₁.1 = (p₁.1 ∪ p₁.2) \ p₁.2 := (Finset.union_sdiff_cancel_right hD1).symm
      _ = (p₂.1 ∪ p₂.2) \ p₂.2 := by rw [hU, hT]
      _ = p₂.1 := Finset.union_sdiff_cancel_right hD2
  have hImgSub : P.image Φ ⊆ Q := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hBad := (Finset.mem_filter.mp hp).2
    unfold badFrag at hBad
    obtain ⟨_, _, hGe, hZ, hEqT⟩ := Finset.mem_filter.mp hBad
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      hZ, ?_, hGe⟩
    rw [hEqT]
    exact Finset.sdiff_subset
  have hRatio : q₀ / p₀ ≤ 1 / 64 := by
    rw [div_le_div_iff₀ hp₀.1 (by norm_num : (0 : ℝ) < 64)]
    linarith
  have hSum1 : ∑ R₀ : Finset X, pBiasedWeight p₀ R₀ * (∑ T ∈ badFrag ℱ j R₀, q₀ ^ T.card) =
      ∑ p ∈ P, pBiasedWeight p₀ p.1 * q₀ ^ p.2.card := by
    simp_rw [Finset.mul_sum]
    simp only [P, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun R₀ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hSum2 : ∑ p ∈ P, pBiasedWeight p₀ p.1 * q₀ ^ p.2.card ≤
      ∑ p ∈ P, pBiasedWeight p₀ (Φ p).1 * (q₀ / p₀) ^ (Φ p).2.card := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hBad := (Finset.mem_filter.mp hp).2
    unfold badFrag at hBad
    exact pBiasedWeight_mul_pow_le_union hq₀ hp₀ (Finset.mem_filter.mp hBad).2.1
  have hSum3 : ∑ p ∈ P, pBiasedWeight p₀ (Φ p).1 * (q₀ / p₀) ^ (Φ p).2.card ≤
      ∑ y ∈ Q, pBiasedWeight p₀ y.1 * (q₀ / p₀) ^ y.2.card := by
    rw [← Finset.sum_image (f := fun y : Finset X × Finset X ↦
      pBiasedWeight p₀ y.1 * (q₀ / p₀) ^ y.2.card) hInj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hImgSub fun y _ _ ↦
      mul_nonneg (pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ y.1)
        (pow_nonneg (div_nonneg hq₀.le hp₀.1.le) _)
  have hSum4 : ∑ y ∈ Q, pBiasedWeight p₀ y.1 * (q₀ / p₀) ^ y.2.card ≤
      ∑ Z : Finset X, pBiasedWeight p₀ Z *
        ((2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j)) := by
    simp only [Q, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun Z _ ↦ ?_
    have hWNonneg : 0 ≤ pBiasedWeight p₀ Z := pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ Z
    by_cases hZ : ∃ S ∈ ℱ, S ⊆ Z
    · have hSCard : (canonMem ℱ Z).card ≤ 2 ^ (j + 1) - 1 := hCard _ (canonMem_mem hZ)
      have hTerm : ∀ T : Finset X,
          (if (∃ S ∈ ℱ, S ⊆ Z) ∧ T ⊆ canonMem ℱ Z ∧ 2 ^ j ≤ T.card then
              pBiasedWeight p₀ Z * (q₀ / p₀) ^ T.card else 0) ≤
            if T ∈ (canonMem ℱ Z).powerset then
              pBiasedWeight p₀ Z * (1 / 64 : ℝ) ^ (2 ^ j) else 0 := fun T ↦ by
        by_cases hT : T ⊆ canonMem ℱ Z
        · have hMemP : T ∈ (canonMem ℱ Z).powerset := Finset.mem_powerset.mpr hT
          simp only [hZ, hT, hMemP, true_and, ↓reduceIte]
          by_cases hGe : 2 ^ j ≤ T.card
          · simp only [hGe, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left ?_ hWNonneg
            calc (q₀ / p₀) ^ T.card ≤ (1 / 64 : ℝ) ^ T.card :=
                  pow_le_pow_left₀ (div_nonneg hq₀.le hp₀.1.le) hRatio T.card
              _ ≤ (1 / 64 : ℝ) ^ (2 ^ j) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hGe
          · simp only [hGe, ↓reduceIte]; positivity
        · have hNotMemP : T ∉ (canonMem ℱ Z).powerset := by simpa [Finset.mem_powerset] using hT
          simp [hT, hNotMemP]
      calc ∑ T : Finset X,
            (if (∃ S ∈ ℱ, S ⊆ Z) ∧ T ⊆ canonMem ℱ Z ∧ 2 ^ j ≤ T.card then
              pBiasedWeight p₀ Z * (q₀ / p₀) ^ T.card else 0)
            ≤ ∑ T : Finset X, (if T ∈ (canonMem ℱ Z).powerset then
                pBiasedWeight p₀ Z * (1 / 64 : ℝ) ^ (2 ^ j) else 0) :=
              Finset.sum_le_sum fun T _ ↦ hTerm T
        _ = ((canonMem ℱ Z).powerset.card : ℝ) *
              (pBiasedWeight p₀ Z * (1 / 64 : ℝ) ^ (2 ^ j)) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
        _ = pBiasedWeight p₀ Z * ((2 : ℝ) ^ (canonMem ℱ Z).card * (1 / 64 : ℝ) ^ (2 ^ j)) := by
              rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]; ring
        _ ≤ pBiasedWeight p₀ Z * ((2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j)) := by
              gcongr; exact one_le_two
    · simp only [hZ, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity
  calc ∑ R₀ : Finset X, pBiasedWeight p₀ R₀ * (∑ T ∈ badFrag ℱ j R₀, q₀ ^ T.card)
        ≤ ∑ Z : Finset X, pBiasedWeight p₀ Z *
            ((2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j)) :=
          hSum1 ▸ (hSum2.trans (hSum3.trans hSum4))
    _ = (∑ Z : Finset X, pBiasedWeight p₀ Z) *
          ((2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j)) :=
          (Finset.sum_mul ..).symm
    _ = (2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j) := by
          rw [sum_pBiasedWeight_eq_one, one_mul]

private noncomputable def badSet {X : Type*} [DecidableEq X]
    (ℱ : Finset (Finset X)) (j : ℕ) (R₀ : Finset X) : Finset (Finset X) :=
  by classical exact ℱ.filter fun A ↦ ¬ ∃ B ∈ smallFrag ℱ j R₀, B ⊆ A

private lemma sum_pBiasedWeight_bad_le {X : Type*} [Fintype X] [DecidableEq X]
    {q₀ p₀ : ℝ} (hq₀ : 0 < q₀) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (h64 : 64 * q₀ ≤ p₀)
    (j : ℕ) (μ : Finset X → ℝ) (hμ : IsSubSpreadMeasure (alphaSeq (j + 1)) q₀ (j + 1) μ) :
    ∑ R₀ ∈ Finset.univ.filter (fun R₀ : Finset X ↦
        deltaSeq (j + 1) < ∑ A ∈ badSet (Finset.univ.filter (μ · ≠ 0)) j R₀, μ A),
      pBiasedWeight p₀ R₀ ≤ 1 / 4 := by
  classical
  let ℱ := Finset.univ.filter fun A : Finset X ↦ μ A ≠ 0
  let badR₀ := Finset.univ.filter fun R₀ : Finset X ↦ deltaSeq (j + 1) < ∑ A ∈ badSet ℱ j R₀, μ A
  have hBadMass : ∀ R₀ : Finset X,
      ∑ A ∈ badSet ℱ j R₀, μ A ≤ 2 * ∑ T ∈ badFrag ℱ j R₀, q₀ ^ T.card := fun R₀ ↦ by
    have hCov : badSet ℱ j R₀ ⊆ (badFrag ℱ j R₀).biUnion (fun T ↦ ℱ.filter (T ⊆ ·)) :=
      fun A hA ↦ by
        obtain ⟨hAℱ, hNotSmall⟩ := Finset.mem_filter.mp hA
        obtain ⟨U, hU, hUA⟩ := cover_of_smallFrag_union_badFrag ℱ j R₀ A hAℱ
        rcases Finset.mem_union.mp hU with hSm | hBd
        · exact (hNotSmall ⟨U, hSm, hUA⟩).elim
        · exact Finset.mem_biUnion.mpr ⟨U, hBd, Finset.mem_filter.mpr ⟨hAℱ, hUA⟩⟩
    have hSum1 : ∑ A ∈ badSet ℱ j R₀, μ A ≤
        ∑ T ∈ badFrag ℱ j R₀, ∑ A ∈ ℱ.filter (T ⊆ ·), μ A := by
      calc ∑ A ∈ badSet ℱ j R₀, μ A
            ≤ ∑ A ∈ (badFrag ℱ j R₀).biUnion (fun T ↦ ℱ.filter (T ⊆ ·)), μ A :=
              Finset.sum_le_sum_of_subset_of_nonneg hCov fun A _ _ ↦ hμ.1 A
        _ ≤ ∑ T ∈ badFrag ℱ j R₀, ∑ A ∈ ℱ.filter (T ⊆ ·), μ A := by
              clear hCov
              induction (badFrag ℱ j R₀) using Finset.induction_on with
              | empty => simp
              | @insert T s hTs ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert hTs]
                have hUI := Finset.sum_union_inter (s₁ := ℱ.filter (T ⊆ ·))
                  (s₂ := s.biUnion (fun U ↦ ℱ.filter (U ⊆ ·))) (f := μ)
                have hNonneg : 0 ≤ ∑ A ∈
                    ℱ.filter (T ⊆ ·) ∩ s.biUnion (fun U ↦ ℱ.filter (U ⊆ ·)), μ A :=
                  Finset.sum_nonneg fun A _ ↦ hμ.1 A
                linarith
    have hSum2 : ∑ T ∈ badFrag ℱ j R₀, ∑ A ∈ ℱ.filter (T ⊆ ·), μ A ≤
        ∑ T ∈ badFrag ℱ j R₀, 2 * q₀ ^ T.card := by
      refine Finset.sum_le_sum fun T _ ↦ ?_
      have hLeμ : ∑ A ∈ ℱ.filter (T ⊆ ·), μ A ≤ ∑ A : Finset X with T ⊆ A, μ A :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩)
          fun A _ _ ↦ hμ.1 A
      have hSp := (hμ.2.2.2 T).trans' hLeμ
      have hAlpha : (alphaSeq (j + 1))⁻¹ ≤ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (alphaSeq_pos (j + 1))]
        linarith [half_le_alphaSeq (j + 1)]
      have hDiv : q₀ ^ T.card / alphaSeq (j + 1) ≤ 2 * q₀ ^ T.card := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right hAlpha (pow_nonneg hq₀.le T.card)
      exact hSp.trans hDiv
    rw [← Finset.mul_sum] at hSum2
    exact hSum1.trans hSum2
  have hExp : ∑ R₀ : Finset X, pBiasedWeight p₀ R₀ * (∑ A ∈ badSet ℱ j R₀, μ A) ≤
      (deltaSeq (j + 1)) ^ 2 := by
    have hWNonneg : ∀ R₀ : Finset X, 0 ≤ pBiasedWeight p₀ R₀ :=
      fun R₀ ↦ pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ R₀
    calc ∑ R₀ : Finset X, pBiasedWeight p₀ R₀ * (∑ A ∈ badSet ℱ j R₀, μ A)
          ≤ ∑ R₀ : Finset X, pBiasedWeight p₀ R₀ *
              (2 * ∑ T ∈ badFrag ℱ j R₀, q₀ ^ T.card) :=
            Finset.sum_le_sum fun R₀ _ ↦ mul_le_mul_of_nonneg_left (hBadMass R₀) (hWNonneg R₀)
      _ = (∑ R₀ : Finset X, pBiasedWeight p₀ R₀ *
              (∑ T ∈ badFrag ℱ j R₀, q₀ ^ T.card)) * 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun R₀ _ ↦ by ring
      _ ≤ (2 : ℝ) ^ (2 ^ (j + 1) - 1) * (1 / 64 : ℝ) ^ (2 ^ j) * 2 :=
            mul_le_mul_of_nonneg_right
              (sum_pBiasedWeight_badFrag_le hq₀ hp₀ h64 j ℱ fun S hS ↦
                hμ.2.2.1 S (Finset.mem_filter.mp hS).2)
              (by norm_num)
      _ ≤ (deltaSeq (j + 1)) ^ 2 := bad_exp_bound j
  have hMarkov : deltaSeq (j + 1) * ∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀ ≤
      (deltaSeq (j + 1)) ^ 2 := by
    have h1 : deltaSeq (j + 1) * ∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀ ≤
        ∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀ * (∑ A ∈ badSet ℱ j R₀, μ A) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun R₀ hR₀ ↦ ?_
      have hGt : deltaSeq (j + 1) < ∑ A ∈ badSet ℱ j R₀, μ A := (Finset.mem_filter.mp hR₀).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hGt.le (pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ R₀)
    have h2 : ∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀ * (∑ A ∈ badSet ℱ j R₀, μ A) ≤
        ∑ R₀ : Finset X, pBiasedWeight p₀ R₀ * (∑ A ∈ badSet ℱ j R₀, μ A) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun R₀ _ _ ↦
        mul_nonneg (pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ R₀)
          (Finset.sum_nonneg fun A _ ↦ hμ.1 A)
    exact h1.trans (h2.trans hExp)
  have hδPos : 0 < deltaSeq (j + 1) := deltaSeq_pos (j + 1)
  have hLeδ : ∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀ ≤ deltaSeq (j + 1) := by
    rw [sq] at hMarkov
    exact le_of_mul_le_mul_left hMarkov hδPos
  exact hLeδ.trans (deltaSeq_succ_le_quarter j)

private lemma exists_good_pushforward {X : Type*} [Fintype X] [DecidableEq X]
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) {j : ℕ} {μ : Finset X → ℝ}
    (hμ : IsSubSpreadMeasure (alphaSeq (j + 1)) q₀ (j + 1) μ)
    {R₀ : Finset X}
    (hGood : ∑ A ∈ badSet (Finset.univ.filter (μ · ≠ 0)) j R₀, μ A ≤ deltaSeq (j + 1)) :
    ∃ μ' : Finset X → ℝ, IsSubSpreadMeasure (alphaSeq j) q₀ j μ' ∧
      ∀ B : Finset X, μ' B ≠ 0 → ∃ A : Finset X, μ A ≠ 0 ∧ A ⊆ R₀ ∪ B := by
  classical
  let ℱ := Finset.univ.filter fun A : Finset X ↦ μ A ≠ 0
  let goodSet := ℱ \ badSet ℱ j R₀
  have hBadSub : badSet ℱ j R₀ ⊆ ℱ := Finset.filter_subset _ ℱ
  have hTotℱ : ∑ A ∈ ℱ, μ A = 1 := by
    rw [← hμ.2.1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : μ A = 0 <;> simp [hA]
  have hGoodAddBad : ∑ A ∈ goodSet, μ A + ∑ A ∈ badSet ℱ j R₀, μ A = 1 := by
    rw [← hTotℱ]
    exact Finset.sum_sdiff hBadSub
  set goodMass : ℝ := ∑ A ∈ goodSet, μ A
  have hMassGe : alphaSeq (j + 1) ≤ goodMass := by
    rw [← one_sub_deltaSeq_succ]
    linarith
  have hMassPos : 0 < goodMass := lt_of_lt_of_le (alphaSeq_pos (j + 1)) hMassGe
  let rep : Finset X → Finset X := fun A ↦
    if h : ∃ B ∈ smallFrag ℱ j R₀, B ⊆ A then h.choose else ∅
  have hRepSpec : ∀ A ∈ goodSet, rep A ∈ smallFrag ℱ j R₀ ∧ rep A ⊆ A := fun A hA ↦ by
    have hNotBad := (Finset.mem_sdiff.mp hA).2
    have hAℱ := (Finset.mem_sdiff.mp hA).1
    have hEx : ∃ B ∈ smallFrag ℱ j R₀, B ⊆ A := by
      by_contra hNo
      exact hNotBad (Finset.mem_filter.mpr ⟨hAℱ, hNo⟩)
    simp only [rep, hEx, ↓reduceDIte]
    exact hEx.choose_spec
  let μ' : Finset X → ℝ := fun B ↦
    if B ∈ smallFrag ℱ j R₀ then (∑ A ∈ goodSet with rep A = B, μ A) / goodMass else 0
  refine ⟨μ', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro B
    dsimp only [μ']
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun A _ ↦ hμ.1 A) hMassPos.le
    · exact le_rfl
  · calc ∑ B : Finset X, μ' B
          = ∑ B ∈ smallFrag ℱ j R₀, (∑ A ∈ goodSet with rep A = B, μ A) / goodMass := by
            dsimp only [μ']
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = (∑ B ∈ smallFrag ℱ j R₀, ∑ A ∈ goodSet with rep A = B, μ A) / goodMass :=
            (Finset.sum_div ..).symm
        _ = (∑ A ∈ goodSet, μ A) / goodMass := by
            rw [Finset.sum_fiberwise_of_maps_to (fun A hA ↦ (hRepSpec A hA).1) μ]
        _ = 1 := div_self hMassPos.ne'
  · intro B hB
    by_cases hMem : B ∈ smallFrag ℱ j R₀
    · exact (Finset.mem_filter.mp hMem).2
    · exact absurd (by simp [μ', hMem]) hB
  · intro T
    have hLeSum : ∑ B : Finset X with T ⊆ B, μ' B ≤
        (∑ A ∈ goodSet with T ⊆ A, μ A) / goodMass := by
      have hLHS : ∑ B : Finset X with T ⊆ B, μ' B =
          (∑ B ∈ smallFrag ℱ j R₀ with T ⊆ B, ∑ A ∈ goodSet with rep A = B, μ A) / goodMass := by
        dsimp only [μ']
        rw [Finset.sum_div, Finset.sum_filter, Finset.sum_filter]
        have hRHS : (∑ B ∈ smallFrag ℱ j R₀,
              if T ⊆ B then (∑ A ∈ goodSet with rep A = B, μ A) / goodMass else 0) =
            ∑ B : Finset X, if B ∈ smallFrag ℱ j R₀ then
              if T ⊆ B then (∑ A ∈ goodSet with rep A = B, μ A) / goodMass else 0 else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hRHS]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        by_cases hTB : T ⊆ B <;> by_cases hBm : B ∈ smallFrag ℱ j R₀ <;> simp [hTB, hBm]
      rw [hLHS]
      refine div_le_div_of_nonneg_right ?_ hMassPos.le
      calc ∑ B ∈ smallFrag ℱ j R₀ with T ⊆ B, ∑ A ∈ goodSet with rep A = B, μ A
            ≤ ∑ B ∈ smallFrag ℱ j R₀, ∑ A ∈ goodSet with (T ⊆ A ∧ rep A = B), μ A := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun B _ ↦ ?_
              split_ifs with hTB
              · refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦ hμ.1 A
                obtain ⟨hAG, hRepEq⟩ := Finset.mem_filter.mp hA
                exact Finset.mem_filter.mpr
                  ⟨hAG, hTB.trans (hRepEq ▸ (hRepSpec A hAG).2), hRepEq⟩
              · exact Finset.sum_nonneg fun A _ ↦ hμ.1 A
        _ = ∑ A ∈ goodSet with T ⊆ A, μ A := by
              have hEq := Finset.sum_fiberwise_of_maps_to
                (s := goodSet.filter (T ⊆ ·)) (t := smallFrag ℱ j R₀) (g := rep)
                (fun A hA ↦ (hRepSpec A (Finset.mem_filter.mp hA).1).1) μ
              rw [← hEq]
              refine Finset.sum_congr rfl fun B _ ↦ ?_
              congr 1
              ext A
              simp [Finset.mem_filter, and_assoc, and_left_comm]
    have hGoodLeAll : ∑ A ∈ goodSet with T ⊆ A, μ A ≤ ∑ A : Finset X with T ⊆ A, μ A :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩)
        fun A _ _ ↦ hμ.1 A
    have hSp := (hμ.2.2.2 T).trans' hGoodLeAll
    have hAlphaSq : alphaSeq j ≤ alphaSeq (j + 1) * goodMass :=
      (alphaSeq_le_alphaSeq_succ_sq j).trans
        (mul_le_mul_of_nonneg_left hMassGe (alphaSeq_pos (j + 1)).le)
    have hNonneg : 0 ≤ q₀ ^ T.card := pow_nonneg hq₀ T.card
    calc ∑ B : Finset X with T ⊆ B, μ' B
          ≤ (∑ A ∈ goodSet with T ⊆ A, μ A) / goodMass := hLeSum
      _ ≤ (q₀ ^ T.card / alphaSeq (j + 1)) / goodMass :=
          div_le_div_of_nonneg_right hSp hMassPos.le
      _ = q₀ ^ T.card / (alphaSeq (j + 1) * goodMass) := div_div _ _ _
      _ ≤ q₀ ^ T.card / alphaSeq j :=
          div_le_div_of_nonneg_left hNonneg (alphaSeq_pos j) hAlphaSq
  · intro B hB
    have hMem : B ∈ smallFrag ℱ j R₀ := by
      by_contra hNot
      exact hB (by simp [μ', hNot])
    obtain ⟨A, hAℱ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hMem).1
    refine ⟨A, (Finset.mem_filter.mp hAℱ).2, fun x hx ↦ ?_⟩
    by_cases hxR₀ : x ∈ R₀
    · exact Finset.mem_union_left _ hxR₀
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxR₀⟩)

private lemma quarter_sum_choose_add_eq (m j : ℕ) :
    (1 / 4 : ℝ) * (∑ a ∈ Finset.range (j + 1), (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a)) +
      ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) =
      ∑ a ∈ Finset.range (j + 1), ((m + 1).choose a : ℝ) * (1 / 4 : ℝ) ^ (m + 1 - a) := by
  have h1 : (1 / 4 : ℝ) *
        (∑ a ∈ Finset.range (j + 1), (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a)) =
      (1 / 4 : ℝ) ^ (m + 1) +
        ∑ a ∈ Finset.range j, (m.choose (a + 1) : ℝ) * (1 / 4 : ℝ) ^ (m + 1 - (a + 1)) := by
    rw [Finset.sum_range_succ' (f := fun a ↦ (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a)) j,
      mul_add, Finset.mul_sum, add_comm]
    congr 1
    · simp [Nat.choose_zero_right, pow_succ']
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a + 1 ≤ m
      · have hSub : m - (a + 1) + 1 = m + 1 - (a + 1) := by omega
        rw [show (1 / 4 : ℝ) * ((m.choose (a + 1) : ℝ) * (1 / 4 : ℝ) ^ (m - (a + 1))) =
            (m.choose (a + 1) : ℝ) * (1 / 4 : ℝ) ^ (m - (a + 1) + 1) by rw [pow_succ']; ring,
          hSub]
      · have h0 : m.choose (a + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
  have h2 : ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) =
      ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m + 1 - (a + 1)) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [Nat.succ_sub_succ]
  have h3 : ∑ a ∈ Finset.range (j + 1), ((m + 1).choose a : ℝ) * (1 / 4 : ℝ) ^ (m + 1 - a) =
      (1 / 4 : ℝ) ^ (m + 1) +
        ∑ a ∈ Finset.range j, ((m + 1).choose (a + 1) : ℝ) * (1 / 4 : ℝ) ^ (m + 1 - (a + 1)) := by
    rw [Finset.sum_range_succ'
      (f := fun a ↦ ((m + 1).choose a : ℝ) * (1 / 4 : ℝ) ^ (m + 1 - a)) j, add_comm]
    simp [Nat.choose_zero_right]
  rw [h1, h2, h3, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Nat.choose_succ_succ m a]
  push_cast
  ring

private lemma pBiasedMeasure_miss_le_sum_choose {X : Type*} [Fintype X] [DecidableEq X]
    {q₀ p₀ : ℝ} (hq₀ : 0 < q₀) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (h64 : 64 * q₀ ≤ p₀) :
    ∀ (m j : ℕ) (μ : Finset X → ℝ), IsSubSpreadMeasure (alphaSeq j) q₀ j μ →
      pBiasedMeasure (1 - (1 - p₀) ^ m)
        {W : Finset X | ∀ A : Finset X, μ A ≠ 0 → ¬ A ⊆ W} ≤
        ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a)
  | m, 0, μ, hμ => by
    have hEmpty : {W : Finset X | ∀ A : Finset X, μ A ≠ 0 → ¬ A ⊆ W} = ∅ := by
      ext W
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
      by_contra hNo
      have hZero : ∀ A : Finset X, μ A = 0 := fun A ↦ by
        by_contra hNe
        have hCard := hμ.2.2.1 A hNe
        simp only [pow_zero, Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at hCard
        exact hNo ⟨A, hNe, hCard ▸ Finset.empty_subset W⟩
      have hSum0 : ∑ A : Finset X, μ A = 0 := Finset.sum_eq_zero fun A _ ↦ hZero A
      linarith [hμ.2.1]
    simp [hEmpty]
  | 0, j + 1, μ, _ => by
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hLe1 : pBiasedMeasure (1 - (1 - p₀) ^ 0)
        {W : Finset X | ∀ A : Finset X, μ A ≠ 0 → ¬ A ⊆ W} ≤ 1 := by
      simpa using pBiasedMeasure_le_one h0Icc
        {W : Finset X | ∀ A : Finset X, μ A ≠ 0 → ¬ A ⊆ W}
    have hOneLe : (1 : ℝ) ≤
        ∑ a ∈ Finset.range (j + 1), ((0 : ℕ).choose a : ℝ) * (1 / 4 : ℝ) ^ (0 - a) := by
      exact le_trans (by simp)
        (Finset.single_le_sum
          (f := fun a ↦ ((0 : ℕ).choose a : ℝ) * (1 / 4 : ℝ) ^ (0 - a))
          (fun a _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos j)))
    exact hLe1.trans hOneLe
  | m + 1, j + 1, μ, hμ => by
    classical
    let ℱ : Set (Finset X) := {W : Finset X | ∃ A : Finset X, μ A ≠ 0 ∧ A ⊆ W}
    let pm : ℝ := 1 - (1 - p₀) ^ m
    have hpmIcc : pm ∈ Set.Icc (0 : ℝ) 1 := by
      have h0 : 0 ≤ 1 - p₀ := sub_nonneg.mpr hp₀.2
      exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 (by linarith [hp₀.1])),
        sub_le_self 1 (pow_nonneg h0 m)⟩
    have hp₀Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.1.le, hp₀.2⟩
    have hMissEq : {W : Finset X | ∀ A : Finset X, μ A ≠ 0 → ¬ A ⊆ W} = ℱᶜ := by
      ext W; simp [ℱ]
    have hCoupl : pBiasedMeasure (1 - (1 - p₀) ^ (m + 1)) ℱᶜ =
        ∑ R₀ : Finset X, pBiasedWeight p₀ R₀ *
          pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ} := by
      rw [show 1 - (1 - p₀) ^ (m + 1) = p₀ + pm - p₀ * pm by dsimp only [pm]; rw [pow_succ]; ring]
      exact pBiasedMeasure_union_coupling p₀ pm ℱᶜ
    rw [hMissEq, hCoupl]
    let ℱsupp := Finset.univ.filter fun A : Finset X ↦ μ A ≠ 0
    let badR₀ := Finset.univ.filter fun R₀ : Finset X ↦
      deltaSeq (j + 1) < ∑ A ∈ badSet ℱsupp j R₀, μ A
    have hSumSplit : ∑ R₀ : Finset X, pBiasedWeight p₀ R₀ *
          pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ} =
        (∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀ *
          pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ}) +
        (∑ R₀ ∈ Finset.univ \ badR₀, pBiasedWeight p₀ R₀ *
          pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ}) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ badR₀), add_comm]
    rw [hSumSplit]
    have hBadBound : ∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀ *
          pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ} ≤
        (1 / 4 : ℝ) * ∑ a ∈ Finset.range (j + 1), (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) := by
      have hEach : ∀ R₀ : Finset X,
          pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ} ≤
            ∑ a ∈ Finset.range (j + 1), (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) := fun R₀ ↦ by
        have hSub : {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ} ⊆
            {W' : Finset X | ∀ A : Finset X, μ A ≠ 0 → ¬ A ⊆ W'} := by
          intro W' hW' A hA hAW'
          exact hW' ⟨A, hA, hAW'.trans Finset.subset_union_right⟩
        exact (pBiasedMeasure_mono hpmIcc hSub).trans
          (pBiasedMeasure_miss_le_sum_choose hq₀ hp₀ h64 m (j + 1) μ hμ)
      calc ∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀ *
            pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ}
            ≤ ∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀ *
                ∑ a ∈ Finset.range (j + 1), (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) :=
              Finset.sum_le_sum fun R₀ _ ↦ mul_le_mul_of_nonneg_left (hEach R₀)
                (pBiasedWeight_nonneg hp₀Icc R₀)
        _ = (∑ R₀ ∈ badR₀, pBiasedWeight p₀ R₀) *
              ∑ a ∈ Finset.range (j + 1), (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) :=
            (Finset.sum_mul ..).symm
        _ ≤ (1 / 4 : ℝ) *
              ∑ a ∈ Finset.range (j + 1), (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) :=
            mul_le_mul_of_nonneg_right (sum_pBiasedWeight_bad_le hq₀ hp₀ h64 j μ hμ)
              (Finset.sum_nonneg fun a _ ↦ by positivity)
    have hGoodBound : ∑ R₀ ∈ Finset.univ \ badR₀, pBiasedWeight p₀ R₀ *
          pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ} ≤
        ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) := by
      have hEach : ∀ R₀ ∈ Finset.univ \ badR₀,
          pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ} ≤
            ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) := fun R₀ hR₀ ↦ by
        have hNotBad : R₀ ∉ badR₀ := (Finset.mem_sdiff.mp hR₀).2
        have hGoodLe : ∑ A ∈ badSet ℱsupp j R₀, μ A ≤ deltaSeq (j + 1) := by
          by_contra hGt
          push Not at hGt
          exact hNotBad (Finset.mem_filter.mpr ⟨Finset.mem_univ R₀, hGt⟩)
        obtain ⟨μ', hμ', hLift⟩ := exists_good_pushforward hq₀.le hμ hGoodLe
        have hSub : {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ} ⊆
            {W' : Finset X | ∀ B : Finset X, μ' B ≠ 0 → ¬ B ⊆ W'} := by
          intro W' hW' B hB hBW'
          obtain ⟨A, hA, hASub⟩ := hLift B hB
          exact hW' ⟨A, hA, hASub.trans (Finset.union_subset_union_right hBW')⟩
        exact (pBiasedMeasure_mono hpmIcc hSub).trans
          (pBiasedMeasure_miss_le_sum_choose hq₀ hp₀ h64 m j μ' hμ')
      have hWSum : ∑ R₀ ∈ Finset.univ \ badR₀, pBiasedWeight p₀ R₀ ≤ 1 := by
        rw [← sum_pBiasedWeight_eq_one (X := X) p₀]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun R₀ _ _ ↦
          pBiasedWeight_nonneg hp₀Icc R₀
      calc ∑ R₀ ∈ Finset.univ \ badR₀, pBiasedWeight p₀ R₀ *
            pBiasedMeasure pm {W' : Finset X | R₀ ∪ W' ∈ ℱᶜ}
            ≤ ∑ R₀ ∈ Finset.univ \ badR₀, pBiasedWeight p₀ R₀ *
                ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) :=
              Finset.sum_le_sum fun R₀ hR₀ ↦ mul_le_mul_of_nonneg_left (hEach R₀ hR₀)
                (pBiasedWeight_nonneg hp₀Icc R₀)
        _ = (∑ R₀ ∈ Finset.univ \ badR₀, pBiasedWeight p₀ R₀) *
              ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) :=
            (Finset.sum_mul ..).symm
        _ ≤ 1 * ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) :=
            mul_le_mul_of_nonneg_right hWSum (Finset.sum_nonneg fun a _ ↦ by positivity)
        _ = ∑ a ∈ Finset.range j, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) := one_mul _
    exact (add_le_add hBadBound hGoodBound).trans_eq (quarter_sum_choose_add_eq m j)

private lemma sum_range_choose_quarter_le_eps {k c : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hε0 : 0 < ε) (hc : Real.log (1 / ε) / Real.log 2 ≤ (c : ℝ)) :
    ∑ a ∈ Finset.range k, ((2 * k + c).choose a : ℝ) * (1 / 4 : ℝ) ^ (2 * k + c - a) ≤ ε := by
  set m : ℕ := 2 * k + c
  have hkm : k ≤ m := by omega
  have h1 : ∑ a ∈ Finset.range k, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - a) ≤
      ∑ a ∈ Finset.range k, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - k + 1) := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have haLt : a < k := Finset.mem_range.mp ha
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : ∑ a ∈ Finset.range k, (m.choose a : ℝ) * (1 / 4 : ℝ) ^ (m - k + 1) ≤
      (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m - k + 1) := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hSub : Finset.range k ⊆ Finset.range (m + 1) :=
      Finset.range_mono (Nat.le_succ_of_le hkm)
    calc ∑ a ∈ Finset.range k, (m.choose a : ℝ)
          ≤ ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ ↦ Nat.cast_nonneg _
      _ = (2 : ℝ) ^ m := by exact_mod_cast Nat.sum_range_choose m
  have hEq : (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m - k + 1) = (1 / 2 : ℝ) ^ (c + 2) := by
    have hSub : m - k + 1 = k + c + 1 := by dsimp only [m]; omega
    rw [hSub, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul,
      show m = 2 * k + c from rfl,
      show 2 * (k + c + 1) = (2 * k + c) + (c + 2) by ring,
      pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
    norm_num
  have hPowHalf : (1 / 2 : ℝ) ^ (c + 2) ≤ (1 / 2 : ℝ) ^ c :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hPow2 : 1 / ε ≤ (2 : ℝ) ^ c := by
    have hLogLe : Real.log (1 / ε) ≤ Real.log ((2 : ℝ) ^ c) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hLog2).mp hc
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hLogLe
  have hHalfEps : (1 / 2 : ℝ) ^ c ≤ ε := by
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hε0, ← one_div]
    exact hPow2
  exact h1.trans (h2.trans (hEq ▸ hPowHalf.trans hHalfEps))

private lemma one_sub_pow_le_nat_mul_local {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    1 - (1 - p) ^ m ≤ (m : ℝ) * p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hPow : (1 - p) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
    push_cast
    rw [pow_succ]
    nlinarith [hp.1]

/-- **Rao's robust sunflower lemma (spreadness form)**: for `1 ≤ ℓ`, `0 < ε ≤ 1 / 2`, and any
`r`-spread family `ℒ : Finset (Finset X)` whose sets have size at most `ℓ` with
`(768 / Real.log 2) * Real.log ((ℓ : ℝ) / ε) ≤ r`, a uniform random subset contains a member of `ℒ`
with probability at least `1 - ε`. -/
theorem exists_robustSunflower_of_isRSpread.{u} {X : Type u} [Fintype X] [DecidableEq X]
    {ℓ : ℕ} {ε r : ℝ} {ℒ : Finset (Finset X)}
    (hℓ : 1 ≤ ℓ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hℒ : IsRSpread r ℒ) (hCard : ∀ A ∈ ℒ, A.card ≤ ℓ)
    (hr : (768 / Real.log 2) * Real.log ((ℓ : ℝ) / ε) ≤ r) :
    1 - ε ≤ pBiasedMeasure (1 / 2) {W : Finset X | ∃ A ∈ ℒ, A ⊆ W} := by
  let k : ℕ := Nat.log 2 ℓ + 1
  let c : ℕ := Nat.ceil (Real.log (1 / ε) / Real.log 2)
  let m : ℕ := 2 * k + c
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hmPos : 0 < m := by omega
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hInvGe2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hLogInvGe1 : 1 ≤ Real.log (1 / ε) / Real.log 2 :=
    (one_le_div hLog2).mpr (Real.log_le_log zero_lt_two hInvGe2)
  have hLogℓNonneg : 0 ≤ Real.log (ℓ : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hℓ)) hLog2.le
  have hLogRatio : Real.log ((ℓ : ℝ) / ε) = Real.log (ℓ : ℝ) + Real.log (1 / ε) := by
    have hℓPos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    rw [Real.log_div hℓPos.ne' hε0.ne', one_div, Real.log_inv]
    ring
  have hLogRatioGe1 : 1 ≤ Real.log ((ℓ : ℝ) / ε) / Real.log 2 := by
    rw [hLogRatio, add_div]
    linarith
  have hkLe : (k : ℝ) ≤ Real.log (ℓ : ℝ) / Real.log 2 + 1 := by
    have hPowLe : (2 : ℝ) ^ Nat.log 2 ℓ ≤ (ℓ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : ℓ ≠ 0)
    have hLogPow : (Nat.log 2 ℓ : ℝ) ≤ Real.log (ℓ : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hLog2, ← Real.log_pow]
      exact Real.log_le_log (pow_pos zero_lt_two _) hPowLe
    dsimp only [k]
    push_cast
    linarith
  have hcLe : (c : ℝ) ≤ Real.log (1 / ε) / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (by linarith)).le
  have hmLe : (m : ℝ) ≤ 6 * (Real.log ((ℓ : ℝ) / ε) / Real.log 2) := by
    have hm1 : (m : ℝ) = 2 * (k : ℝ) + (c : ℝ) := by dsimp only [m]; push_cast; ring
    have hSum : 2 * (Real.log (ℓ : ℝ) / Real.log 2) + Real.log (1 / ε) / Real.log 2 ≤
        2 * (Real.log ((ℓ : ℝ) / ε) / Real.log 2) := by
      rw [hLogRatio, add_div]
      linarith
    linarith
  have h128m : 128 * (m : ℝ) ≤ r := by
    calc 128 * (m : ℝ) ≤ 128 * (6 * (Real.log ((ℓ : ℝ) / ε) / Real.log 2)) :=
          mul_le_mul_of_nonneg_left hmLe (by norm_num)
      _ = (768 / Real.log 2) * Real.log ((ℓ : ℝ) / ε) := by ring
      _ ≤ r := hr
  have hrPos : 0 < r := hℒ.1
  set q₀ : ℝ := r⁻¹
  set p₀ : ℝ := 1 / (2 * (m : ℝ))
  have hq₀Pos : 0 < q₀ := inv_pos.mpr hrPos
  have hmRealPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmPos
  have hp₀Ioc : p₀ ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp only [p₀]
    rw [div_le_one (by positivity)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmPos
    linarith
  have h64 : 64 * q₀ ≤ p₀ := by
    dsimp only [q₀, p₀]
    rw [show 64 * r⁻¹ = 64 / r by ring, div_le_div_iff₀ hrPos (by positivity)]
    linarith
  let μ : Finset X → ℝ := fun A ↦ if A ∈ ℒ then (1 : ℝ) / (ℒ.card : ℝ) else 0
  have hℒCardPos : (0 : ℝ) < (ℒ.card : ℝ) := by exact_mod_cast hℒ.2.1.card_pos
  have hμ : IsSubSpreadMeasure (alphaSeq k) q₀ k μ := by
    refine ⟨fun A ↦ by dsimp only [μ]; split_ifs <;> positivity, ?_, ?_, ?_⟩
    · simp only [μ, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp
    · intro A hA
      have hAℒ : A ∈ ℒ := by
        by_contra hNot
        exact hA (by simp [μ, hNot])
      have hLt : ℓ < 2 ^ k := Nat.lt_pow_succ_log_self one_lt_two ℓ
      have := hCard A hAℒ
      omega
    · intro T
      have hFilt : (Finset.univ.filter (fun A : Finset X ↦ T ⊆ A)).filter (· ∈ ℒ) =
          starAt ℒ T := by
        ext A; simp [mem_starAt, and_comm]
      have hSumEq : ∑ A : Finset X with T ⊆ A, μ A =
          ((starAt ℒ T).card : ℝ) / (ℒ.card : ℝ) := by
        simp only [μ, Finset.sum_ite, Finset.sum_const_zero, add_zero, hFilt, Finset.sum_const,
          nsmul_eq_mul, mul_one_div]
      rw [hSumEq, div_le_iff₀ hℒCardPos]
      calc ((starAt ℒ T).card : ℝ) ≤ q₀ ^ T.card * (ℒ.card : ℝ) := hℒ.2.2 T
        _ = (q₀ ^ T.card / alphaSeq k) * alphaSeq k * (ℒ.card : ℝ) := by
            rw [div_mul_cancel₀ _ (alphaSeq_pos k).ne']
        _ ≤ (q₀ ^ T.card / alphaSeq k) * 1 * (ℒ.card : ℝ) := by
            gcongr
            · exact div_nonneg (pow_nonneg hq₀Pos.le T.card) (alphaSeq_pos k).le
            · exact alphaSeq_le_one k
        _ = (q₀ ^ T.card / alphaSeq k) * (ℒ.card : ℝ) := by ring
  have hMiss := pBiasedMeasure_miss_le_sum_choose hq₀Pos hp₀Ioc h64 m k μ hμ
  have hcCeil : Real.log (1 / ε) / Real.log 2 ≤ (c : ℝ) := Nat.le_ceil _
  have hEps := hMiss.trans (sum_range_choose_quarter_le_eps hk1 hε0 hcCeil)
  have hMissEq : {W : Finset X | ∀ A : Finset X, μ A ≠ 0 → ¬ A ⊆ W} =
      {W : Finset X | ∃ A ∈ ℒ, A ⊆ W}ᶜ := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_and, μ]
    constructor
    · intro h A hA
      exact h A (by simp [hA, hℒCardPos.ne'])
    · intro h A hA
      by_cases hAℒ : A ∈ ℒ
      · exact h A hAℒ
      · simp [hAℒ] at hA
  set pm : ℝ := 1 - (1 - p₀) ^ m
  have hpmIcc : pm ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ 1 - p₀ := sub_nonneg.mpr hp₀Ioc.2
    exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 (by linarith [hp₀Ioc.1])),
      sub_le_self 1 (pow_nonneg h0 m)⟩
  have hpmLe : pm ≤ 1 / 2 := by
    calc pm ≤ (m : ℝ) * p₀ := one_sub_pow_le_nat_mul_local ⟨hp₀Ioc.1.le, hp₀Ioc.2⟩ m
      _ = (m : ℝ) * (1 / (2 * (m : ℝ))) := rfl
      _ = 1 / 2 := by field_simp
  have hUp : IsUpperSet {W : Finset X | ∃ A ∈ ℒ, A ⊆ W} :=
    fun _ _ hSub ⟨A, hA, hAW⟩ ↦ ⟨A, hA, hAW.trans hSub⟩
  have hHalfIcc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hPmGe : 1 - ε ≤ pBiasedMeasure pm {W : Finset X | ∃ A ∈ ℒ, A ⊆ W} := by
    rw [hMissEq, pBiasedMeasure_compl] at hEps
    linarith
  exact hPmGe.trans (monotoneOn_pBiasedMeasure hUp hpmIcc hHalfIcc hpmLe)

/-- **Rao's robust sunflower lemma (robust sunflower form)**: an `r`-spread family `ℒ` of size
at least `2` with all sets of size at most `ℓ ≥ 1` and `r ≥ (768 / log 2) log(ℓ / ε)` is itself
an `ε`-robust sunflower. -/
theorem isRobustSunflower_of_isRSpread.{u} {X : Type u} [Fintype X] [DecidableEq X]
    {ℓ : ℕ} {ε r : ℝ} {ℒ : Finset (Finset X)}
    (hℓ : 1 ≤ ℓ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hℒ : IsRSpread r ℒ) (hTwo : 2 ≤ ℒ.card) (hCard : ∀ A ∈ ℒ, A.card ≤ ℓ)
    (hr : (768 / Real.log 2) * Real.log ((ℓ : ℝ) / ε) ≤ r) :
    IsRobustSunflower ε ℒ := by
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hLogGe : Real.log 2 ≤ Real.log ((ℓ : ℝ) / ε) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hε0).mpr (by linarith))
  have hrGt1 : 1 < r := by
    have hr768 : (768 : ℝ) ≤ r :=
      (show (768 : ℝ) = (768 / Real.log 2) * Real.log 2 by field_simp).trans_le
        ((mul_le_mul_of_nonneg_left hLogGe (by positivity)).trans hr)
    linarith
  have hCoreEmpty : familyCore ℒ = ∅ := by
    have hLink : IsRSpread r (linkAt ℒ ∅) := by rwa [linkAt_empty]
    simpa [starAt_empty] using familyCore_eq_of_starAt_linkAt hrGt1 hLink
  exact ⟨hTwo, by
    simpa [hCoreEmpty] using exists_robustSunflower_of_isRSpread hℓ hε0 hε1 hℒ hCard hr⟩

private lemma exists_max_heavy_core_local {X : Type*} [DecidableEq X]
    {r : ℝ} (hr : 0 < r) {ℱ : Finset (Finset X)} (hℱ : ℱ.Nonempty) :
    ∃ K : Finset X,
      r⁻¹ ^ K.card * (ℱ.card : ℝ) ≤ ((starAt ℱ K).card : ℝ) ∧
      (starAt ℱ K).Nonempty ∧
      IsRSpread r (linkAt ℱ K) := by
  let U : Finset X := ℱ.biUnion id
  let 𝒞 : Finset (Finset X) :=
    U.powerset.filter fun K ↦ r⁻¹ ^ K.card * (ℱ.card : ℝ) ≤ ((starAt ℱ K).card : ℝ)
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image 𝒞 Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), by simp⟩⟩
  have hKheavy : r⁻¹ ^ K.card * (ℱ.card : ℝ) ≤ ((starAt ℱ K).card : ℝ) :=
    (Finset.mem_filter.mp hKmem).2
  have hℱpos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast hℱ.card_pos
  have hKstarNe : (starAt ℱ K).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : r⁻¹ ^ K.card * (ℱ.card : ℝ) ≤ 0 := by simpa [hemp] using hKheavy
    have hpos : 0 < r⁻¹ ^ K.card * (ℱ.card : ℝ) :=
      mul_pos (pow_pos (inv_pos.mpr hr) K.card) hℱpos
    linarith
  refine ⟨K, hKheavy, hKstarNe, hr, by rw [← Finset.card_pos, card_linkAt]; exact hKstarNe.card_pos,
    fun Y ↦ ?_⟩
  by_cases hY : Y = ∅
  · subst hY; simp
  · by_cases hdisj : Disjoint K Y
    · have hlt : K.card < (K ∪ Y).card := by
        rw [Finset.card_union_of_disjoint hdisj]
        exact Nat.lt_add_of_pos_right (Finset.nonempty_iff_ne_empty.mpr hY).card_pos
      have hleKY : ((starAt ℱ (K ∪ Y)).card : ℝ) ≤ r⁻¹ ^ (K ∪ Y).card * (ℱ.card : ℝ) := by
        by_cases hsubU : K ∪ Y ⊆ U
        · have hnot : K ∪ Y ∉ 𝒞 := fun hm ↦ not_lt_of_ge (hKmax (K ∪ Y) hm) hlt
          simp only [𝒞, Finset.mem_filter, Finset.mem_powerset, hsubU, true_and, not_le] at hnot
          exact hnot.le
        · have hemp : starAt ℱ (K ∪ Y) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦
            hsubU ((mem_starAt.mp hA).2.trans fun _x hx ↦
              Finset.mem_biUnion.mpr ⟨A, (mem_starAt.mp hA).1, hx⟩)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _) (Nat.cast_nonneg _)
      rw [card_starAt_linkAt_of_disjoint ℱ hdisj, card_linkAt]
      calc ((starAt ℱ (K ∪ Y)).card : ℝ) ≤ r⁻¹ ^ (K ∪ Y).card * (ℱ.card : ℝ) := hleKY
        _ = r⁻¹ ^ Y.card * (r⁻¹ ^ K.card * (ℱ.card : ℝ)) := by
            rw [Finset.card_union_of_disjoint hdisj, pow_add]; ring
        _ ≤ r⁻¹ ^ Y.card * ((starAt ℱ K).card : ℝ) :=
            mul_le_mul_of_nonneg_left hKheavy (pow_nonneg (inv_nonneg.mpr hr.le) Y.card)
    · have hemp : starAt (linkAt ℱ K) Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦
        hdisj ((disjoint_of_mem_linkAt (mem_starAt.mp hP).1).symm.mono_right (mem_starAt.mp hP).2)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) Y.card) (Nat.cast_nonneg _)

/-- **Rao's robust sunflower theorem (size-bounded sets)**: there exists an absolute constant
`C > 0` such that any finite family `𝒮` of sets of size at most `ℓ ≥ 1` with
`|𝒮| ≥ (C log(ℓ / ε))^ℓ` (for `0 < ε ≤ 1 / 2`) contains an `ε`-robust sunflower `𝒮' ⊆ 𝒮`. -/
theorem exists_robustSunflower_of_card_le.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} [Fintype X] [DecidableEq X] {ℓ : ℕ} {ε : ℝ}
      {𝒮 : Finset (Finset X)}, 1 ≤ ℓ → 0 < ε → ε ≤ 1 / 2 →
        (∀ S ∈ 𝒮, S.card ≤ ℓ) →
        (C * Real.log ((ℓ : ℝ) / ε)) ^ ℓ ≤ (𝒮.card : ℝ) →
        ∃ 𝒮' ⊆ 𝒮, IsRobustSunflower ε 𝒮' := by
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1536 / Real.log 2, by positivity, fun {X} _ _ {ℓ} {ε} {𝒮} hℓ hε0 hε1 hCard hSize ↦ ?_⟩
  set r : ℝ := (768 / Real.log 2) * Real.log ((ℓ : ℝ) / ε)
  have hInvGe2 : (2 : ℝ) ≤ (ℓ : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hLogGe : Real.log 2 ≤ Real.log ((ℓ : ℝ) / ε) := Real.log_le_log zero_lt_two hInvGe2
  have hr768 : (768 : ℝ) ≤ r := by
    calc (768 : ℝ) = (768 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ r := mul_le_mul_of_nonneg_left hLogGe (by positivity)
  have hrPos : 0 < r := by linarith
  have hrGt1 : 1 < r := by linarith
  have h2rPos : 0 < 2 * r := by linarith
  have h𝒮Pos : (0 : ℝ) < (𝒮.card : ℝ) := by
    have hEq : (1536 / Real.log 2) * Real.log ((ℓ : ℝ) / ε) = 2 * r := by dsimp only [r]; ring
    rw [hEq] at hSize
    exact lt_of_lt_of_le (pow_pos h2rPos ℓ) hSize
  have h𝒮Ne : 𝒮.Nonempty := Finset.card_pos.mp (by exact_mod_cast h𝒮Pos)
  obtain ⟨K, hKheavy, hKstarNe, hLinkSpread⟩ := exists_max_heavy_core_local hrPos h𝒮Ne
  let 𝒮' := starAt 𝒮 K
  let ℒ := linkAt 𝒮 K
  have hKCardLe : K.card ≤ ℓ := by
    obtain ⟨S₀, hS₀⟩ := hKstarNe
    obtain ⟨hS₀Mem, hKS₀⟩ := mem_starAt.mp hS₀
    exact (Finset.card_le_card hKS₀).trans (hCard S₀ hS₀Mem)
  have hCard2 : 2 ≤ 𝒮'.card := by
    have hPowEq : r⁻¹ ^ K.card * (2 * r) ^ ℓ = (2 : ℝ) ^ ℓ * r ^ (ℓ - K.card) := by
      have hℓEq : ℓ = K.card + (ℓ - K.card) := (Nat.add_sub_cancel' hKCardLe).symm
      have hInvMul : r⁻¹ ^ K.card * r ^ K.card = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hrPos.ne', one_pow]
      calc r⁻¹ ^ K.card * (2 * r) ^ ℓ
            = r⁻¹ ^ K.card * ((2 : ℝ) ^ ℓ * r ^ (K.card + (ℓ - K.card))) := by
              rw [mul_pow, ← hℓEq]
        _ = (2 : ℝ) ^ ℓ * ((r⁻¹ ^ K.card * r ^ K.card) * r ^ (ℓ - K.card)) := by rw [pow_add]; ring
        _ = (2 : ℝ) ^ ℓ * r ^ (ℓ - K.card) := by rw [hInvMul, one_mul]
    have h2Le : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hℓ
    have h1Le : (1 : ℝ) ≤ r ^ (ℓ - K.card) := one_le_pow₀ hrGt1.le
    have hEq2r : (1536 / Real.log 2) * Real.log ((ℓ : ℝ) / ε) = 2 * r := by dsimp only [r]; ring
    have hRealCard : (2 : ℝ) ≤ (𝒮'.card : ℝ) := calc
      (2 : ℝ) ≤ (2 : ℝ) ^ ℓ * 1 := by linarith
      _ ≤ (2 : ℝ) ^ ℓ * r ^ (ℓ - K.card) := mul_le_mul_of_nonneg_left h1Le (by positivity)
      _ = r⁻¹ ^ K.card * (2 * r) ^ ℓ := hPowEq.symm
      _ ≤ r⁻¹ ^ K.card * (𝒮.card : ℝ) :=
          mul_le_mul_of_nonneg_left (hEq2r ▸ hSize) (pow_nonneg (inv_nonneg.mpr hrPos.le) _)
      _ ≤ (𝒮'.card : ℝ) := hKheavy
    exact_mod_cast hRealCard
  have hCore : familyCore 𝒮' = K := familyCore_eq_of_starAt_linkAt hrGt1 hLinkSpread
  have hℒCard : ∀ A ∈ ℒ, A.card ≤ ℓ := fun A hA ↦ by
    obtain ⟨_, hMem⟩ := mem_linkAt.mp hA
    exact (Finset.card_le_card Finset.subset_union_left).trans (hCard _ hMem)
  have hMeas := exists_robustSunflower_of_isRSpread hℓ hε0 hε1 hLinkSpread hℒCard le_rfl
  have hEventEq : {W : Finset X | ∃ A ∈ ℒ, A ⊆ W} =
      {W : Finset X | ∃ S ∈ 𝒮', S \ familyCore 𝒮' ⊆ W} := by
    ext W
    simp only [Set.mem_ofPred_eq, hCore]
    constructor
    · rintro ⟨A, hA, hAW⟩
      obtain ⟨hDisj, hMem⟩ := mem_linkAt.mp hA
      refine ⟨A ∪ K, mem_starAt.mpr ⟨hMem, Finset.subset_union_right⟩, ?_⟩
      rwa [Finset.union_sdiff_cancel_right hDisj]
    · rintro ⟨S, hS, hSW⟩
      refine ⟨S \ K, ?_, hSW⟩
      exact mem_linkAt.mpr ⟨Finset.sdiff_disjoint,
        (Finset.sdiff_union_of_subset (mem_starAt.mp hS).2).symm ▸ (mem_starAt.mp hS).1⟩
  refine ⟨𝒮', starAt_subset 𝒮 K, hCard2, ?_⟩
  rwa [← hEventEq]

/-- **Rao's robust sunflower theorem (uniform sets)**: there exists an absolute constant `C > 0`
such that any `ℓ`-uniform family `𝒮` (`ℓ ≥ 1`) with `|𝒮| ≥ (C log(ℓ / ε))^ℓ` (for
`0 < ε ≤ 1 / 2`) contains an `ε`-robust sunflower `𝒮' ⊆ 𝒮`. -/
theorem exists_robustSunflower_of_card_eq.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} [Fintype X] [DecidableEq X] {ℓ : ℕ} {ε : ℝ}
      {𝒮 : Finset (Finset X)}, 1 ≤ ℓ → 0 < ε → ε ≤ 1 / 2 →
        (∀ S ∈ 𝒮, S.card = ℓ) →
        (C * Real.log ((ℓ : ℝ) / ε)) ^ ℓ ≤ (𝒮.card : ℝ) →
        ∃ 𝒮' ⊆ 𝒮, IsRobustSunflower ε 𝒮' := by
  obtain ⟨C, hC, h⟩ := exists_robustSunflower_of_card_le.{u}
  exact ⟨C, hC, fun hℓ hε0 hε1 hCard hSize ↦ h hℓ hε0 hε1 (fun S hS ↦ (hCard S hS).le) hSize⟩

/-- **Rao's robust sunflower theorem (general `ε > 0`)**: there exists an absolute constant
`C > 0` such that any finite family `𝒮` of sets of size at most `ℓ ≥ 1` with
`|𝒮| ≥ (C log(max(ℓ / ε, 2)))^ℓ` contains an `ε`-robust sunflower `𝒮' ⊆ 𝒮`. -/
theorem exists_robustSunflower_general.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} [Fintype X] [DecidableEq X] {ℓ : ℕ} {ε : ℝ}
      {𝒮 : Finset (Finset X)}, 1 ≤ ℓ → 0 < ε →
        (∀ S ∈ 𝒮, S.card ≤ ℓ) →
        (C * Real.log (max ((ℓ : ℝ) / ε) 2)) ^ ℓ ≤ (𝒮.card : ℝ) →
        ∃ 𝒮' ⊆ 𝒮, IsRobustSunflower ε 𝒮' := by
  obtain ⟨C₀, hC₀, hLe⟩ := exists_robustSunflower_of_card_le.{u}
  have hLog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := max (2 * C₀) (2 / Real.log 2)
  refine ⟨C, by positivity, fun {X} _ _ {ℓ} {ε} {𝒮} hℓ hε0 hCard hSize ↦ ?_⟩
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hLogMaxPos : 0 < Real.log (max ((ℓ : ℝ) / ε) 2) :=
    lt_of_lt_of_le hLog2 (Real.log_le_log zero_lt_two (le_max_right _ _))
  by_cases hεHalf : ε ≤ 1 / 2
  · have hMaxEq : max ((ℓ : ℝ) / ε) 2 = (ℓ : ℝ) / ε :=
      max_eq_left ((le_div_iff₀ hε0).mpr (by linarith))
    have hBase : C₀ * Real.log ((ℓ : ℝ) / ε) ≤ C * Real.log (max ((ℓ : ℝ) / ε) 2) := by
      rw [hMaxEq] at hLogMaxPos ⊢
      exact mul_le_mul_of_nonneg_right
        (le_trans (by linarith) (le_max_left (2 * C₀) (2 / Real.log 2))) hLogMaxPos.le
    exact hLe hℓ hε0 hεHalf hCard
      ((pow_le_pow_left₀ (mul_nonneg hC₀.le (by rw [← hMaxEq]; exact hLogMaxPos.le)) hBase ℓ).trans
        hSize)
  · push Not at hεHalf
    by_cases hεOne : ε < 1
    · have hLogBound : Real.log ((ℓ : ℝ) / (1 / 2)) ≤ 2 * Real.log (max ((ℓ : ℝ) / ε) 2) := by
        have hLe1 : (ℓ : ℝ) / (1 / 2) ≤ (max ((ℓ : ℝ) / ε) 2) ^ 2 :=
          calc (ℓ : ℝ) / (1 / 2) = 2 * (ℓ : ℝ) := by ring
            _ ≤ 2 * ((ℓ : ℝ) / ε) :=
              mul_le_mul_of_nonneg_left ((le_div_iff₀ hε0).mpr (by nlinarith)) zero_le_two
            _ ≤ (max ((ℓ : ℝ) / ε) 2) ^ 2 := by
              rw [sq]
              exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (by positivity)
                (le_trans zero_le_two (le_max_right _ _))
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hLe1
      have hBase : C₀ * Real.log ((ℓ : ℝ) / (1 / 2)) ≤ C * Real.log (max ((ℓ : ℝ) / ε) 2) :=
        calc C₀ * Real.log ((ℓ : ℝ) / (1 / 2))
            ≤ (2 * C₀) * Real.log (max ((ℓ : ℝ) / ε) 2) := by nlinarith [hC₀.le, hLogBound]
          _ ≤ C * Real.log (max ((ℓ : ℝ) / ε) 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hLogMaxPos.le
      have hLogHalfNonneg : 0 ≤ Real.log ((ℓ : ℝ) / (1 / 2)) :=
        Real.log_nonneg ((le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by linarith))
      obtain ⟨𝒮', h𝒮'Sub, h𝒮'RS⟩ := hLe hℓ (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hCard
        ((pow_le_pow_left₀ (mul_nonneg hC₀.le hLogHalfNonneg) hBase ℓ).trans hSize)
      exact ⟨𝒮', h𝒮'Sub, h𝒮'RS.mono_eps hεHalf.le⟩
    · push Not at hεOne
      have hTwoLeBase : (2 : ℝ) ≤ C * Real.log (max ((ℓ : ℝ) / ε) 2) :=
        calc (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp
          _ ≤ C * Real.log 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hLog2.le
          _ ≤ C * Real.log (max ((ℓ : ℝ) / ε) 2) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two (le_max_right _ _))
                (by positivity)
      have hTwoLePow : (2 : ℝ) ≤ (C * Real.log (max ((ℓ : ℝ) / ε) 2)) ^ ℓ :=
        (show (2 : ℝ) ≤ (2 : ℝ) ^ ℓ by simpa using pow_le_pow_right₀ one_le_two hℓ).trans
          (pow_le_pow_left₀ zero_le_two hTwoLeBase ℓ)
      refine ⟨𝒮, Finset.Subset.rfl, by exact_mod_cast hTwoLePow.trans hSize, ?_⟩
      exact le_trans (by linarith)
        (pBiasedMeasure_nonneg ⟨by norm_num, by norm_num⟩ _)

end RaoLemma

/-! ### 5. Non-vacuity and separation check on `Fin 3` -/

section SanityCheck

private lemma cubeProb_eq_decide {X : Type*} [Fintype X] [DecidableEq X] (P : (X → Bool) → Prop)
    [DecidablePred P] :
    cubeProb P = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ Fintype.card X := by
  unfold cubeProb; congr 1; congr 1; congr 1; ext x; simp

private lemma exists_isRobustSunflower_and_not :
    ∃ 𝒮₁ 𝒮₂ : Finset (Finset (Fin 3)),
      IsRobustSunflower (1 / 4) 𝒮₁ ∧ ¬ IsRobustSunflower (1 / 4) 𝒮₂ := by
  let 𝒮₁ : Finset (Finset (Fin 3)) := {{0}, {1}}
  let 𝒮₂ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  have hCore₁ : familyCore 𝒮₁ = ∅ := by ext x; rw [mem_familyCore_iff]; fin_cases x <;> simp [𝒮₁]
  have hCore₂ : familyCore 𝒮₂ = ∅ := by ext x; rw [mem_familyCore_iff]; fin_cases x <;> simp [𝒮₂]
  refine ⟨𝒮₁, 𝒮₂, ?_, ?_⟩
  · rw [isRobustSunflower_iff_cubeProb, hCore₁]
    refine ⟨by decide, ?_⟩
    rw [cubeProb_eq_decide, Fintype.card_fin, show (Finset.univ.filter _).card = 6 by decide]
    norm_num
  · rw [isRobustSunflower_iff_cubeProb, hCore₂]
    rintro ⟨_, hProb⟩
    rw [cubeProb_eq_decide, Fintype.card_fin,
      show (Finset.univ.filter _).card = 4 by decide] at hProb
    norm_num at hProb

end SanityCheck

end SetFamily

end PaperLib
