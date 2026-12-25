-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/Additive/CapSet.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`
-- (11 Dec 2026). License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt).
-- Modifications for Lean 4.37.0 / Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`;
-- any other change is marked `-- PORT:` on the line. Original declarations (namespace `PaperLib`) unchanged.
module

public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.AsymmetricBoundary
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice Rank, Cap Sets, and Quantitative Zero-Sum Triple Counting

This module develops Tao's slice-rank polynomial method, the Ellenberg–Gijswijt exponential upper
bound for cap sets in `Fin d → ZMod 3`, and the quantitative lower bound on zero-sum triples in
`Fin M → ZMod 3` obtained by combining affine-subspace averaging with the tensor-power trick.

1. **Tao's Slice Rank Lemma (`HasSliceRankLe`, `HasSliceRankLe.diag_card_le`)**: Over any
   commutative semiring `K`, a three-tensor `T : I → I → I → K` has slice rank at most `r` if it
   splits into at most `r` rank-one slices factoring off one of the three coordinates. Over any
   field `K` and finite index type `I`, every diagonal tensor (`T x x x ≠ 0` and
   `T x y z ≠ 0 → x = y ∧ y = z`) satisfies `Fintype.card I ≤ r`.
2. **Ellenberg–Gijswijt Cap-Set Bound (`Finset.IsCapSet`, `capSetMonomialCount`)**: A finite
   subset `A ⊆ Fin d → ZMod 3` is a *cap set* if `x + y + z = 0` in `A` forces `x = y = z`
   (equivalently, `A` contains no nontrivial three-term arithmetic progression). Applying Tao's
   slice-rank lemma to `∏ i, (1 - (x i + y i + z i)^2)` yields
   `A.card ≤ 3 * capSetMonomialCount d`, where `capSetMonomialCount d` counts multi-indices
   `α : Fin d → Fin 3` of total degree at most `2 * d / 3`. A rational Chernoff bound with
   parameter `q = 3 / 5` gives `(capSetMonomialCount d : ℚ) ^ 3 ≤ (117649 / 5625 : ℚ) ^ d` and
   `((capSetMonomialCount d : ℝ) / (3 : ℝ) ^ d) ^ 13 ≤ 1 / (3 : ℝ) ^ d`.
3. **Quantitative Zero-Sum Triple Counting (`Finset.card_zeroSumTriples_ge_div_pow`)**: Averaging
   over injective affine subspaces of `Fin M → ZMod 3` via `GL_M(ZMod 3)` transitivity on nonzero
   vectors and greedy triple removal produces a lower bound with constant `1 / 6 ^ 14`; tensoring
   `X` into `Fin (k * M) → ZMod 3` and letting `k → ∞` removes the constant, yielding
   `(X.card : ℝ) ^ 14 / (3 : ℝ) ^ (12 * M) ≤ ((Finset.zeroSumTriples X).card : ℝ)`.
4. **Non-Vacuity and Sharpness Witnesses**: Positive and negative witnesses for `HasSliceRankLe`
   and `Finset.IsCapSet`, together with the sharp equality witness `M = 1`, `X = Finset.univ`
   for `Finset.card_zeroSumTriples_ge_div_pow`.

## Main declarations

* `HasSliceRankLe`, `hasSliceRankLe_def`, `HasSliceRankLe.mono`,
  `HasSliceRankLe.diag_card_le`: slice rank for three-tensors and Tao's Slice Rank Lemma.
* `Finset.IsCapSet`, `Finset.isCapSet_def`, `Finset.isCapSet_iff`, `Finset.IsCapSet.subset`,
  `Finset.isCapSet_empty`, `Finset.isCapSet_singleton`, `Finset.isCapSet_iff_threeAPFree`:
  cap sets in `Fin d → ZMod 3` and equivalence with three-term arithmetic progression freeness.
* `capSetMonomialCount`, `capSetMonomialCount_def`, `capSetMonomialCount_zero`,
  `capSetMonomialCount_one`, `Finset.IsCapSet.card_le_three_mul_capSetMonomialCount`,
  `capSetMonomialCount_pow_three_le`, `capSetMonomialCount_div_pow_thirteen_le`:
  Ellenberg–Gijswijt cap-set bound and rational/real exponential decay bounds.
* `Finset.card_zeroSumTriples_ge_div_pow`: quantitative lower bound on zero-sum triples in
  `Fin M → ZMod 3`.
* `hasSliceRankLe_diag_finTwo`, `not_hasSliceRankLe_diag_finTwo_one`,
  `Finset.isCapSet_finTwo_unitSquare`, `Finset.not_isCapSet_finTwo_line`,
  `Finset.card_zeroSumTriples_univ_finOne`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

/-! ### 1. Tao's Slice Rank Lemma -/

section SliceRank

/-- A three-tensor `T : I → I → I → K` over a commutative semiring `K` has *slice rank at most `r`*
if it can be written as a sum of `r₁ + r₂ + r₃ ≤ r` slices factoring off the first, second, or
third coordinate respectively. -/
def HasSliceRankLe {I K : Type*} [CommSemiring K] (T : I → I → I → K) (r : ℕ) : Prop :=
  ∃ (r₁ r₂ r₃ : ℕ), r₁ + r₂ + r₃ ≤ r ∧
    ∃ (f₁ : Fin r₁ → I → K) (g₁ : Fin r₁ → I → I → K)
      (f₂ : Fin r₂ → I → K) (g₂ : Fin r₂ → I → I → K)
      (f₃ : Fin r₃ → I → K) (g₃ : Fin r₃ → I → I → K),
      ∀ x y z : I, T x y z =
        (∑ a : Fin r₁, f₁ a x * g₁ a y z) +
        (∑ b : Fin r₂, f₂ b y * g₂ b x z) +
        (∑ c : Fin r₃, f₃ c z * g₃ c x y)

theorem hasSliceRankLe_def {I K : Type*} [CommSemiring K] (T : I → I → I → K) (r : ℕ) :
    HasSliceRankLe T r ↔
      ∃ (r₁ r₂ r₃ : ℕ), r₁ + r₂ + r₃ ≤ r ∧
        ∃ (f₁ : Fin r₁ → I → K) (g₁ : Fin r₁ → I → I → K)
          (f₂ : Fin r₂ → I → K) (g₂ : Fin r₂ → I → I → K)
          (f₃ : Fin r₃ → I → K) (g₃ : Fin r₃ → I → I → K),
          ∀ x y z : I, T x y z =
            (∑ a : Fin r₁, f₁ a x * g₁ a y z) +
            (∑ b : Fin r₂, f₂ b y * g₂ b x z) +
            (∑ c : Fin r₃, f₃ c z * g₃ c x y) :=
  Iff.rfl

/-- Slice rank bounds are monotone in `r`. -/
theorem HasSliceRankLe.mono {I K : Type*} [CommSemiring K] {T : I → I → I → K} {r s : ℕ}
    (h : HasSliceRankLe T r) (hrs : r ≤ s) : HasSliceRankLe T s := by
  rcases h with ⟨r₁, r₂, r₃, hle, rest⟩
  exact ⟨r₁, r₂, r₃, hle.trans hrs, rest⟩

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
    ∃ c ∈ V, Module.finrank K V ≤ (Finset.univ.filter fun x : I ↦ c x ≠ 0).card := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ c ∈ V, (Finset.univ.filter fun x : I ↦ c x ≠ 0).card = k
  have hP0 : P 0 := ⟨0, V.zero_mem, by simp⟩
  let k₀ : ℕ := Nat.findGreatest P (Fintype.card I)
  have hk₀ : P k₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  rcases hk₀ with ⟨c, hcV, hc_card⟩
  have hc_max : ∀ c' ∈ V, (Finset.univ.filter fun x : I ↦ c' x ≠ 0).card ≤ k₀ := fun c' hc' ↦
    Nat.le_findGreatest ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) ⟨c', hc', rfl⟩
  let S : Finset I := Finset.univ.filter fun x : I ↦ c x ≠ 0
  refine ⟨c, hcV, ?_⟩
  change Module.finrank K V ≤ S.card
  by_contra hlt
  push Not at hlt
  let ρ : V →ₗ[K] ({x // x ∈ S} → K) :=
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
  have hv_zero_on_S : ∀ x ∈ S, v.1 x = 0 := fun x hx ↦ congrFun hv_ker ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I, v.1 x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (funext hall))
  have hx₀_notMem : x₀ ∉ S := fun hx₀S ↦ hx₀ (hv_zero_on_S x₀ hx₀S)
  have hc_x₀ : c x₀ = 0 := by
    by_contra hne; exact hx₀_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  let S' : Finset I := Finset.univ.filter fun x : I ↦ (c + v.1) x ≠ 0
  have hsub : S ⊂ S' := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x₀, ?_, hx₀_notMem⟩
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, hc_x₀, zero_add]
      exact hx₀
    · intro x hx
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        hv_zero_on_S x hx, add_zero]
      exact (Finset.mem_filter.mp hx).2
  have hcard_lt : S.card < S'.card := Finset.card_lt_card hsub
  have hcard_le : S'.card ≤ S.card := hc_card.symm ▸ hc_max (c + v.1) (V.add_mem hcV v.2)
  omega

/-- **Tao's Slice Rank Lemma**: over any field `K` and finite index type `I`, if a three-tensor
`T : I → I → I → K` is nonzero on the diagonal and vanishes off the diagonal, then any slice-rank
upper bound `r` satisfies `Fintype.card I ≤ r`. -/
theorem HasSliceRankLe.diag_card_le {I K : Type*} [Field K] [Fintype I]
    {T : I → I → I → K} {r : ℕ}
    (hdiag : ∀ x : I, T x x x ≠ 0)
    (hoff : ∀ x y z : I, T x y z ≠ 0 → x = y ∧ y = z)
    (hr : HasSliceRankLe T r) :
    Fintype.card I ≤ r := by
  classical
  rcases hr with ⟨r₁, r₂, r₃, hsum, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
  let Φ : (I → K) →ₗ[K] (Fin r₁ → K) :=
    { toFun := fun c a ↦ ∑ x : I, c x * f₁ a x
      map_add' := fun c₁ c₂ ↦ by ext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun k c ↦ by ext a; simp [mul_assoc, ← Finset.mul_sum] }
  have hrank_nullity : Fintype.card I ≤ r₁ + Module.finrank K (LinearMap.ker Φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have hdom : Module.finrank K (I → K) = Fintype.card I := Module.finrank_fintype_fun_eq_card K
    have hcod : Module.finrank K (LinearMap.range Φ) ≤ r₁ :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_fin r₁)
    omega
  obtain ⟨c, hcV, hfinrank_le_S⟩ := exists_mem_support_card_ge_finrank (LinearMap.ker Φ)
  let S : Finset I := Finset.univ.filter fun x : I ↦ c x ≠ 0
  have hfinrank_le_S' : Module.finrank K (LinearMap.ker Φ) ≤ S.card := hfinrank_le_S
  let M : Matrix I I K := Matrix.of fun y z ↦ ∑ x : I, c x * T x y z
  have hM_diag : M = Matrix.diagonal (fun y ↦ c y * T y y y) := by
    ext y z
    simp only [M, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte]
      refine Finset.sum_eq_single y (fun x _ hxy ↦ ?_) (fun hy ↦ absurd (Finset.mem_univ y) hy)
      have hT0 : T x y y = 0 := by by_contra hne; exact hxy (hoff x y y hne).1
      rw [hT0, mul_zero]
    · simp only [hyz, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hT0 : T x y z = 0 := by by_contra hne; exact hyz (hoff x y z hne).2
      rw [hT0, mul_zero]
  have hM_rank_eq : M.rank = S.card := by
    rw [hM_diag, Matrix.rank_diagonal]
    have hiff : ∀ y : I, c y * T y y y ≠ 0 ↔ y ∈ S := fun y ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mul_ne_zero_iff,
        and_iff_left (hdiag y)]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight hiff)).trans (Fintype.card_coe S)
  have hM_decomp : M =
      (∑ b : Fin r₂, Matrix.vecMulVec (f₂ b) (fun z ↦ ∑ x : I, c x * g₂ b x z)) +
      (∑ a : Fin r₃, Matrix.vecMulVec (fun y ↦ ∑ x : I, c x * g₃ a x y) (f₃ a)) := by
    ext y z
    simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hstep : ∑ x : I, c x * T x y z =
        (∑ x : I, ∑ a : Fin r₁, c x * (f₁ a x * g₁ a y z)) +
        (∑ x : I, ∑ b : Fin r₂, c x * (f₂ b y * g₂ b x z)) +
        (∑ x : I, ∑ a : Fin r₃, c x * (f₃ a z * g₃ a x y)) := by
      simp_rw [hT, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep]
    have h1 : ∑ x : I, ∑ a : Fin r₁, c x * (f₁ a x * g₁ a y z) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hc0 : ∑ x : I, c x * f₁ a x = 0 := congrFun hcV a
      calc ∑ x : I, c x * (f₁ a x * g₁ a y z)
          = (∑ x : I, c x * f₁ a x) * g₁ a y z := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = 0 := by rw [hc0, zero_mul]
    have h2 : ∑ x : I, ∑ b : Fin r₂, c x * (f₂ b y * g₂ b x z) =
        ∑ b : Fin r₂, f₂ b y * ∑ x : I, c x * g₂ b x z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have h3 : ∑ x : I, ∑ a : Fin r₃, c x * (f₃ a z * g₃ a x y) =
        ∑ a : Fin r₃, (∑ x : I, c x * g₃ a x y) * f₃ a z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, zero_add, h2, h3]
  have hM_rank_le : M.rank ≤ r₂ + r₃ := by
    rw [hM_decomp]
    refine (matrix_rank_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (matrix_rank_sum_le _ _).trans <|
        (Finset.sum_le_sum fun _ _ ↦ Matrix.rank_vecMulVec_le _ _).trans_eq (by simp)
    · exact (matrix_rank_sum_le _ _).trans <|
        (Finset.sum_le_sum fun _ _ ↦ Matrix.rank_vecMulVec_le _ _).trans_eq (by simp)
  omega

end SliceRank

/-! ### 2. Ellenberg–Gijswijt Cap-Set Bound in `Fin d → ZMod 3` -/

namespace Finset

/-- A finite subset `A ⊆ Fin d → ZMod 3` is a *cap set* if it contains no nontrivial zero-sum
triple, i.e., `x + y + z = 0` for `x, y, z ∈ A` implies `x = y` and `y = z`. -/
def IsCapSet {d : ℕ} (A : Finset (Fin d → ZMod 3)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z

theorem isCapSet_def {d : ℕ} (A : Finset (Fin d → ZMod 3)) :
    A.IsCapSet = (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z) :=
  rfl

@[simp, grind =]
theorem isCapSet_iff {d : ℕ} (A : Finset (Fin d → ZMod 3)) :
    A.IsCapSet ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z :=
  Iff.rfl

/-- Every subset of a cap set is a cap set. -/
theorem IsCapSet.subset {d : ℕ} {A B : Finset (Fin d → ZMod 3)} (hB : B.IsCapSet) (hAB : A ⊆ B) :
    A.IsCapSet :=
  fun x hx y hy z hz hxyz ↦ hB x (hAB hx) y (hAB hy) z (hAB hz) hxyz

/-- The empty set in `Fin d → ZMod 3` is a cap set. -/
theorem isCapSet_empty {d : ℕ} : (∅ : Finset (Fin d → ZMod 3)).IsCapSet :=
  fun x hx ↦ absurd hx (notMem_empty x)

/-- Every singleton subset of `Fin d → ZMod 3` is a cap set. -/
theorem isCapSet_singleton {d : ℕ} (a : Fin d → ZMod 3) :
    ({a} : Finset (Fin d → ZMod 3)).IsCapSet := by
  intro x hx y hy z hz _
  rw [mem_singleton] at hx hy hz
  exact ⟨hx.trans hy.symm, hy.trans hz.symm⟩

private lemma add_self_add_self_zmod3 {d : ℕ} (y : Fin d → ZMod 3) : y + y + y = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  have h3 : (3 : ZMod 3) = 0 := rfl
  calc y i + y i + y i = (3 : ZMod 3) * y i := by ring
    _ = 0 := by rw [h3, zero_mul]

private lemma two_nsmul_eq_neg_zmod3 {d : ℕ} (y : Fin d → ZMod 3) : 2 • y = -y := by
  rw [eq_neg_iff_add_eq_zero, two_nsmul]
  exact add_self_add_self_zmod3 y

/-- A finite subset `A ⊆ Fin d → ZMod 3` is a cap set if and only if it contains no nontrivial
three-term arithmetic progression (`x + z = 2 • y` implies `x = y = z`). -/
theorem isCapSet_iff_threeAPFree {d : ℕ} (A : Finset (Fin d → ZMod 3)) :
    A.IsCapSet ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 • y → x = y ∧ y = z := by
  have heq : ∀ x y z : Fin d → ZMod 3, x + y + z = 0 ↔ x + z = 2 • y := fun x y z ↦ by
    rw [two_nsmul_eq_neg_zmod3, eq_neg_iff_add_eq_zero]
    constructor <;> intro h <;> simpa [add_assoc, add_comm, add_left_comm] using h
  simp only [isCapSet_def, heq]

end Finset

section CapSetBound

/-- Number of monomials in `d` variables with individual degrees in `{0, 1, 2}` and total degree
at most `2 * d / 3`. -/
def capSetMonomialCount (d : ℕ) : ℕ :=
  (Finset.univ.filter fun α : Fin d → Fin 3 ↦ (∑ i : Fin d, (α i : ℕ)) ≤ 2 * d / 3).card

theorem capSetMonomialCount_def (d : ℕ) :
    capSetMonomialCount d =
      (Finset.univ.filter fun α : Fin d → Fin 3 ↦ (∑ i : Fin d, (α i : ℕ)) ≤ 2 * d / 3).card :=
  rfl

@[simp]
theorem capSetMonomialCount_zero : capSetMonomialCount 0 = 1 := by
  decide

@[simp]
theorem capSetMonomialCount_one : capSetMonomialCount 1 = 1 := by
  decide

private lemma one_sub_sq_zmod3 (u : ZMod 3) :
    (1 : ZMod 3) - u ^ 2 = if u = 0 then 1 else 0 := by
  fin_cases u <;> decide

private def singleCoordTerm (a b c : ZMod 3) : Fin 7 → ZMod 3
  | 0 => 1
  | 1 => 2 * a ^ 2
  | 2 => 2 * b ^ 2
  | 3 => 2 * c ^ 2
  | 4 => a * b
  | 5 => a * c
  | 6 => b * c

private def singleCoordDeg₁ : Fin 7 → Fin 3
  | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 0

private def singleCoordDeg₂ : Fin 7 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 1

private def singleCoordDeg₃ : Fin 7 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 1

private def singleCoordCoeff7 : Fin 7 → ZMod 3
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 1

private lemma singleCoordDeg_sum_le (s : Fin 7) :
    (singleCoordDeg₁ s : ℕ) + (singleCoordDeg₂ s : ℕ) + (singleCoordDeg₃ s : ℕ) ≤ 2 := by
  fin_cases s <;> decide

private lemma singleCoordTerm_eq (s : Fin 7) (a b c : ZMod 3) :
    singleCoordTerm a b c s =
      singleCoordCoeff7 s * a ^ (singleCoordDeg₁ s : ℕ) *
        b ^ (singleCoordDeg₂ s : ℕ) * c ^ (singleCoordDeg₃ s : ℕ) := by
  fin_cases s <;>
    simp [singleCoordTerm, singleCoordCoeff7, singleCoordDeg₁, singleCoordDeg₂, singleCoordDeg₃]

private lemma one_sub_add_add_sq_eq_sum_fin7 (a b c : ZMod 3) :
    (1 : ZMod 3) - (a + b + c) ^ 2 = ∑ s : Fin 7, singleCoordTerm a b c s := by
  have hpoly : (1 : ZMod 3) - (a + b + c) ^ 2 =
      1 + 2 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 + a * b + a * c + b * c := by
    have hring : (1 : ZMod 3) - (a + b + c) ^ 2 -
        (1 + 2 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 + a * b + a * c + b * c) =
        -(3 : ZMod 3) * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c) := by ring
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [h3, neg_zero, zero_mul] at hring
    exact sub_eq_zero.mp hring
  rw [hpoly]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change _ = singleCoordTerm a b c 0 + (singleCoordTerm a b c 1 + (singleCoordTerm a b c 2 +
    (singleCoordTerm a b c 3 + (singleCoordTerm a b c 4 + (singleCoordTerm a b c 5 +
      singleCoordTerm a b c 6)))))
  simp only [singleCoordTerm]
  ring

private lemma capSetTensor_hasSliceRankLe {d : ℕ} (A : Finset (Fin d → ZMod 3)) :
    HasSliceRankLe
      (fun x y z : {x : Fin d → ZMod 3 // x ∈ A} ↦
        ∏ i : Fin d, ((1 : ZMod 3) - (x.1 i + y.1 i + z.1 i) ^ 2))
      (3 * capSetMonomialCount d) := by
  classical
  let I := {x : Fin d → ZMod 3 // x ∈ A}
  let proj₁ : (Fin d → Fin 7) → Fin d → Fin 3 := fun φ i ↦ singleCoordDeg₁ (φ i)
  let proj₂ : (Fin d → Fin 7) → Fin d → Fin 3 := fun φ i ↦ singleCoordDeg₂ (φ i)
  let proj₃ : (Fin d → Fin 7) → Fin d → Fin 3 := fun φ i ↦ singleCoordDeg₃ (φ i)
  let degSum : (Fin d → Fin 3) → ℕ := fun μ ↦ ∑ i : Fin d, (μ i : ℕ)
  let Ω : Finset (Fin d → Fin 7) := Finset.univ
  let Ω₁ := Ω.filter fun φ ↦ degSum (proj₁ φ) ≤ 2 * d / 3
  let Ω₂ := Ω.filter fun φ ↦ ¬ (degSum (proj₁ φ) ≤ 2 * d / 3) ∧ degSum (proj₂ φ) ≤ 2 * d / 3
  let Ω₃ := Ω.filter fun φ ↦
    ¬ (degSum (proj₁ φ) ≤ 2 * d / 3) ∧ ¬ (degSum (proj₂ φ) ≤ 2 * d / 3)
  have hΩ₃_deg : ∀ φ ∈ Ω₃, degSum (proj₃ φ) ≤ 2 * d / 3 := fun φ hφ ↦ by
    have hcond := (Finset.mem_filter.mp hφ).2
    have htot : degSum (proj₁ φ) + degSum (proj₂ φ) + degSum (proj₃ φ) ≤ 2 * d :=
      calc degSum (proj₁ φ) + degSum (proj₂ φ) + degSum (proj₃ φ)
          = ∑ i : Fin d, ((singleCoordDeg₁ (φ i) : ℕ) + (singleCoordDeg₂ (φ i) : ℕ) +
              (singleCoordDeg₃ (φ i) : ℕ)) := by
            simp only [degSum, proj₁, proj₂, proj₃, ← Finset.sum_add_distrib]
        _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ ↦ singleCoordDeg_sum_le (φ i)
        _ = 2 * d := by simp [mul_comm]
    omega
  have hΩ_union : Ω = Ω₁ ∪ (Ω₂ ∪ Ω₃) := by
    ext φ; simp only [Ω₁, Ω₂, Ω₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : degSum (proj₁ φ) ≤ 2 * d / 3 <;>
      by_cases h2 : degSum (proj₂ φ) ≤ 2 * d / 3 <;> simp [h1, h2]
  have hdisj₁ : Disjoint Ω₁ (Ω₂ ∪ Ω₃) := Finset.disjoint_left.mpr fun φ h1 h23 ↦ by
    have hle := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact (Finset.mem_filter.mp h2).2.1 hle
    · exact (Finset.mem_filter.mp h3).2.1 hle
  have hdisj₂₃ : Disjoint Ω₂ Ω₃ := Finset.disjoint_left.mpr fun φ h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2.2
  let Mlow : Finset (Fin d → Fin 3) := Finset.univ.filter fun μ ↦ degSum μ ≤ 2 * d / 3
  let eM : Fin (capSetMonomialCount d) ≃ {μ // μ ∈ Mlow} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let mon : (Fin d → Fin 3) → I → ZMod 3 := fun μ x ↦ ∏ i : Fin d, (x.1 i) ^ (μ i : ℕ)
  let cProd : (Fin d → Fin 7) → ZMod 3 := fun φ ↦ ∏ i : Fin d, singleCoordCoeff7 (φ i)
  have hfiber : ∀ (S : Finset (Fin d → Fin 7)) (p : (Fin d → Fin 7) → Fin d → Fin 3)
      (hp : ∀ φ ∈ S, p φ ∈ Mlow) (u : I) (r : (Fin d → Fin 7) → ZMod 3),
      ∑ φ ∈ S, mon (p φ) u * r φ =
        ∑ a : Fin (capSetMonomialCount d),
          mon (eM a).1 u * ∑ φ ∈ S.filter (fun φ ↦ p φ = (eM a).1), r φ := by
    intro S p hp u r
    rw [← Finset.sum_fiberwise_of_maps_to hp, ← Finset.sum_coe_sort Mlow, ← Equiv.sum_comp eM]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
  refine ⟨capSetMonomialCount d, capSetMonomialCount d, capSetMonomialCount d, by omega,
    (fun a x ↦ mon (eM a).1 x),
    (fun a y z ↦ ∑ φ ∈ Ω₁.filter (fun φ ↦ proj₁ φ = (eM a).1),
      cProd φ * mon (proj₂ φ) y * mon (proj₃ φ) z),
    (fun b y ↦ mon (eM b).1 y),
    (fun b x z ↦ ∑ φ ∈ Ω₂.filter (fun φ ↦ proj₂ φ = (eM b).1),
      cProd φ * mon (proj₁ φ) x * mon (proj₃ φ) z),
    (fun c z ↦ mon (eM c).1 z),
    (fun c x y ↦ ∑ φ ∈ Ω₃.filter (fun φ ↦ proj₃ φ = (eM c).1),
      cProd φ * mon (proj₁ φ) x * mon (proj₂ φ) y), ?_⟩
  intro x y z
  dsimp only
  have hT_expand : (∏ i : Fin d, ((1 : ZMod 3) - (x.1 i + y.1 i + z.1 i) ^ 2)) =
      ∑ φ ∈ Ω, cProd φ * mon (proj₁ φ) x * mon (proj₂ φ) y * mon (proj₃ φ) z := by
    simp only [one_sub_add_add_sq_eq_sum_fin7, singleCoordTerm_eq]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    simp only [cProd, mon, proj₁, proj₂, proj₃, ← Finset.prod_mul_distrib]
  rw [hT_expand, hΩ_union, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂₃, ← add_assoc]
  congr 1
  · congr 1
    · calc ∑ φ ∈ Ω₁, cProd φ * mon (proj₁ φ) x * mon (proj₂ φ) y * mon (proj₃ φ) z
          = ∑ φ ∈ Ω₁, mon (proj₁ φ) x * (cProd φ * mon (proj₂ φ) y * mon (proj₃ φ) z) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hfiber Ω₁ proj₁
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩) x _
    · calc ∑ φ ∈ Ω₂, cProd φ * mon (proj₁ φ) x * mon (proj₂ φ) y * mon (proj₃ φ) z
          = ∑ φ ∈ Ω₂, mon (proj₂ φ) y * (cProd φ * mon (proj₁ φ) x * mon (proj₃ φ) z) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hfiber Ω₂ proj₂
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.2⟩)
            y _
  · calc ∑ φ ∈ Ω₃, cProd φ * mon (proj₁ φ) x * mon (proj₂ φ) y * mon (proj₃ φ) z
        = ∑ φ ∈ Ω₃, mon (proj₃ φ) z * (cProd φ * mon (proj₁ φ) x * mon (proj₂ φ) y) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := hfiber Ω₃ proj₃
          (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΩ₃_deg φ hφ⟩) z _

/-- **Ellenberg–Gijswijt Cap-Set Theorem**: every cap set `A ⊆ Fin d → ZMod 3` has cardinality at
most `3 * capSetMonomialCount d`. -/
theorem Finset.IsCapSet.card_le_three_mul_capSetMonomialCount {d : ℕ}
    {A : Finset (Fin d → ZMod 3)} (hA : A.IsCapSet) :
    A.card ≤ 3 * capSetMonomialCount d := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let I := {x : Fin d → ZMod 3 // x ∈ A}
  let T : I → I → I → ZMod 3 :=
    fun x y z ↦ ∏ i : Fin d, ((1 : ZMod 3) - (x.1 i + y.1 i + z.1 i) ^ 2)
  have hdiag : ∀ x : I, T x x x ≠ 0 := fun x ↦ by
    have hprod : T x x x = 1 := Finset.prod_eq_one fun i _ ↦ by
      have h0 : x.1 i + x.1 i + x.1 i = 0 := by
        simpa [Pi.add_apply, Pi.zero_apply] using congrFun (Finset.add_self_add_self_zmod3 x.1) i
      rw [h0, one_sub_sq_zmod3]; simp
    rw [hprod]; exact one_ne_zero
  have hoff : ∀ x y z : I, T x y z ≠ 0 → x = y ∧ y = z := fun x y z hne ↦ by
    have hsum0 : x.1 + y.1 + z.1 = 0 := by
      ext i
      simp only [Pi.add_apply, Pi.zero_apply]
      have hi : (1 : ZMod 3) - (x.1 i + y.1 i + z.1 i) ^ 2 ≠ 0 :=
        fun hzero ↦ hne (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
      rw [one_sub_sq_zmod3] at hi
      by_contra hne0
      simp [hne0] at hi
    rcases hA x.1 x.2 y.1 y.2 z.1 z.2 hsum0 with ⟨hxy, hyz⟩
    exact ⟨Subtype.ext hxy, Subtype.ext hyz⟩
  simpa only [I, Fintype.card_coe] using
    (capSetTensor_hasSliceRankLe A).diag_card_le hdiag hoff

/-- Rational exponential bound on `capSetMonomialCount d`, obtained via the Chernoff parameter
`q = 3 / 5`. -/
theorem capSetMonomialCount_pow_three_le (d : ℕ) :
    (capSetMonomialCount d : ℚ) ^ 3 ≤ (117649 / 5625 : ℚ) ^ d := by
  let q : ℚ := 3 / 5
  have hq_pos : (0 : ℚ) < q := by norm_num [q]
  have hq_le : q ≤ 1 := by norm_num [q]
  let Mlow : Finset (Fin d → Fin 3) :=
    Finset.univ.filter fun α : Fin d → Fin 3 ↦ (∑ i : Fin d, (α i : ℕ)) ≤ 2 * d / 3
  have hsum_all : ∑ α : Fin d → Fin 3, q ^ (∑ i : Fin d, (α i : ℕ)) = (49 / 25 : ℚ) ^ d := by
    have h1 : ∀ α : Fin d → Fin 3,
        q ^ (∑ i : Fin d, (α i : ℕ)) = ∏ i : Fin d, q ^ (α i : ℕ) :=
      fun α ↦ (Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (α i : ℕ)) q).symm
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (a : Fin 3) ↦ q ^ (a : ℕ))]
    have hcoord : ∑ a : Fin 3, q ^ (a : ℕ) = 49 / 25 := by
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, q]; norm_num
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_low : (capSetMonomialCount d : ℚ) ^ 3 * q ^ (2 * d) ≤ ((49 / 25 : ℚ) ^ d) ^ 3 := by
    have hmul : (capSetMonomialCount d : ℚ) ^ 3 * q ^ (2 * d) =
        ∑ α ∈ Mlow, ∑ β ∈ Mlow, ∑ γ ∈ Mlow, q ^ (2 * d) := by
      simp [Mlow, capSetMonomialCount_def, pow_three, mul_assoc]
    rw [hmul, ← hsum_all]
    have hrhs : (∑ α : Fin d → Fin 3, q ^ (∑ i : Fin d, (α i : ℕ))) ^ 3 =
        ∑ α : Fin d → Fin 3, ∑ β : Fin d → Fin 3, ∑ γ : Fin d → Fin 3,
          q ^ (∑ i : Fin d, (α i : ℕ)) * q ^ (∑ i : Fin d, (β i : ℕ)) *
            q ^ (∑ i : Fin d, (γ i : ℕ)) := by
      simp_rw [pow_three, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [hrhs]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).trans' ?_
    refine Finset.sum_le_sum fun α hα ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).trans' ?_
    refine Finset.sum_le_sum fun β hβ ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
        (fun _ _ _ ↦ by positivity)).trans' ?_
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hα_le := (Finset.mem_filter.mp hα).2
    have hβ_le := (Finset.mem_filter.mp hβ).2
    have hγ_le := (Finset.mem_filter.mp hγ).2
    have htot : (∑ i : Fin d, (α i : ℕ)) + (∑ i : Fin d, (β i : ℕ)) +
        (∑ i : Fin d, (γ i : ℕ)) ≤ 2 * d := by omega
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hq_pos.le hq_le htot
  have hq2d : q ^ (2 * d) = (9 / 25 : ℚ) ^ d := by rw [pow_mul]; norm_num [q]
  have hrhs_eq : ((49 / 25 : ℚ) ^ d) ^ 3 = (117649 / 5625 : ℚ) ^ d * (9 / 25 : ℚ) ^ d := by
    rw [← mul_pow, ← pow_mul, mul_comm d 3, pow_mul]; norm_num
  rw [hq2d, hrhs_eq] at hsum_low
  exact le_of_mul_le_mul_right hsum_low (by positivity)

/-- Real decay bound `((capSetMonomialCount d : ℝ) / 3^d)^13 ≤ 1 / 3^d`. -/
theorem capSetMonomialCount_div_pow_thirteen_le (d : ℕ) :
    ((capSetMonomialCount d : ℝ) / (3 : ℝ) ^ d) ^ 13 ≤ 1 / (3 : ℝ) ^ d := by
  have hrat : (capSetMonomialCount d : ℝ) ^ 3 ≤ (117649 / 5625 : ℝ) ^ d := by
    have h : (((capSetMonomialCount d : ℚ) ^ 3 : ℚ) : ℝ) ≤
        (((117649 / 5625 : ℚ) ^ d : ℚ) : ℝ) := Rat.cast_le.mpr (capSetMonomialCount_pow_three_le d)
    simpa only [Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using h
  refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
  have hbase : (117649 / 5625 : ℝ) ^ 13 / (3 : ℝ) ^ 39 ≤ 1 / 27 := by norm_num
  have hid1 : (((capSetMonomialCount d : ℝ) / (3 : ℝ) ^ d) ^ 13) ^ 3 =
      ((capSetMonomialCount d : ℝ) ^ 3) ^ 13 / (3 : ℝ) ^ (39 * d) := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 2; ring
  have hid2 : ((117649 / 5625 : ℝ) ^ d) ^ 13 / (3 : ℝ) ^ (39 * d) =
      ((117649 / 5625 : ℝ) ^ 13 / (3 : ℝ) ^ 39) ^ d := by
    rw [div_pow ((117649 / 5625 : ℝ) ^ 13) ((3 : ℝ) ^ 39) d,
      ← pow_mul (117649 / 5625 : ℝ) d 13, ← pow_mul (117649 / 5625 : ℝ) 13 d,
      pow_mul (3 : ℝ) 39 d, mul_comm d 13]
  have hid3 : (1 / 27 : ℝ) ^ d = (1 / (3 : ℝ) ^ d) ^ 3 := by
    rw [div_pow (1 : ℝ) ((3 : ℝ) ^ d) 3, div_pow (1 : ℝ) (27 : ℝ) d, one_pow, one_pow,
      ← pow_mul, mul_comm d 3, pow_mul]
    norm_num
  calc (((capSetMonomialCount d : ℝ) / (3 : ℝ) ^ d) ^ 13) ^ 3
      = ((capSetMonomialCount d : ℝ) ^ 3) ^ 13 / (3 : ℝ) ^ (39 * d) := hid1
    _ ≤ ((117649 / 5625 : ℝ) ^ d) ^ 13 / (3 : ℝ) ^ (39 * d) := by gcongr
    _ = ((117649 / 5625 : ℝ) ^ 13 / (3 : ℝ) ^ 39) ^ d := hid2
    _ ≤ (1 / 27 : ℝ) ^ d := by gcongr
    _ = (1 / (3 : ℝ) ^ d) ^ 3 := hid3

end CapSetBound

/-! ### 3. Quantitative Zero-Sum Triple Counting in `Fin M → ZMod 3` -/

section ZeroSumTripleCounting

private def offDiagZeroSumTriples {N : ℕ} (S : Finset (Fin N → ZMod 3)) :
    Finset ((Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3)) :=
  (Finset.zeroSumTriples S).filter fun t ↦ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)

private lemma mem_offDiagZeroSumTriples {N : ℕ} {S : Finset (Fin N → ZMod 3)}
    {t : (Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3)} :
    t ∈ offDiagZeroSumTriples S ↔
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 + t.2.1 + t.2.2 = 0 ∧ t.1 ≠ t.2.1 := by
  simp only [offDiagZeroSumTriples, Finset.mem_filter, Finset.mem_zeroSumTriples]
  constructor
  · rintro ⟨⟨h1, h2, h3, hsum⟩, hne⟩
    refine ⟨h1, h2, h3, hsum, fun h12 ↦ hne ⟨h12, ?_⟩⟩
    have h3eq := Finset.add_self_add_self_zmod3 t.1
    rw [← h12] at hsum
    have h22 : t.2.2 = t.1 := by
      simpa using congrArg (fun v ↦ v - (t.1 + t.1)) (hsum.trans h3eq.symm)
    exact h12.symm.trans h22.symm
  · rintro ⟨h1, h2, h3, hsum, h12⟩
    exact ⟨⟨h1, h2, h3, hsum⟩, fun h ↦ h12 h.1⟩

private lemma card_le_three_mul_capSetMonomialCount_add_offDiag {d : ℕ} :
    ∀ n : ℕ, ∀ S : Finset (Fin d → ZMod 3), S.card = n →
      S.card ≤ 3 * capSetMonomialCount d + (offDiagZeroSumTriples S).card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hn
    by_cases hcap : S.IsCapSet
    · exact hcap.card_le_three_mul_capSetMonomialCount.trans (Nat.le_add_right _ _)
    · rw [Finset.isCapSet_def] at hcap
      push Not at hcap
      rcases hcap with ⟨x, hx, y, hy, z, hz, hsum, hne⟩
      have hxyz : (x, y, z) ∈ offDiagZeroSumTriples S := by
        simp only [offDiagZeroSumTriples, Finset.mem_filter, Finset.mem_zeroSumTriples]
        exact ⟨⟨hx, hy, hz, hsum⟩, fun ⟨h1, h2⟩ ↦ hne h1 h2⟩
      have hih := ih (S.erase x).card (hn ▸ Finset.card_erase_lt_of_mem hx) (S.erase x) rfl
      have hsub : offDiagZeroSumTriples (S.erase x) ⊂ offDiagZeroSumTriples S := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨(x, y, z), hxyz,
            fun hm ↦ (Finset.notMem_erase x S) (mem_offDiagZeroSumTriples.mp hm).1⟩
        · intro t ht
          rcases mem_offDiagZeroSumTriples.mp ht with ⟨h1, h2, h3, hs, h12⟩
          exact mem_offDiagZeroSumTriples.mpr
            ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2,
              Finset.mem_of_mem_erase h3, hs, h12⟩
      have hlt := Finset.card_lt_card hsub
      have hS_eq := Finset.card_erase_add_one hx
      omega

private lemma exists_inv_matrix_mulVec_single {M : ℕ} {K : Type*} [Field K]
    (w : Fin M → K) (i₀ : Fin M) (hw : w i₀ ≠ 0) :
    ∃ A B : Matrix (Fin M) (Fin M) K,
      A * B = 1 ∧ B * A = 1 ∧ A.mulVec (Pi.single i₀ 1) = w := by
  classical
  let A : Matrix (Fin M) (Fin M) K :=
    Matrix.of fun i j ↦ if j = i₀ then w i else if i = j then 1 else 0
  let B : Matrix (Fin M) (Fin M) K :=
    Matrix.of fun i j ↦
      if j = i₀ then (if i = i₀ then (w i₀)⁻¹ else -(w i) * (w i₀)⁻¹)
      else if i = j then 1 else 0
  refine ⟨A, B, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, A, B, Matrix.of_apply]
    by_cases hj : j = i₀
    · subst hj
      by_cases hi : i = j
      · subst hi
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki, Ne.symm hki])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp [mul_inv_cancel₀ hw]
      · simp only [↓reduceIte, hi]
        rw [Finset.sum_eq_add j i (Ne.symm hi)
          (fun k _ ⟨hkj, hki⟩ ↦ by simp [hkj, Ne.symm hki])
          (fun h ↦ absurd (Finset.mem_univ j) h) (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp [hi]
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [hj]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, A, B, Matrix.of_apply]
    by_cases hj : j = i₀
    · subst hj
      by_cases hi : i = j
      · subst hi
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki, Ne.symm hki])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp [inv_mul_cancel₀ hw]
      · simp only [↓reduceIte, hi]
        rw [Finset.sum_eq_add j i (Ne.symm hi)
          (fun k _ ⟨hkj, hki⟩ ↦ by simp [hkj, Ne.symm hki])
          (fun h ↦ absurd (Finset.mem_univ j) h) (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp only [↓reduceIte, hi, one_mul]
        have hring : -w i * (w j)⁻¹ * w j + w i = -(w i * ((w j)⁻¹ * w j)) + w i := by ring
        rw [hring, inv_mul_cancel₀ hw, mul_one, neg_add_cancel]
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [hj]
  · ext i
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [hji])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp

private lemma exists_inv_matrix_mulVec_eq {M : ℕ} {K : Type*} [Field K]
    (w₁ w₂ : Fin M → K) (hw₁ : ∃ i, w₁ i ≠ 0) (hw₂ : ∃ i, w₂ i ≠ 0) :
    ∃ U V : Matrix (Fin M) (Fin M) K,
      U * V = 1 ∧ V * U = 1 ∧ U.mulVec w₁ = w₂ := by
  classical
  rcases hw₁ with ⟨i₁, hi₁⟩
  rcases hw₂ with ⟨i₂, hi₂⟩
  obtain ⟨A₁, B₁, hAB₁, hBA₁, hA₁⟩ := exists_inv_matrix_mulVec_single w₁ i₁ hi₁
  obtain ⟨A₂, B₂, hAB₂, hBA₂, hA₂⟩ := exists_inv_matrix_mulVec_single w₂ i₂ hi₂
  let σ : Equiv.Perm (Fin M) := Equiv.swap i₁ i₂
  let P : Matrix (Fin M) (Fin M) K := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hPP : P * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ j) (fun k _ hkj ↦ by simp [hkj])
      (fun h ↦ absurd (Finset.mem_univ (σ j)) h)]
    simp [σ, Equiv.swap_apply_self]
  have hP_single : P.mulVec (Pi.single i₁ 1) = Pi.single i₂ 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply]
    rw [Finset.sum_eq_single i₁ (fun j _ hji ↦ by simp [hji])
      (fun h ↦ absurd (Finset.mem_univ i₁) h)]
    simp [σ, Pi.single_apply, eq_comm]
  refine ⟨A₂ * P * B₁, A₁ * P * B₂, ?_, ?_, ?_⟩
  · calc (A₂ * P * B₁) * (A₁ * P * B₂)
        = A₂ * (P * ((B₁ * A₁) * P)) * B₂ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBA₁, Matrix.one_mul, hPP, Matrix.mul_one, hAB₂]
  · calc (A₁ * P * B₂) * (A₂ * P * B₁)
        = A₁ * (P * ((B₂ * A₂) * P)) * B₁ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBA₂, Matrix.one_mul, hPP, Matrix.mul_one, hAB₁]
  · rw [← hA₁, Matrix.mulVec_mulVec, Matrix.mul_assoc (A₂ * P), hBA₁, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hP_single, hA₂]

private noncomputable def injMatrices (d M : ℕ) : Finset (Matrix (Fin M) (Fin d) (ZMod 3)) := by
  classical
  exact Finset.univ.filter fun L ↦ Function.Injective L.mulVec

private lemma injMatrices_card_pos {d M : ℕ} (hdM : d ≤ M) : 0 < (injMatrices d M).card := by
  classical
  refine Finset.card_pos.mpr ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, ?_⟩
  simp only [injMatrices, Finset.mem_filter, Finset.mem_univ, true_and]
  intro u v huv
  ext j
  have h := congrFun huv ⟨j.1, lt_of_lt_of_le j.2 hdM⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h
  have hsum : ∀ w : Fin d → ZMod 3,
      ∑ k : Fin d, (if (j : ℕ) = (k : ℕ) then (1 : ZMod 3) else 0) * w k = w j := fun w ↦ by
    rw [Finset.sum_eq_single j
      (fun k _ hkj ↦ by simp [show (j : ℕ) ≠ (k : ℕ) from fun he ↦ hkj (Fin.ext he.symm)])
      (fun hc ↦ absurd (Finset.mem_univ j) hc)]
    simp
  rwa [hsum u, hsum v] at h

private lemma card_injMatrices_mulVec_eq {d M : ℕ} {u : Fin d → ZMod 3} (hu : u ≠ 0)
    {w : Fin M → ZMod 3} (hw : w ≠ 0) :
    (3 ^ M - 1) * ((injMatrices d M).filter fun L ↦ L.mulVec u = w).card =
      (injMatrices d M).card := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hex_nz : ∀ v : Fin M → ZMod 3, v ≠ 0 → ∃ i, v i ≠ 0 := fun v hv ↦ by
    by_contra hall; push Not at hall; exact hv (funext hall)
  have hconst : ∀ w' : Fin M → ZMod 3, w' ≠ 0 →
      ((injMatrices d M).filter fun L ↦ L.mulVec u = w').card =
      ((injMatrices d M).filter fun L ↦ L.mulVec u = w).card := fun w' hw' ↦ by
    obtain ⟨U, V, hUV, hVU, hUw⟩ :=
      exists_inv_matrix_mulVec_eq (K := ZMod 3) w' w (hex_nz w' hw') (hex_nz w hw)
    have hmul_inj : ∀ (A B : Matrix (Fin M) (Fin M) (ZMod 3))
        (L : Matrix (Fin M) (Fin d) (ZMod 3)),
        B * A = 1 → Function.Injective L.mulVec → Function.Injective (A * L).mulVec :=
      fun A B L hBA hL a b hab ↦ hL <| by
        have h1 := congrArg B.mulVec hab
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBA,
          Matrix.one_mul] at h1
    refine Finset.card_bij (fun L _ ↦ U * L)
      (fun L hL ↦ by
        rcases Finset.mem_filter.mp hL with ⟨hLinj, hLu⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hmul_inj U V L hVU (Finset.mem_filter.mp hLinj).2⟩,
           by rw [← Matrix.mulVec_mulVec, hLu, hUw]⟩)
      (fun L₁ _ L₂ _ hEq ↦ by
        simpa only [← Matrix.mul_assoc, hVU, Matrix.one_mul] using congrArg (V * ·) hEq)
      (fun L hL ↦ by
        rcases Finset.mem_filter.mp hL with ⟨hLinj, hLu⟩
        refine ⟨V * L, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hmul_inj V U L hUV (Finset.mem_filter.mp hLinj).2⟩,
           by rw [← Matrix.mulVec_mulVec, hLu, ← hUw, Matrix.mulVec_mulVec, hVU,
            Matrix.one_mulVec]⟩,
          by rw [← Matrix.mul_assoc, hUV, Matrix.one_mul]⟩)
  let W : Finset (Fin M → ZMod 3) := Finset.univ.erase 0
  have hW_card : W.card = 3 ^ M - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  have hmaps : ∀ L ∈ injMatrices d M, L.mulVec u ∈ W := fun L hL ↦
    Finset.mem_erase.mpr
      ⟨fun h0 ↦ hu ((Finset.mem_filter.mp hL).2 (by rw [h0, Matrix.mulVec_zero])),
       Finset.mem_univ _⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsum : ∑ w' ∈ W, ((injMatrices d M).filter fun L ↦ L.mulVec u = w').card =
      W.card * ((injMatrices d M).filter fun L ↦ L.mulVec u = w).card :=
    calc ∑ w' ∈ W, ((injMatrices d M).filter fun L ↦ L.mulVec u = w').card
        = ∑ _w' ∈ W, ((injMatrices d M).filter fun L ↦ L.mulVec u = w).card :=
          Finset.sum_congr rfl fun w' hw' ↦ hconst w' (Finset.mem_erase.mp hw').1
      _ = W.card * ((injMatrices d M).filter fun L ↦ L.mulVec u = w).card := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [hsum, hW_card]

private lemma card_offDiagZeroSumTriples_univ (d : ℕ) :
    (offDiagZeroSumTriples (Finset.univ : Finset (Fin d → ZMod 3))).card =
      3 ^ d * (3 ^ d - 1) := by
  classical
  let P := (Finset.univ ×ˢ Finset.univ : Finset ((Fin d → ZMod 3) × (Fin d → ZMod 3))).filter
    fun p ↦ p.1 ≠ p.2
  have hP_card : P.card = 3 ^ d * (3 ^ d - 1) := by
    rw [Finset.card_filter, Finset.sum_product]
    have hinner : ∀ u₁ : Fin d → ZMod 3,
        ∑ u₂ : Fin d → ZMod 3, (if u₁ ≠ u₂ then 1 else 0) = 3 ^ d - 1 := fun u₁ ↦ by
      rw [← Finset.card_filter, show (Finset.univ.filter fun u₂ : Fin d → ZMod 3 ↦ u₁ ≠ u₂) =
        Finset.univ.erase u₁ by ext u₂; simp [ne_comm],
        Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, Fintype.card_pi]
      simp [ZMod.card]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
  rw [← hP_card]
  refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1))
    (fun t ht ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
       (mem_offDiagZeroSumTriples.mp ht).2.2.2.2⟩)
    (fun t₁ ht₁ t₂ ht₂ hEq ↦ by
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      have ha := eq_neg_of_add_eq_zero_right (mem_offDiagZeroSumTriples.mp ht₁).2.2.2.1
      have hb := eq_neg_of_add_eq_zero_right (mem_offDiagZeroSumTriples.mp ht₂).2.2.2.1
      exact Prod.ext h1 (Prod.ext h2 (by rw [ha, hb, h1, h2])))
    (fun p hp ↦ ⟨(p.1, p.2, -(p.1 + p.2)),
      mem_offDiagZeroSumTriples.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, add_neg_cancel _,
         (Finset.mem_filter.mp hp).2⟩, rfl⟩)

private lemma sum_card_offDiag_affine {d M : ℕ} (X : Finset (Fin M → ZMod 3)) :
    (3 ^ M - 1) * (∑ L ∈ injMatrices d M, ∑ v : Fin M → ZMod 3,
        (offDiagZeroSumTriples (Finset.univ.filter fun u : Fin d → ZMod 3 ↦
          L.mulVec u + v ∈ X)).card) =
      (offDiagZeroSumTriples X).card * (3 ^ d * (3 ^ d - 1)) * (injMatrices d M).card := by
  classical
  let Uoff := offDiagZeroSumTriples (Finset.univ : Finset (Fin d → ZMod 3))
  let Xoff := offDiagZeroSumTriples X
  have hLv : ∀ L ∈ injMatrices d M, ∀ v : Fin M → ZMod 3,
      (offDiagZeroSumTriples (Finset.univ.filter fun u ↦ L.mulVec u + v ∈ X)).card =
        ∑ t ∈ Uoff, ∑ x ∈ Xoff,
          if (L.mulVec t.1 + v, L.mulVec t.2.1 + v, L.mulVec t.2.2 + v) = x then 1 else 0 := by
    intro L hL v
    have hLinj : Function.Injective L.mulVec := (Finset.mem_filter.mp hL).2
    have hfilt : offDiagZeroSumTriples (Finset.univ.filter fun u ↦ L.mulVec u + v ∈ X) =
        Uoff.filter fun t ↦
          (L.mulVec t.1 + v, L.mulVec t.2.1 + v, L.mulVec t.2.2 + v) ∈ Xoff := by
      ext t
      simp only [Uoff, Xoff, mem_offDiagZeroSumTriples, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h3, hs, h12⟩
        refine ⟨⟨hs, h12⟩, h1, h2, h3, ?_, fun heq ↦ h12 (hLinj (add_right_cancel heq))⟩
        have hsumL : (L.mulVec t.1 + v) + (L.mulVec t.2.1 + v) + (L.mulVec t.2.2 + v) =
            L.mulVec (t.1 + t.2.1 + t.2.2) + (v + v + v) := by
          simp only [Matrix.mulVec_add]; abel
        rw [hsumL, hs, Matrix.mulVec_zero, Finset.add_self_add_self_zmod3, add_zero]
      · rintro ⟨⟨hs, h12⟩, h1, h2, h3, _, _⟩
        exact ⟨h1, h2, h3, hs, h12⟩
    rw [hfilt, Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [Finset.sum_ite_eq]
  have hrewrite :
      ∑ L ∈ injMatrices d M, ∑ v : Fin M → ZMod 3,
        (offDiagZeroSumTriples (Finset.univ.filter fun u ↦ L.mulVec u + v ∈ X)).card =
      ∑ t ∈ Uoff, ∑ x ∈ Xoff,
        ((injMatrices d M).filter fun L ↦ L.mulVec (t.2.1 - t.1) = x.2.1 - x.1).card := by
    calc _ = ∑ L ∈ injMatrices d M, ∑ v : Fin M → ZMod 3, ∑ t ∈ Uoff, ∑ x ∈ Xoff,
            if (L.mulVec t.1 + v, L.mulVec t.2.1 + v, L.mulVec t.2.2 + v) = x then 1 else 0 :=
          Finset.sum_congr rfl fun L hL ↦ Finset.sum_congr rfl fun v _ ↦ hLv L hL v
      _ = ∑ t ∈ Uoff, ∑ x ∈ Xoff, ∑ L ∈ injMatrices d M, ∑ v : Fin M → ZMod 3,
            if (L.mulVec t.1 + v, L.mulVec t.2.1 + v, L.mulVec t.2.2 + v) = x then 1 else 0 := by
          simp_rw [Finset.sum_comm (s := injMatrices d M),
            Finset.sum_comm (s := (Finset.univ : Finset (Fin M → ZMod 3)))]
      _ = _ := by
          refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun L _ ↦ ?_
          have hts := (mem_offDiagZeroSumTriples.mp ht).2.2.2.1
          have hxs := (mem_offDiagZeroSumTriples.mp hx).2.2.2.1
          have hcond : ∀ v : Fin M → ZMod 3,
              ((L.mulVec t.1 + v, L.mulVec t.2.1 + v, L.mulVec t.2.2 + v) = x) ↔
                (v = x.1 - L.mulVec t.1 ∧ L.mulVec (t.2.1 - t.1) = x.2.1 - x.1) := fun v ↦ by
            constructor
            · intro heq
              have h1 : L.mulVec t.1 + v = x.1 := congrArg Prod.fst heq
              have h2 : L.mulVec t.2.1 + v = x.2.1 := congrArg (fun p ↦ p.2.1) heq
              refine ⟨eq_sub_of_add_eq' h1, ?_⟩
              rw [Matrix.mulVec_sub]
              simpa only [add_sub_add_right_eq_sub] using
                show (L.mulVec t.2.1 + v) - (L.mulVec t.1 + v) = x.2.1 - x.1 by rw [h1, h2]
            · rintro ⟨hv, hdiff⟩
              have h1 : L.mulVec t.1 + v = x.1 := by rw [hv, add_sub_cancel]
              have h2 : L.mulVec t.2.1 + v = x.2.1 := by
                rw [hv, Matrix.mulVec_sub] at *
                have : L.mulVec t.2.1 + (x.1 - L.mulVec t.1) =
                    (L.mulVec t.2.1 - L.mulVec t.1) + x.1 := by abel
                rw [this, hdiff, sub_add_cancel]
              have h3 : L.mulVec t.2.2 + v = x.2.2 := by
                have hsumL : (L.mulVec t.1 + v) + (L.mulVec t.2.1 + v) + (L.mulVec t.2.2 + v) =
                    L.mulVec (t.1 + t.2.1 + t.2.2) + (v + v + v) := by
                  simp only [Matrix.mulVec_add]; abel
                rw [hts, Matrix.mulVec_zero, Finset.add_self_add_self_zmod3, add_zero,
                  h1, h2] at hsumL
                exact add_left_cancel (hsumL.trans hxs.symm)
              exact Prod.ext h1 (Prod.ext h2 h3)
          simp_rw [hcond]
          by_cases hL : L.mulVec (t.2.1 - t.1) = x.2.1 - x.1 <;> simp [hL]
  rw [hrewrite, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  calc ∑ t ∈ Uoff, ∑ x ∈ Xoff, (3 ^ M - 1) *
          ((injMatrices d M).filter fun L ↦ L.mulVec (t.2.1 - t.1) = x.2.1 - x.1).card
      = ∑ _t ∈ Uoff, ∑ _x ∈ Xoff, (injMatrices d M).card :=
        Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun x hx ↦
          card_injMatrices_mulVec_eq
            (sub_ne_zero.mpr (Ne.symm (mem_offDiagZeroSumTriples.mp ht).2.2.2.2))
            (sub_ne_zero.mpr (Ne.symm (mem_offDiagZeroSumTriples.mp hx).2.2.2.2))
    _ = Uoff.card * (Xoff.card * (injMatrices d M).card) := by simp [Finset.sum_const]
    _ = Xoff.card * (3 ^ d * (3 ^ d - 1)) * (injMatrices d M).card := by
        rw [card_offDiagZeroSumTriples_univ d]; ring

private lemma affine_averaging_offDiag {d M : ℕ} (hdM : d ≤ M)
    (X : Finset (Fin M → ZMod 3)) :
    (3 ^ M - 1) * (3 ^ d * X.card) ≤
      (3 ^ M - 1) * (3 ^ M * (3 * capSetMonomialCount d)) +
        (offDiagZeroSumTriples X).card * (3 ^ d * (3 ^ d - 1)) := by
  classical
  let S : Matrix (Fin M) (Fin d) (ZMod 3) → (Fin M → ZMod 3) → Finset (Fin d → ZMod 3) :=
    fun L v ↦ Finset.univ.filter fun u ↦ L.mulVec u + v ∈ X
  have hsum1 : ∑ L ∈ injMatrices d M, ∑ v : Fin M → ZMod 3, (S L v).card =
      (injMatrices d M).card * (3 ^ d * X.card) := by
    have hL : ∀ L : Matrix (Fin M) (Fin d) (ZMod 3),
        ∑ v : Fin M → ZMod 3, (S L v).card = 3 ^ d * X.card := fun L ↦ by
      simp_rw [S, Finset.card_filter]; rw [Finset.sum_comm]
      have hu : ∀ u : Fin d → ZMod 3,
          ∑ v : Fin M → ZMod 3, (if L.mulVec u + v ∈ X then 1 else 0) = X.card := fun u ↦ by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun v _ ↦ L.mulVec u + v) (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
          (fun _ _ _ _ h ↦ add_left_cancel h)
          (fun x hx ↦ ⟨x - L.mulVec u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
            by simp⟩)
      simp_rw [hu, Finset.sum_const, Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
    simp_rw [hL, Finset.sum_const, smul_eq_mul]
  have hgreedy : ∑ L ∈ injMatrices d M, ∑ v : Fin M → ZMod 3, (S L v).card ≤
      ∑ L ∈ injMatrices d M, ∑ v : Fin M → ZMod 3,
        (3 * capSetMonomialCount d + (offDiagZeroSumTriples (S L v)).card) :=
    Finset.sum_le_sum fun L _ ↦ Finset.sum_le_sum fun v _ ↦
      card_le_three_mul_capSetMonomialCount_add_offDiag (S L v).card (S L v) rfl
  simp_rw [Finset.sum_add_distrib] at hgreedy
  have hconst_sum : ∑ L ∈ injMatrices d M, ∑ _v : Fin M → ZMod 3, (3 * capSetMonomialCount d) =
      (injMatrices d M).card * (3 ^ M * (3 * capSetMonomialCount d)) := by
    simp [Finset.sum_const, Fintype.card_pi, ZMod.card]
  rw [hsum1, hconst_sum] at hgreedy
  have hmul := Nat.mul_le_mul_left (3 ^ M - 1) hgreedy
  rw [Nat.mul_add, sum_card_offDiag_affine X] at hmul
  have hrew : (3 ^ M - 1) * ((injMatrices d M).card * (3 ^ d * X.card)) =
      (injMatrices d M).card * ((3 ^ M - 1) * (3 ^ d * X.card)) := by ring
  have hrew2 : (3 ^ M - 1) * ((injMatrices d M).card * (3 ^ M * (3 * capSetMonomialCount d))) +
      (offDiagZeroSumTriples X).card * (3 ^ d * (3 ^ d - 1)) * (injMatrices d M).card =
      (injMatrices d M).card * ((3 ^ M - 1) * (3 ^ M * (3 * capSetMonomialCount d)) +
        (offDiagZeroSumTriples X).card * (3 ^ d * (3 ^ d - 1))) := by ring
  rw [hrew, hrew2] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (injMatrices_card_pos hdM)

private lemma real_offDiag_ge_of_nat_avg {d M nx noff m : ℕ} (hd_pos : 1 ≤ d) (hd_le_M : d ≤ M)
    (havg_nat : (3 ^ M - 1) * (3 ^ d * nx) ≤
      (3 ^ M - 1) * (3 ^ M * (3 * m)) + noff * (3 ^ d * (3 ^ d - 1)))
    {ε : ℝ} (hX_eq : (nx : ℝ) = ε * (3 : ℝ) ^ M)
    (hd_spec : 6 * (m : ℝ) ≤ ε * (3 : ℝ) ^ d) :
    (ε / 2) * (3 : ℝ) ^ (2 * M) / (3 : ℝ) ^ d ≤ (noff : ℝ) := by
  have h1M : 1 ≤ 3 ^ M := Nat.one_le_pow M 3 (by decide)
  have h1d : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  have havg : ((3 : ℝ) ^ M - 1) * ((3 : ℝ) ^ d * (nx : ℝ)) ≤
      ((3 : ℝ) ^ M - 1) * ((3 : ℝ) ^ M * (3 * (m : ℝ))) +
        (noff : ℝ) * ((3 : ℝ) ^ d * ((3 : ℝ) ^ d - 1)) := by
    have hcast : (((3 ^ M - 1) * (3 ^ d * nx) : ℕ) : ℝ) ≤
        (((3 ^ M - 1) * (3 ^ M * (3 * m)) + noff * (3 ^ d * (3 ^ d - 1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr havg_nat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1M, Nat.cast_sub h1d,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact hcast
  have h3M_pos : (0 : ℝ) < (3 : ℝ) ^ M := by positivity
  have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
  have h3M_sub_pos : (0 : ℝ) < (3 : ℝ) ^ M - 1 := by
    have h1 : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ M :=
      pow_le_pow_right₀ (by norm_num) (le_trans hd_pos hd_le_M)
    norm_num at h1; linarith
  have hratio : (3 : ℝ) ^ M * ((3 : ℝ) ^ d - 1) ≤ (3 : ℝ) ^ d * ((3 : ℝ) ^ M - 1) := by
    have : (3 : ℝ) ^ d ≤ (3 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hd_le_M
    nlinarith
  have hmulM := mul_le_mul_of_nonneg_left havg h3M_pos.le
  have hbound : (noff : ℝ) * ((3 : ℝ) ^ d * ((3 : ℝ) ^ M * ((3 : ℝ) ^ d - 1))) ≤
      (noff : ℝ) * ((3 : ℝ) ^ d * ((3 : ℝ) ^ d * ((3 : ℝ) ^ M - 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio h3d_pos.le) (Nat.cast_nonneg noff)
  have hstep1 : ((3 : ℝ) ^ M - 1) * ((3 : ℝ) ^ M * ((3 : ℝ) ^ d * (nx : ℝ)) -
      (3 : ℝ) ^ M * ((3 : ℝ) ^ M * (3 * (m : ℝ)))) ≤
      ((3 : ℝ) ^ M - 1) * ((noff : ℝ) * ((3 : ℝ) ^ d * (3 : ℝ) ^ d)) := by linarith
  have hstep2 := le_of_mul_le_mul_left hstep1 h3M_sub_pos
  have h2M : (3 : ℝ) ^ (2 * M) = (3 : ℝ) ^ M * (3 : ℝ) ^ M := by rw [← pow_add, two_mul]
  rw [div_le_iff₀ h3d_pos]
  have hlhs : (ε / 2) * (3 : ℝ) ^ (2 * M) * (3 : ℝ) ^ d ≤
      (3 : ℝ) ^ M * ((3 : ℝ) ^ d * (nx : ℝ)) -
        (3 : ℝ) ^ M * ((3 : ℝ) ^ M * (3 * (m : ℝ))) := by
    rw [hX_eq, h2M]
    have : (0 : ℝ) ≤ (3 : ℝ) ^ M * (3 : ℝ) ^ M := mul_nonneg h3M_pos.le h3M_pos.le
    nlinarith
  nlinarith [hlhs.trans hstep2]

private lemma card_zeroSumTriples_ge_weak {M : ℕ} (X : Finset (Fin M → ZMod 3)) :
    (X.card : ℝ) ^ 14 / ((6 : ℝ) ^ 14 * (3 : ℝ) ^ (12 * M)) ≤
      ((Finset.zeroSumTriples X).card : ℝ) := by
  by_cases hX0 : X.card = 0
  · simp [hX0]
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
  have h3M_pos : (0 : ℝ) < (3 : ℝ) ^ M := by positivity
  set ε : ℝ := (X.card : ℝ) / (3 : ℝ) ^ M
  have hε_pos : 0 < ε := div_pos hXpos h3M_pos
  have hε_le_one : ε ≤ 1 := by
    rw [div_le_one h3M_pos]
    have hle : X.card ≤ 3 ^ M :=
      (Finset.card_le_univ X).trans_eq (by simp [Fintype.card_pi, ZMod.card])
    exact_mod_cast hle
  have hε6_nonneg : 0 ≤ ε / 6 := div_nonneg hε_pos.le (by norm_num)
  have hX_eq : (X.card : ℝ) = ε * (3 : ℝ) ^ M := (div_mul_cancel₀ _ h3M_pos.ne').symm
  have hLHS : (X.card : ℝ) ^ 14 / ((6 : ℝ) ^ 14 * (3 : ℝ) ^ (12 * M)) =
      (ε / 6) * (ε / 6) ^ 13 * (3 : ℝ) ^ (2 * M) := by
    rw [hX_eq]
    have h3 : (3 : ℝ) ^ (12 * M) * (3 : ℝ) ^ (2 * M) = ((3 : ℝ) ^ M) ^ 14 := by
      rw [← pow_add, ← pow_mul]; congr 1; ring
    field_simp
    linarith [h3]
  by_cases hcase : ε * (3 : ℝ) ^ M < 6 * (capSetMonomialCount M : ℝ)
  · have hdiag_le : (X.card : ℝ) ≤ ((Finset.zeroSumTriples X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun x ↦ (x, x, x))
        (fun x hx ↦ Finset.mem_zeroSumTriples.mpr ⟨hx, hx, hx, Finset.add_self_add_self_zmod3 x⟩)
        (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    have hε6 : ε / 6 ≤ (capSetMonomialCount M : ℝ) / (3 : ℝ) ^ M := by
      rw [div_le_div_iff₀ (by norm_num) h3M_pos]; linarith
    have hpow13 : (ε / 6) ^ 13 ≤ 1 / (3 : ℝ) ^ M :=
      (pow_le_pow_left₀ hε6_nonneg hε6 13).trans (capSetMonomialCount_div_pow_thirteen_le M)
    rw [hLHS]
    calc (ε / 6) * (ε / 6) ^ 13 * (3 : ℝ) ^ (2 * M)
        ≤ ε * (1 / (3 : ℝ) ^ M) * (3 : ℝ) ^ (2 * M) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hpow13 (pow_nonneg hε6_nonneg 13) hε_pos.le) (by positivity)
      _ = ε * (3 : ℝ) ^ M := by
          rw [show (3 : ℝ) ^ (2 * M) = (3 : ℝ) ^ M * (3 : ℝ) ^ M by rw [← pow_add, two_mul]]
          field_simp
      _ = (X.card : ℝ) := hX_eq.symm
      _ ≤ ((Finset.zeroSumTriples X).card : ℝ) := hdiag_le
  · push Not at hcase
    classical
    have hex : ∃ d : ℕ, 6 * (capSetMonomialCount d : ℝ) ≤ ε * (3 : ℝ) ^ d := ⟨M, hcase⟩
    let d := Nat.find hex
    have hd_spec : 6 * (capSetMonomialCount d : ℝ) ≤ ε * (3 : ℝ) ^ d := Nat.find_spec hex
    have hd_le_M : d ≤ M := Nat.find_min' hex hcase
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, capSetMonomialCount_zero] at hd_spec; norm_num at hd_spec; linarith
    have hd_prev : ε * (3 : ℝ) ^ (d - 1) < 6 * (capSetMonomialCount (d - 1) : ℝ) := by
      have hnot := Nat.find_min hex (show d - 1 < d by omega); push Not at hnot; exact hnot
    have hε6_pow : (ε / 6) ^ 13 ≤ 3 / (3 : ℝ) ^ d := by
      have hε6 : ε / 6 ≤ (capSetMonomialCount (d - 1) : ℝ) / (3 : ℝ) ^ (d - 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h13 := (pow_le_pow_left₀ hε6_nonneg hε6 13).trans
        (capSetMonomialCount_div_pow_thirteen_le (d - 1))
      have h3d : (3 : ℝ) ^ d = 3 * (3 : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      rw [h3d]
      exact h13.trans_eq (by field_simp)
    have hoff_ge : (ε / 2) * (3 : ℝ) ^ (2 * M) / (3 : ℝ) ^ d ≤
        ((offDiagZeroSumTriples X).card : ℝ) :=
      real_offDiag_ge_of_nat_avg hd_pos hd_le_M (affine_averaging_offDiag hd_le_M X) hX_eq hd_spec
    have hoff_le_all : ((offDiagZeroSumTriples X).card : ℝ) ≤
        ((Finset.zeroSumTriples X).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    rw [hLHS]
    calc (ε / 6) * (ε / 6) ^ 13 * (3 : ℝ) ^ (2 * M)
        ≤ (ε / 6) * (3 / (3 : ℝ) ^ d) * (3 : ℝ) ^ (2 * M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε6_pow hε6_nonneg) (by positivity)
      _ = (ε / 2) * (3 : ℝ) ^ (2 * M) / (3 : ℝ) ^ d := by ring
      _ ≤ ((offDiagZeroSumTriples X).card : ℝ) := hoff_ge
      _ ≤ ((Finset.zeroSumTriples X).card : ℝ) := hoff_le_all

private def tensorCurryEquiv (k M : ℕ) :
    (Fin k → (Fin M → ZMod 3)) ≃+ (Fin (k * M) → ZMod 3) where
  toFun f p := f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  invFun g i j := g (finProdFinEquiv (i, j))
  left_inv f := by ext i j; simp
  right_inv g := by
    ext p
    exact congrArg g (finProdFinEquiv.apply_symm_apply p)
  map_add' _ _ := rfl

private def tensorPow {M : ℕ} (k : ℕ) (X : Finset (Fin M → ZMod 3)) :
    Finset (Fin (k * M) → ZMod 3) :=
  (Fintype.piFinset fun _ : Fin k ↦ X).map (tensorCurryEquiv k M).toEquiv.toEmbedding

private lemma card_tensorPow {M : ℕ} (k : ℕ) (X : Finset (Fin M → ZMod 3)) :
    (tensorPow k X).card = X.card ^ k := by
  simp [tensorPow]

private lemma card_zeroSumTriples_tensorPow {M : ℕ} (k : ℕ) (X : Finset (Fin M → ZMod 3)) :
    (Finset.zeroSumTriples (tensorPow k X)).card = (Finset.zeroSumTriples X).card ^ k := by
  have hmem : ∀ v : Fin (k * M) → ZMod 3,
      v ∈ tensorPow k X ↔ ∀ i : Fin k, (tensorCurryEquiv k M).symm v i ∈ X := fun v ↦ by
    simp only [tensorPow, Finset.mem_map, Fintype.mem_piFinset, Equiv.toEmbedding_apply]
    exact ⟨by rintro ⟨f, hf, rfl⟩ i; simpa using hf i,
      fun hv ↦ ⟨(tensorCurryEquiv k M).symm v, hv, (tensorCurryEquiv k M).apply_symm_apply v⟩⟩
  let e : {t // t ∈ Finset.zeroSumTriples (tensorPow k X)} ≃
      (Fin k → {t // t ∈ Finset.zeroSumTriples X}) :=
    { toFun := fun t i ↦
        ⟨((tensorCurryEquiv k M).symm t.1.1 i,
          (tensorCurryEquiv k M).symm t.1.2.1 i,
          (tensorCurryEquiv k M).symm t.1.2.2 i), by
          rcases Finset.mem_zeroSumTriples.mp t.2 with ⟨h1, h2, h3, hsum⟩
          refine Finset.mem_zeroSumTriples.mpr
            ⟨(hmem _).mp h1 i, (hmem _).mp h2 i, (hmem _).mp h3 i, ?_⟩
          have hmap := congrArg (tensorCurryEquiv k M).symm hsum
          simp only [map_add, map_zero] at hmap
          exact congrFun hmap i⟩
      invFun := fun f ↦
        ⟨(tensorCurryEquiv k M (fun i ↦ (f i).1.1),
          tensorCurryEquiv k M (fun i ↦ (f i).1.2.1),
          tensorCurryEquiv k M (fun i ↦ (f i).1.2.2)), by
          refine Finset.mem_zeroSumTriples.mpr
            ⟨(hmem _).mpr fun i ↦ by simpa using (Finset.mem_zeroSumTriples.mp (f i).2).1,
             (hmem _).mpr fun i ↦ by simpa using (Finset.mem_zeroSumTriples.mp (f i).2).2.1,
             (hmem _).mpr fun i ↦ by simpa using (Finset.mem_zeroSumTriples.mp (f i).2).2.2.1, ?_⟩
          rw [← map_add, ← map_add]
          have h0 : (fun i : Fin k ↦ (f i).1.1) + (fun i : Fin k ↦ (f i).1.2.1) +
              (fun i : Fin k ↦ (f i).1.2.2) = 0 := by
            ext i j; exact congrFun (Finset.mem_zeroSumTriples.mp (f i).2).2.2.2 j
          rw [h0, map_zero]⟩
      left_inv := fun t ↦ Subtype.ext <| Prod.ext ((tensorCurryEquiv k M).apply_symm_apply _)
        (Prod.ext ((tensorCurryEquiv k M).apply_symm_apply _)
          ((tensorCurryEquiv k M).apply_symm_apply _))
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext <| Prod.ext
        (congrFun ((tensorCurryEquiv k M).symm_apply_apply (fun i ↦ (f i).1.1)) i)
        (Prod.ext (congrFun ((tensorCurryEquiv k M).symm_apply_apply (fun i ↦ (f i).1.2.1)) i)
          (congrFun ((tensorCurryEquiv k M).symm_apply_apply (fun i ↦ (f i).1.2.2)) i)) }
  simpa only [Fintype.card_coe, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using Fintype.card_congr e

/-- **Quantitative Zero-Sum Triple Lower Bound in `Fin M → ZMod 3`**: every finite subset
`X ⊆ Fin M → ZMod 3` contains at least `(#X : ℝ) ^ 14 / (3 : ℝ) ^ (12 * M)` ordered zero-sum
triples `(x, y, z) ∈ X × X × X` with `x + y + z = 0`. -/
theorem Finset.card_zeroSumTriples_ge_div_pow {M : ℕ} (X : Finset (Fin M → ZMod 3)) :
    (X.card : ℝ) ^ 14 / (3 : ℝ) ^ (12 * M) ≤ ((Finset.zeroSumTriples X).card : ℝ) := by
  let A : ℝ := (X.card : ℝ) ^ 14 / (3 : ℝ) ^ (12 * M)
  let B : ℝ := ((Finset.zeroSumTriples X).card : ℝ)
  change A ≤ B
  by_contra hlt
  push Not at hlt
  have hB_nonneg : 0 ≤ B := Nat.cast_nonneg _
  have hA_pos : 0 < A := lt_of_le_of_lt hB_nonneg hlt
  have hratio_nonneg : 0 ≤ B / A := div_nonneg hB_nonneg hA_pos.le
  have hratio_lt_one : B / A < 1 := (div_lt_one hA_pos).mpr hlt
  have hbound : ∀ k : ℕ, 1 / (6 : ℝ) ^ 14 ≤ (B / A) ^ k := fun k ↦ by
    have hw := card_zeroSumTriples_ge_weak (tensorPow k X)
    rw [card_tensorPow, card_zeroSumTriples_tensorPow] at hw
    push_cast at hw
    have hrew : ((X.card : ℝ) ^ k) ^ 14 / ((6 : ℝ) ^ 14 * (3 : ℝ) ^ (12 * (k * M))) =
        A ^ k / (6 : ℝ) ^ 14 := by
      simp only [A, div_pow, ← pow_mul]
      rw [mul_comm k 14, show 12 * (k * M) = 12 * M * k by ring, div_div,
        mul_comm ((3 : ℝ) ^ (12 * M * k)) ((6 : ℝ) ^ 14)]
    rw [hrew] at hw
    rw [div_pow, le_div_iff₀ (pow_pos hA_pos k)]
    linarith [hw]
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt_one
  have hev := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < 1 / (6 : ℝ) ^ 14)))
  rcases hev with ⟨N, hN⟩
  linarith [hbound N, hN N le_rfl]

end ZeroSumTripleCounting

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `HasSliceRankLe`: the diagonal tensor on `Fin 2` over
`ZMod 3` has slice rank at most `2`. -/
theorem hasSliceRankLe_diag_finTwo :
    HasSliceRankLe (fun x y z : Fin 2 ↦ if x = y ∧ y = z then (1 : ZMod 3) else 0) 2 := by
  refine ⟨2, 0, 0, by decide,
    (fun a x ↦ if a = x then 1 else 0),
    (fun a y z ↦ if a = y ∧ y = z then 1 else 0),
    Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Negative non-vacuity witness for `HasSliceRankLe`: the diagonal tensor on `Fin 2` over
`ZMod 3` does not have slice rank at most `1`. -/
theorem not_hasSliceRankLe_diag_finTwo_one :
    ¬ HasSliceRankLe (fun x y z : Fin 2 ↦ if x = y ∧ y = z then (1 : ZMod 3) else 0) 1 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle : Fintype.card (Fin 2) ≤ 1 := HasSliceRankLe.diag_card_le
    (fun x ↦ by simp)
    (fun x y z hne ↦ by by_contra hnot; simp [hnot] at hne) h
  rw [Fintype.card_fin] at hle
  omega

/-- Positive non-vacuity witness for `Finset.IsCapSet`: the four-point unit square
`{(0, 0), (0, 1), (1, 0), (1, 1)} ⊆ Fin 2 → ZMod 3` is a cap set of cardinality `4`. -/
theorem Finset.isCapSet_finTwo_unitSquare :
    ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)).IsCapSet ∧
      ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)).card = 4 := by
  have hmem : ∀ v : Fin 2 → ZMod 3,
      v ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) →
        (v 0 = 0 ∨ v 0 = 1) ∧ (v 1 = 0 ∨ v 1 = 1) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hcoord : ∀ a b c : ZMod 3,
      (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
        a + b + c = 0 → a = b ∧ b = c := by
    decide
  refine ⟨?_, ?_⟩
  · intro x hx y hy z hz hxyz
    have hx' := hmem x hx
    have hy' := hmem y hy
    have hz' := hmem z hz
    have h0 := hcoord (x 0) (y 0) (z 0) hx'.1 hy'.1 hz'.1 (congrFun hxyz 0)
    have h1 := hcoord (x 1) (y 1) (z 1) hx'.2 hy'.2 hz'.2 (congrFun hxyz 1)
    exact ⟨funext fun i ↦ by fin_cases i; exacts [h0.1, h1.1],
      funext fun i ↦ by fin_cases i; exacts [h0.2, h1.2]⟩
  · have hne01 : (![0, 0] : Fin 2 → ZMod 3) ≠ ![0, 1] := fun h ↦
      absurd (congrFun h 1) (by decide)
    have hne02 : (![0, 0] : Fin 2 → ZMod 3) ≠ ![1, 0] := fun h ↦
      absurd (congrFun h 0) (by decide)
    have hne03 : (![0, 0] : Fin 2 → ZMod 3) ≠ ![1, 1] := fun h ↦
      absurd (congrFun h 0) (by decide)
    have hne12 : (![0, 1] : Fin 2 → ZMod 3) ≠ ![1, 0] := fun h ↦
      absurd (congrFun h 0) (by decide)
    have hne13 : (![0, 1] : Fin 2 → ZMod 3) ≠ ![1, 1] := fun h ↦
      absurd (congrFun h 0) (by decide)
    have hne23 : (![1, 0] : Fin 2 → ZMod 3) ≠ ![1, 1] := fun h ↦
      absurd (congrFun h 1) (by decide)
    simp [hne01, hne02, hne03, hne12, hne13, hne23]

/-- Negative non-vacuity witness for `Finset.IsCapSet`: the affine line
`{(0, 0), (0, 1), (0, 2)} ⊆ Fin 2 → ZMod 3` is not a cap set. -/
theorem Finset.not_isCapSet_finTwo_line :
    ¬ ({![0, 0], ![0, 1], ![0, 2]} : Finset (Fin 2 → ZMod 3)).IsCapSet := by
  intro h
  have hsum : (![0, 0] : Fin 2 → ZMod 3) + ![0, 1] + ![0, 2] = 0 := by
    ext i; fin_cases i <;> decide
  have h01 : (![0, 0] : Fin 2 → ZMod 3) = ![0, 1] :=
    (h ![0, 0] (by simp) ![0, 1] (by simp) ![0, 2] (by simp) hsum).1
  exact absurd (congrFun h01 1) (by decide)

/-- Sharp equality witness for `Finset.card_zeroSumTriples_ge_div_pow` at `M = 1` and
`X = Finset.univ`: both the zero-sum triple count and the lower bound equal `9`. -/
theorem Finset.card_zeroSumTriples_univ_finOne :
    (Finset.zeroSumTriples (Finset.univ : Finset (Fin 1 → ZMod 3))).card = 9 ∧
      (((Finset.univ : Finset (Fin 1 → ZMod 3)).card : ℝ) ^ 14 / (3 : ℝ) ^ (12 * 1) = 9) := by
  have hc : (Finset.univ : Finset (Fin 1 → ZMod 3)).card = 3 := by
    simp [Fintype.card_pi, ZMod.card]
  refine ⟨?_, by rw [hc]; norm_num⟩
  have heq : (Finset.zeroSumTriples (Finset.univ : Finset (Fin 1 → ZMod 3))).card =
      ((Finset.univ ×ˢ Finset.univ) : Finset ((Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))).card := by
    refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1))
      (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun t₁ ht₁ t₂ ht₂ h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        have ha := eq_neg_of_add_eq_zero_right (Finset.mem_zeroSumTriples.mp ht₁).2.2.2
        have hb := eq_neg_of_add_eq_zero_right (Finset.mem_zeroSumTriples.mp ht₂).2.2.2
        exact Prod.ext h1 (Prod.ext h2 (by rw [ha, hb, h1, h2])))
      (fun p _ ↦ ⟨(p.1, p.2, -(p.1 + p.2)),
        Finset.mem_zeroSumTriples.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, add_neg_cancel _⟩, rfl⟩)
  rw [heq, Finset.card_product, hc]

end Witnesses
