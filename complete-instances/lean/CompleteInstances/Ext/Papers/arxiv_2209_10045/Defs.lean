-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/Defs.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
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
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Meta-Extended Product Framework for `arXiv:2209.10045`

This module formalizes the foundational definitions and structural results from Sections 1–3 of
Fred Tyrrell, *New Lower Bounds for Cap Sets* (`arXiv:2209.10045`), stated on the canonical
shared carriers `Finset.IsCapSet`, `Finset.IsExtendableCapTriple`, `Finset.IsAdmissibleTernary`,
`Finset.IsRecursivelyAdmissible`, and `Finset.extendedCapProduct`:

1. **Cap Sets and Distinct-Element 3AP-Freeness (`def:cap`)**: Equivalence between
   `Finset.IsCapSet` and having no three pairwise distinct elements in arithmetic progression,
   together with the `{0, 1}ⁿ` cap-set baseline (`binaryCubeCap`).
2. **Product Construction and Asymptotic Extraction (`def:ProdCap`,
   `prop:lower bound asymptotic`, Remark L115)**: Direct products of cap sets, the asymptotic power
   and root lower bounds from a fixed-dimension cap set, and why direct products cannot improve
   `(|A|^(1/n))`.
3. **Admissible Direct Products and Meta-Extendability (`prop: ad prod`, `def:meta ad`,
   `def:meta ext`, `def:meta con`, Lemma L331)**: Direct products of admissible sets
   (`admissibleProd`), meta-extendable triples (`IsMetaExtendable`), the meta-extended product
   (`metaCapProduct`), its admissibility theorem, and its constant-weight cardinality and weight
   formulas.

## Main declarations

* `Papers.arxiv_2209_10045.isCapSet_iff_no_distinct_zeroSum`,
  `Papers.arxiv_2209_10045.isCapSet_iff_no_distinct_threeAP`: distinct-element cap-set and
  3AP-free equivalences (`def:cap`).
* `Papers.arxiv_2209_10045.binaryCubeCap`,
  `Papers.arxiv_2209_10045.isCapSet_binaryCubeCap`,
  `Papers.arxiv_2209_10045.card_binaryCubeCap`: `{0, 1}ⁿ ⊆ 𝔽₃ⁿ` baseline cap set.
* `Papers.arxiv_2209_10045.exists_capSet_asymptotic_lower_bound`,
  `Papers.arxiv_2209_10045.exists_capSet_root_lower_bound`,
  `Papers.arxiv_2209_10045.directProduct_root_le_max`: asymptotic lower-bound extraction and
  direct-product limitation (`prop:lower bound asymptotic`, Remark L115).
* `Papers.arxiv_2209_10045.admissibleProd`,
  `Papers.arxiv_2209_10045.isAdmissibleTernary_admissibleProd`: direct product of admissible sets
  (`prop: ad prod`).
* `Papers.arxiv_2209_10045.IsMetaExtendable`,
  `Papers.arxiv_2209_10045.metaCapBlock`, `Papers.arxiv_2209_10045.metaCapProduct`,
  `Papers.arxiv_2209_10045.isAdmissibleTernary_metaCapProduct`,
  `Papers.arxiv_2209_10045.card_metaCapProduct_of_constWeight`,
  `Papers.arxiv_2209_10045.ternaryWeight_mem_metaCapProduct`: meta-extendability, meta-extended
  product theorem, cardinality formula, and constant-weight tracking (`def:meta ext`,
  `def:meta con`, Lemma L331).

## Source correspondence

Corresponds to `main.tex` Sections 1–3 (`def:cap`, `def:ProdCap`,
`prop:lower bound asymptotic`, `def:extendable`–`lemma:m-1`, `prop: ad prod`–Lemma L331).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_10045

section CapSetEquiv

private lemma add_self_add_self_zmod3 {d : ℕ} (x : Fin d → ZMod 3) : x + x + x = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  have h3 : (3 : ZMod 3) = 0 := rfl
  calc x i + x i + x i = (3 : ZMod 3) * x i := by ring
    _ = 0 := by rw [h3, zero_mul]

private lemma eq_of_add_add_eq_zero_of_eq₁₂ {d : ℕ} {x y : Fin d → ZMod 3}
    (h : x + x + y = 0) : y = x := by
  have h3 := add_self_add_self_zmod3 x
  have hd : y - x = 0 := by
    calc y - x = (x + x + y) - (x + x + x) := by abel
      _ = 0 - 0 := by rw [h, h3]
      _ = 0 := sub_zero 0
  exact sub_eq_zero.mp hd

/-- Distinct-element characterization of a cap set (`def:cap`): `A ⊆ Fin d → ZMod 3` is a cap set
iff no three pairwise distinct elements satisfy `x + y + z = 0`. -/
theorem isCapSet_iff_no_distinct_zeroSum {d : ℕ} (A : Finset (Fin d → ZMod 3)) :
    A.IsCapSet ↔
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0 := by
  constructor
  · intro hA x hx y hy z hz hxy _ _ hxyz
    exact hxy (hA x hx y hy z hz hxyz).1
  · intro h x hx y hy z hz hxyz
    by_cases hxy : x = y
    · subst hxy
      exact ⟨rfl, (eq_of_add_add_eq_zero_of_eq₁₂ hxyz).symm⟩
    · by_cases hyz : y = z
      · subst hyz
        have hxyz' : y + y + x = 0 := by
          calc y + y + x = x + y + y := by abel
            _ = 0 := hxyz
        exact ⟨eq_of_add_add_eq_zero_of_eq₁₂ hxyz', rfl⟩
      · by_cases hxz : x = z
        · subst hxz
          have hxyz' : x + x + y = 0 := by
            calc x + x + y = x + y + x := by abel
              _ = 0 := hxyz
          have hyx := eq_of_add_add_eq_zero_of_eq₁₂ hxyz'
          exact ⟨hyx.symm, hyx⟩
        · exact absurd hxyz (h x hx y hy z hz hxy hyz hxz)

/-- Distinct-element 3AP-free characterization of a cap set (`def:cap`): `A ⊆ Fin d → ZMod 3` is a
cap set iff `A` contains no three pairwise distinct elements in arithmetic progression
(`x + z = 2 • y`). -/
theorem isCapSet_iff_no_distinct_threeAP {d : ℕ} (A : Finset (Fin d → ZMod 3)) :
    A.IsCapSet ↔
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + z ≠ 2 • y := by
  have hconv : ∀ x y z : Fin d → ZMod 3, x + z = 2 • y ↔ x + y + z = 0 := by
    intro x y z
    have h2y : (2 : ℕ) • y = -y := by
      rw [eq_neg_iff_add_eq_zero, two_nsmul]
      exact add_self_add_self_zmod3 y
    rw [h2y, eq_neg_iff_add_eq_zero]
    constructor <;> intro h
    · calc x + y + z = x + z + y := by abel
        _ = 0 := h
    · calc x + z + y = x + y + z := by abel
        _ = 0 := h
  simp only [isCapSet_iff_no_distinct_zeroSum, ne_eq, hconv]

/-- The binary hypercube `{0, 1}ⁿ ⊆ Fin n → ZMod 3`. -/
def binaryCubeCap (n : ℕ) : Finset (Fin n → ZMod 3) :=
  Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset (ZMod 3))

theorem binaryCubeCap_def (n : ℕ) :
    binaryCubeCap n = Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset (ZMod 3)) := by
  rw [binaryCubeCap]

@[simp]
theorem mem_binaryCubeCap_iff {n : ℕ} {x : Fin n → ZMod 3} :
    x ∈ binaryCubeCap n ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  simp [binaryCubeCap, Finset.mem_insert, Finset.mem_singleton]

/-- `{0, 1}ⁿ ⊆ Fin n → ZMod 3` has cardinality `2^n`. -/
@[simp]
theorem card_binaryCubeCap (n : ℕ) : (binaryCubeCap n).card = 2 ^ n := by
  rw [binaryCubeCap_def, Fintype.card_piFinset]
  have hcard : ({0, 1} : Finset (ZMod 3)).card = 2 := by decide
  simp [hcard]

/-- `{0, 1}ⁿ ⊆ Fin n → ZMod 3` is a cap set (trivial `2^n` lower bound). -/
theorem isCapSet_binaryCubeCap (n : ℕ) : (binaryCubeCap n).IsCapSet := by
  intro x hx y hy z hz hxyz
  rw [mem_binaryCubeCap_iff] at hx hy hz
  have hcoord : ∀ i : Fin n, x i = y i ∧ y i = z i := fun i ↦ by
    have hi := congrFun hxyz i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    rcases hx i with hx0 | hx1 <;> rcases hy i with hy0 | hy1 <;>
      rcases hz i with hz0 | hz1
    · exact ⟨hx0.trans hy0.symm, hy0.trans hz0.symm⟩
    · simp [hx0, hy0, hz1] at hi
    · simp [hx0, hy1, hz0] at hi
    · rw [hx0, hy1, hz1] at hi; exact absurd hi (by decide)
    · rw [hx1, hy0, hz0] at hi; exact absurd hi (by decide)
    · rw [hx1, hy0, hz1] at hi; exact absurd hi (by decide)
    · rw [hx1, hy1, hz0] at hi; exact absurd hi (by decide)
    · exact ⟨hx1.trans hy1.symm, hy1.trans hz1.symm⟩
  exact ⟨funext fun i ↦ (hcoord i).1, funext fun i ↦ (hcoord i).2⟩

end CapSetEquiv

section DirectProductAndAsymptotics

/-- Product cap sets (`def:ProdCap`): if `A ⊆ Fin n → ZMod 3` and `B ⊆ Fin m → ZMod 3` are cap
sets, then `A.capProd B ⊆ Fin (n + m) → ZMod 3` is a cap set of size `A.card * B.card`. -/
theorem exists_capSet_prod {n m : ℕ} {A : Finset (Fin n → ZMod 3)}
    {B : Finset (Fin m → ZMod 3)} (hA : A.IsCapSet) (hB : B.IsCapSet) :
    ∃ C : Finset (Fin (n + m) → ZMod 3), C.IsCapSet ∧ C.card = A.card * B.card :=
  ⟨A.capProd B, hA.capProd hB, Finset.card_capProd A B⟩

private def castCapSet {a b : ℕ} (h : a = b) (A : Finset (Fin a → ZMod 3)) :
    Finset (Fin b → ZMod 3) :=
  A.map (Equiv.piCongrLeft (fun _ ↦ ZMod 3) (Fin.castOrderIso h).toEquiv).toEmbedding

private lemma isCapSet_castCapSet {a b : ℕ} (h : a = b) {A : Finset (Fin a → ZMod 3)}
    (hA : A.IsCapSet) : (castCapSet h A).IsCapSet := by
  subst h
  intro x hx y hy z hz hxyz
  simp only [castCapSet, Finset.mem_map, Equiv.toEmbedding_apply] at hx hy hz
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  rcases hz with ⟨z', hz', rfl⟩
  have hsum : x' + y' + z' = 0 := by
    ext i
    have hi := congrFun hxyz i
    simpa [Equiv.piCongrLeft_apply] using hi
  obtain ⟨h1, h2⟩ := hA x' hx' y' hy' z' hz' hsum
  exact ⟨congrArg _ h1, congrArg _ h2⟩

private lemma card_castCapSet {a b : ℕ} (h : a = b) (A : Finset (Fin a → ZMod 3)) :
    (castCapSet h A).card = A.card := by
  rw [castCapSet, Finset.card_map]

/-- Asymptotic lower-bound extraction (`prop:lower bound asymptotic`): given a nonempty cap set
`A ⊆ Fin n → ZMod 3` (`0 < n`) with `c^n ≤ A.card` (`0 < c`) and `0 < ε ≤ c`, for all
sufficiently large `m` there exists a cap set in `Fin m → ZMod 3` of size strictly exceeding
`(c - ε)^m`. -/
theorem exists_capSet_asymptotic_lower_bound {n : ℕ} (hn : 0 < n) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hεc : ε ≤ c)
    {A : Finset (Fin n → ZMod 3)} (hA : A.IsCapSet) (hcard : c ^ n ≤ (A.card : ℝ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M, ∃ B : Finset (Fin m → ZMod 3),
      B.IsCapSet ∧ (c - ε) ^ m < (B.card : ℝ) := by
  have hA_pos : 0 < A.card := by
    by_contra h0
    have hcard0 : A.card = 0 := Nat.eq_zero_of_not_pos h0
    have hcn : (0 : ℝ) < c ^ n := pow_pos hc n
    rw [hcard0, Nat.cast_zero] at hcard
    linarith
  have hA_one : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_pos
  by_cases hc1 : c ≤ 1
  · refine ⟨1, Nat.one_pos, fun m hm ↦ ⟨{(0 : Fin m → ZMod 3)}, Finset.isCapSet_singleton _, ?_⟩⟩
    rw [Finset.card_singleton, Nat.cast_one]
    have h0 : 0 ≤ c - ε := sub_nonneg.mpr hεc
    have hlt1 : c - ε < 1 := by linarith
    exact pow_lt_one₀ h0 hlt1 (by omega)
  · push Not at hc1
    have hq_nonneg : 0 ≤ (c - ε) / c := div_nonneg (sub_nonneg.mpr hεc) hc.le
    have hq_lt : (c - ε) / c < 1 := (div_lt_one hc).mpr (by linarith)
    have htarget : (0 : ℝ) < 1 / c ^ n := by positivity
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one htarget hq_lt
    refine ⟨max M₀ 1, (by omega : 0 < max M₀ 1), fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hmM : M₀ ≤ m := le_trans (le_max_left _ _) hm
    let k := m / n
    let r := m % n
    have hmk : k * n + r = m := by
      dsimp [k, r]
      exact Nat.div_add_mod' m n
    let B0 : Finset (Fin (k * n + r) → ZMod 3) :=
      (A.capPow k).capProd ({(0 : Fin r → ZMod 3)})
    let B : Finset (Fin m → ZMod 3) := castCapSet hmk B0
    have hB_cap : B.IsCapSet :=
      isCapSet_castCapSet hmk ((hA.capPow k).capProd (Finset.isCapSet_singleton _))
    have hB_card : B.card = A.card ^ k := by
      rw [card_castCapSet, Finset.card_capProd, Finset.card_capPow, Finset.card_singleton, mul_one]
    refine ⟨B, hB_cap, ?_⟩
    rw [hB_card, Nat.cast_pow]
    have hpow_le : ((c - ε) / c) ^ m ≤ ((c - ε) / c) ^ M₀ :=
      pow_le_pow_of_le_one hq_nonneg hq_lt.le hmM
    have hdiv_lt : ((c - ε) / c) ^ m < 1 / c ^ n := hpow_le.trans_lt hM₀
    have hcm_pos : (0 : ℝ) < c ^ m := pow_pos hc m
    have hcn_pos : (0 : ℝ) < c ^ n := pow_pos hc n
    rw [div_pow, div_lt_div_iff₀ hcm_pos hcn_pos, one_mul] at hdiv_lt
    have hcr_lt : c ^ r < c ^ n := pow_lt_pow_right₀ hc1 (Nat.mod_lt m hn)
    have hm_split : c ^ m = c ^ (k * n) * c ^ r := by
      rw [← hmk, pow_add]
    have hlt_kn : (c - ε) ^ m < c ^ (k * n) := by
      have h1 : (c - ε) ^ m * c ^ n < c ^ (k * n) * c ^ r := by simpa [hm_split] using hdiv_lt
      have h2 : (c - ε) ^ m * c ^ n < c ^ (k * n) * c ^ n :=
        lt_trans h1 (mul_lt_mul_of_pos_left hcr_lt (pow_pos hc (k * n)))
      exact lt_of_mul_lt_mul_right h2 hcn_pos.le
    have hckn_le : c ^ (k * n) ≤ (A.card : ℝ) ^ k := by
      rw [mul_comm k n, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hcard k
    exact hlt_kn.trans_le hckn_le

/-- Unrestricted root version of `prop:lower bound asymptotic`: valid for every `ε > 0` without an
upper cap on `ε`. -/
theorem exists_capSet_root_lower_bound {n : ℕ} (hn : 0 < n) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    {A : Finset (Fin n → ZMod 3)} (hA : A.IsCapSet) (hcard : c ^ n ≤ (A.card : ℝ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M, ∃ B : Finset (Fin m → ZMod 3),
      B.IsCapSet ∧ c - ε < (B.card : ℝ) ^ (1 / (m : ℝ)) := by
  by_cases hεc : ε ≤ c
  · obtain ⟨M, hM, hspec⟩ := exists_capSet_asymptotic_lower_bound hn hc hε hεc hA hcard
    refine ⟨M, hM, fun m hm ↦ ?_⟩
    obtain ⟨B, hB, hlt⟩ := hspec m hm
    refine ⟨B, hB, ?_⟩
    have hm_pos : 0 < m := lt_of_lt_of_le hM hm
    have hm_r : (0 : ℝ) < m := by positivity
    have hce_nonneg : 0 ≤ c - ε := sub_nonneg.mpr hεc
    have hB_pos : (0 : ℝ) < B.card := lt_of_le_of_lt (by positivity) hlt
    have hrpow : ((c - ε) ^ m) ^ (1 / (m : ℝ)) < (B.card : ℝ) ^ (1 / (m : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) hlt (by positivity)
    rwa [← Real.rpow_natCast (c - ε) m, ← Real.rpow_mul hce_nonneg,
      mul_one_div_cancel hm_r.ne', Real.rpow_one] at hrpow
  · push Not at hεc
    refine ⟨1, Nat.one_pos, fun m hm ↦ ⟨{(0 : Fin m → ZMod 3)}, Finset.isCapSet_singleton _, ?_⟩⟩
    rw [Finset.card_singleton, Nat.cast_one, Real.one_rpow]
    linarith

/-- Direct products cannot beat the better constituent growth rate (Remark L115):
`((A.capProd B).card : ℝ) ^ (1 / (n + m : ℝ)) ≤ max (A.card ^ (1/n)) (B.card ^ (1/m))`. -/
theorem directProduct_root_le_max {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Finset (Fin n → ZMod 3)) (B : Finset (Fin m → ZMod 3)) :
    ((A.capProd B).card : ℝ) ^ (1 / ((n + m : ℕ) : ℝ)) ≤
      max ((A.card : ℝ) ^ (1 / (n : ℝ))) ((B.card : ℝ) ^ (1 / (m : ℝ))) := by
  let M := max ((A.card : ℝ) ^ (1 / (n : ℝ))) ((B.card : ℝ) ^ (1 / (m : ℝ)))
  have hM_nonneg : 0 ≤ M := le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnm_pos : (0 : ℝ) < (n + m : ℕ) := by positivity
  have hA_le : (A.card : ℝ) ≤ M ^ n := by
    have h1 : (A.card : ℝ) ^ (1 / (n : ℝ)) ≤ M := le_max_left _ _
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 n
    rwa [← Real.rpow_natCast ((A.card : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel hn_pos.ne', Real.rpow_one] at h2
  have hB_le : (B.card : ℝ) ≤ M ^ m := by
    have h1 : (B.card : ℝ) ^ (1 / (m : ℝ)) ≤ M := le_max_right _ _
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 m
    rwa [← Real.rpow_natCast ((B.card : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel hm_pos.ne', Real.rpow_one] at h2
  have hprod_le : ((A.capProd B).card : ℝ) ≤ M ^ (n + m) := by
    rw [Finset.card_capProd, Nat.cast_mul, pow_add]
    exact mul_le_mul hA_le hB_le (Nat.cast_nonneg _) (by positivity)
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hprod_le
    (by positivity : 0 ≤ 1 / ((n + m : ℕ) : ℝ))
  rwa [← Real.rpow_natCast M (n + m), ← Real.rpow_mul hM_nonneg,
    mul_one_div_cancel hnm_pos.ne', Real.rpow_one] at hrpow

end DirectProductAndAsymptotics

section AdmissibleProductsAndMeta

/-- Equivalence identifying `(Fin m → Fin 3) × (Fin r → Fin 3)` with `Fin (m + r) → Fin 3`. -/
def ternaryPairEquiv (m r : ℕ) :
    ((Fin m → Fin 3) × (Fin r → Fin 3)) ≃ (Fin (m + r) → Fin 3) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun f := (fun i ↦ f (finSumFinEquiv (Sum.inl i)), fun j ↦ f (finSumFinEquiv (Sum.inr j)))
  left_inv p := by ext i <;> simp
  right_inv f := by
    ext i
    rcases hx : finSumFinEquiv.symm i with a | b
    · simp only [hx, Sum.elim_inl]; rw [← hx, finSumFinEquiv.apply_symm_apply]
    · simp only [hx, Sum.elim_inr]; rw [← hx, finSumFinEquiv.apply_symm_apply]

@[simp]
theorem ternaryPairEquiv_symm_apply_fst {m r : ℕ} (f : Fin (m + r) → Fin 3) (i : Fin m) :
    ((ternaryPairEquiv m r).symm f).1 i = f (finSumFinEquiv (Sum.inl i)) := by
  rfl

@[simp]
theorem ternaryPairEquiv_symm_apply_snd {m r : ℕ} (f : Fin (m + r) → Fin 3) (j : Fin r) :
    ((ternaryPairEquiv m r).symm f).2 j = f (finSumFinEquiv (Sum.inr j)) := by
  rfl

@[simp]
theorem ternaryPairEquiv_apply_inl {m r : ℕ} (a : Fin m → Fin 3) (b : Fin r → Fin 3) (i : Fin m) :
    ternaryPairEquiv m r (a, b) (Fin.castAdd r i) = a i := by
  rw [← finSumFinEquiv_apply_left]
  simp [ternaryPairEquiv]

@[simp]
theorem ternaryPairEquiv_apply_inr {m r : ℕ} (a : Fin m → Fin 3) (b : Fin r → Fin 3) (j : Fin r) :
    ternaryPairEquiv m r (a, b) (Fin.natAdd m j) = b j := by
  rw [← finSumFinEquiv_apply_right]
  simp [ternaryPairEquiv]

/-- Direct product of ternary sets `S ⊆ Fin m → Fin 3` and `T ⊆ Fin r → Fin 3` in
`Fin (m + r) → Fin 3`. -/
def admissibleProd {m r : ℕ} (S : Finset (Fin m → Fin 3)) (T : Finset (Fin r → Fin 3)) :
    Finset (Fin (m + r) → Fin 3) :=
  (S ×ˢ T).map (ternaryPairEquiv m r).toEmbedding

@[simp]
theorem mem_admissibleProd_iff {m r : ℕ} {S : Finset (Fin m → Fin 3)}
    {T : Finset (Fin r → Fin 3)} {x : Fin (m + r) → Fin 3} :
    x ∈ admissibleProd S T ↔
      ((ternaryPairEquiv m r).symm x).1 ∈ S ∧ ((ternaryPairEquiv m r).symm x).2 ∈ T := by
  simp only [admissibleProd, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    simp [hp1, hp2]
  · rintro ⟨hx1, hx2⟩
    exact ⟨(ternaryPairEquiv m r).symm x, ⟨hx1, hx2⟩, (ternaryPairEquiv m r).apply_symm_apply x⟩

@[simp]
theorem card_admissibleProd {m r : ℕ} (S : Finset (Fin m → Fin 3))
    (T : Finset (Fin r → Fin 3)) :
    (admissibleProd S T).card = S.card * T.card := by
  rw [admissibleProd, Finset.card_map, Finset.card_product]

private lemma isGoodTriple_of_two_zero_one_nz {a b c : Fin 3}
    (ha : a = 0) (hb : b = 0) (hc : c ≠ 0) : Ternary.IsGoodTriple a b c :=
  Or.inl ⟨ha, hb, hc⟩

private lemma isGoodTriple_swap12' {a b c : Fin 3} (h : Ternary.IsGoodTriple a b c) :
    Ternary.IsGoodTriple b a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma isGoodTriple_swap23' {a b c : Fin 3} (h : Ternary.IsGoodTriple a b c) :
    Ternary.IsGoodTriple a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma isGoodTriple_swap13' {a b c : Fin 3} (h : Ternary.IsGoodTriple a b c) :
    Ternary.IsGoodTriple c b a :=
  isGoodTriple_swap12' (isGoodTriple_swap23' (isGoodTriple_swap12' h))

/-- Direct product of admissible sets (`prop: ad prod`): if `S ⊆ Fin m → Fin 3` and
`T ⊆ Fin r → Fin 3` are admissible, then `admissibleProd S T` is admissible. -/
theorem isAdmissibleTernary_admissibleProd {m r : ℕ} {S : Finset (Fin m → Fin 3)}
    {T : Finset (Fin r → Fin 3)} (hS : S.IsAdmissibleTernary) (hT : T.IsAdmissibleTernary) :
    (admissibleProd S T).IsAdmissibleTernary := by
  constructor
  · intro x hx y hy hne
    rw [mem_admissibleProd_iff] at hx hy
    set x₁ := ((ternaryPairEquiv m r).symm x).1
    set x₂ := ((ternaryPairEquiv m r).symm x).2
    set y₁ := ((ternaryPairEquiv m r).symm y).1
    set y₂ := ((ternaryPairEquiv m r).symm y).2
    have hxy : x₁ ≠ y₁ ∨ x₂ ≠ y₂ := by
      by_contra h
      push Not at h
      exact hne ((ternaryPairEquiv m r).symm.injective (Prod.ext h.1 h.2))
    rcases hxy with h1 | h2
    · obtain ⟨⟨i, hi0, hi1⟩, ⟨j, hj1, hj0⟩⟩ := hS.1 x₁ hx.1 y₁ hy.1 h1
      refine ⟨⟨finSumFinEquiv (Sum.inl i), ?_, ?_⟩, ⟨finSumFinEquiv (Sum.inl j), ?_, ?_⟩⟩ <;>
        simpa [x₁, y₁] using (by first | exact hi0 | exact hi1 | exact hj1 | exact hj0)
    · obtain ⟨⟨i, hi0, hi1⟩, ⟨j, hj1, hj0⟩⟩ := hT.1 x₂ hx.2 y₂ hy.2 h2
      refine ⟨⟨finSumFinEquiv (Sum.inr i), ?_, ?_⟩, ⟨finSumFinEquiv (Sum.inr j), ?_, ?_⟩⟩ <;>
        simpa [x₂, y₂] using (by first | exact hi0 | exact hi1 | exact hj1 | exact hj0)
  · intro x hx y hy z hz hxy hyz hxz
    rw [mem_admissibleProd_iff] at hx hy hz
    set x₁ := ((ternaryPairEquiv m r).symm x).1
    set x₂ := ((ternaryPairEquiv m r).symm x).2
    set y₁ := ((ternaryPairEquiv m r).symm y).1
    set y₂ := ((ternaryPairEquiv m r).symm y).2
    set z₁ := ((ternaryPairEquiv m r).symm z).1
    set z₂ := ((ternaryPairEquiv m r).symm z).2
    by_cases h1 : x₁ ≠ y₁ ∧ y₁ ≠ z₁ ∧ x₁ ≠ z₁
    · obtain ⟨k, hk⟩ := hS.2 x₁ hx.1 y₁ hy.1 z₁ hz.1 h1.1 h1.2.1 h1.2.2
      exact ⟨finSumFinEquiv (Sum.inl k), by simpa [x₁, y₁, z₁] using hk⟩
    · by_cases h2 : x₂ ≠ y₂ ∧ y₂ ≠ z₂ ∧ x₂ ≠ z₂
      · obtain ⟨k, hk⟩ := hT.2 x₂ hx.2 y₂ hy.2 z₂ hz.2 h2.1 h2.2.1 h2.2.2
        exact ⟨finSumFinEquiv (Sum.inr k), by simpa [x₂, y₂, z₂] using hk⟩
      · have hpair : ∀ (a : Fin (m + r) → Fin 3),
            ((ternaryPairEquiv m r).symm a).1 ∈ S ∧ ((ternaryPairEquiv m r).symm a).2 ∈ T →
            ∀ (b : Fin (m + r) → Fin 3),
            ((ternaryPairEquiv m r).symm b).1 ∈ S ∧ ((ternaryPairEquiv m r).symm b).2 ∈ T →
            ∀ (c : Fin (m + r) → Fin 3),
            ((ternaryPairEquiv m r).symm c).1 ∈ S ∧ ((ternaryPairEquiv m r).symm c).2 ∈ T →
            ((ternaryPairEquiv m r).symm a).1 = ((ternaryPairEquiv m r).symm b).1 →
            a ≠ b → b ≠ c → a ≠ c →
            ((ternaryPairEquiv m r).symm a).1 ≠ ((ternaryPairEquiv m r).symm c).1 →
            ∃ k, Ternary.IsGoodTriple (a k) (b k) (c k) := by
          intro a ha b _ c hc hab1 _ _ _ hac1
          obtain ⟨⟨k, hk0, hk1⟩, _⟩ := hS.1 _ ha.1 _ hc.1 hac1
          refine ⟨finSumFinEquiv (Sum.inl k), Or.inl ⟨?_, ?_, ?_⟩⟩
          · exact hk0
          · exact (congrFun hab1 k).symm.trans hk0
          · exact hk1
        by_cases hxy1 : x₁ = y₁
        · have hne1 : x₁ ≠ z₁ := by
            intro h
            have hxz2 : x₂ ≠ z₂ := fun h2' ↦
              hxz ((ternaryPairEquiv m r).symm.injective (Prod.ext h h2'))
            have hxy2 : x₂ ≠ y₂ := fun h2' ↦
              hxy ((ternaryPairEquiv m r).symm.injective (Prod.ext hxy1 h2'))
            have hyz2 : y₂ ≠ z₂ := fun h2' ↦ hyz ((ternaryPairEquiv m r).symm.injective
              (Prod.ext (hxy1.symm.trans h) h2'))
            exact h2 ⟨hxy2, hyz2, hxz2⟩
          exact hpair x hx y hy z hz hxy1 hxy hyz hxz hne1
        · by_cases hyz1 : y₁ = z₁
          · have hne1 : y₁ ≠ x₁ := Ne.symm hxy1
            obtain ⟨k, hk⟩ := hpair y hy z hz x hx hyz1 hyz hxz.symm hxy.symm hne1
            exact ⟨k, isGoodTriple_swap13' (isGoodTriple_swap12' hk)⟩
          · have hxz1 : x₁ = z₁ := by tauto
            obtain ⟨k, hk⟩ := hpair x hx z hz y hy hxz1 hxz hyz.symm hxy hxy1
            exact ⟨k, isGoodTriple_swap23' hk⟩

/-- Meta-extendable triple of admissible sets (`def:meta ext`): `S₀, S₁, S₂ ⊆ Fin m → Fin 3` are
admissible sets satisfying weight domination `weight(s₀) < weight(s')` for `s₀ ∈ S₀`,
`s' ∈ S₁ ∪ S₂`, together with the two mixed zero-sum-free-style `IsGoodTriple` conditions. -/
def IsMetaExtendable {m : ℕ} (S₀ S₁ S₂ : Finset (Fin m → Fin 3)) : Prop :=
  S₀.IsAdmissibleTernary ∧ S₁.IsAdmissibleTernary ∧ S₂.IsAdmissibleTernary ∧
    (∀ s ∈ S₀, ∀ s', s' ∈ S₁ ∨ s' ∈ S₂ → Finset.ternaryWeight s < Finset.ternaryWeight s') ∧
    (∀ x ∈ S₀, ∀ y ∈ S₀, ∀ z, z ∈ S₁ ∨ z ∈ S₂ →
      ∃ k : Fin m, Ternary.IsGoodTriple (x k) (y k) (z k)) ∧
    (∀ x ∈ S₀, ∀ y ∈ S₁, ∀ z ∈ S₂,
      ∃ k : Fin m, Ternary.IsGoodTriple (x k) (y k) (z k))

theorem isMetaExtendable_def {m : ℕ} (S₀ S₁ S₂ : Finset (Fin m → Fin 3)) :
    IsMetaExtendable S₀ S₁ S₂ =
      (S₀.IsAdmissibleTernary ∧ S₁.IsAdmissibleTernary ∧ S₂.IsAdmissibleTernary ∧
        (∀ s ∈ S₀, ∀ s', s' ∈ S₁ ∨ s' ∈ S₂ → Finset.ternaryWeight s < Finset.ternaryWeight s') ∧
        (∀ x ∈ S₀, ∀ y ∈ S₀, ∀ z, z ∈ S₁ ∨ z ∈ S₂ →
          ∃ k : Fin m, Ternary.IsGoodTriple (x k) (y k) (z k)) ∧
        (∀ x ∈ S₀, ∀ y ∈ S₁, ∀ z ∈ S₂,
          ∃ k : Fin m, Ternary.IsGoodTriple (x k) (y k) (z k))) := by
  unfold IsMetaExtendable; rfl

@[simp, grind =]
theorem isMetaExtendable_iff {m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)} :
    IsMetaExtendable S₀ S₁ S₂ ↔
      S₀.IsAdmissibleTernary ∧ S₁.IsAdmissibleTernary ∧ S₂.IsAdmissibleTernary ∧
        (∀ s ∈ S₀, ∀ s', s' ∈ S₁ ∨ s' ∈ S₂ → Finset.ternaryWeight s < Finset.ternaryWeight s') ∧
        (∀ x ∈ S₀, ∀ y ∈ S₀, ∀ z, z ∈ S₁ ∨ z ∈ S₂ →
          ∃ k : Fin m, Ternary.IsGoodTriple (x k) (y k) (z k)) ∧
        (∀ x ∈ S₀, ∀ y ∈ S₁, ∀ z ∈ S₂,
          ∃ k : Fin m, Ternary.IsGoodTriple (x k) (y k) (z k)) :=
  Iff.rfl

private lemma exists_zero_of_ternaryWeight_lt {m : ℕ} {s s' : Fin m → Fin 3}
    (hlt : Finset.ternaryWeight s < Finset.ternaryWeight s') :
    ∃ k : Fin m, s k = 0 ∧ s' k ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ.filter fun k : Fin m ↦ s' k ≠ 0) ⊆
      (Finset.univ.filter fun k : Fin m ↦ s k ≠ 0) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    intro hs0
    exact hk (h k hs0)
  have hcard : Finset.ternaryWeight s' ≤ Finset.ternaryWeight s := Finset.card_le_card hsub
  omega

/-- In any meta-extendable collection `(S₀, S₁, S₂)`, `S₀` is disjoint from `S₁`. -/
theorem IsMetaExtendable.disjoint_zero_one {m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    (h : IsMetaExtendable S₀ S₁ S₂) : Disjoint S₀ S₁ := by
  rw [Finset.disjoint_left]
  intro s hs0 hs1
  have hlt := h.2.2.2.1 s hs0 s (Or.inl hs1)
  omega

/-- In any meta-extendable collection `(S₀, S₁, S₂)`, `S₀` is disjoint from `S₂`. -/
theorem IsMetaExtendable.disjoint_zero_two {m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    (h : IsMetaExtendable S₀ S₁ S₂) : Disjoint S₀ S₂ := by
  rw [Finset.disjoint_left]
  intro s hs0 hs2
  have hlt := h.2.2.2.1 s hs0 s (Or.inr hs2)
  omega

/-- Equivalence identifying `Fin r → Fin m → Fin 3` with `Fin (r * m) → Fin 3` via
`finProdFinEquiv`. -/
def ternaryBlockEquiv (r m : ℕ) :
    (Fin r → (Fin m → Fin 3)) ≃ (Fin (r * m) → Fin 3) where
  toFun f p := f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  invFun g i j := g (finProdFinEquiv (i, j))
  left_inv f := by ext i j; simp
  right_inv g := funext fun p ↦ congrArg g (finProdFinEquiv.apply_symm_apply p)

@[simp]
theorem ternaryBlockEquiv_symm_apply {r m : ℕ} (g : Fin (r * m) → Fin 3) (i : Fin r) (j : Fin m) :
    (ternaryBlockEquiv r m).symm g i j = g (finProdFinEquiv (i, j)) := by
  rfl

@[simp]
theorem ternaryBlockEquiv_apply_finProdFinEquiv {r m : ℕ} (f : Fin r → Fin m → Fin 3)
    (i : Fin r) (j : Fin m) :
    ternaryBlockEquiv r m f (finProdFinEquiv (i, j)) = f i j := by
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = f i j
  rw [Equiv.symm_apply_apply]

/-- Single-pattern block `t(S₀, S₁, S₂) ⊆ Fin (r * m) → Fin 3` (`def:meta con`). -/
def metaCapBlock {r m : ℕ} (S₀ S₁ S₂ : Finset (Fin m → Fin 3)) (t : Fin r → Fin 3) :
    Finset (Fin (r * m) → Fin 3) :=
  (Fintype.piFinset fun i : Fin r ↦
    match t i with | 0 => S₀ | 1 => S₁ | 2 => S₂).map (ternaryBlockEquiv r m).toEmbedding

@[simp, grind =]
theorem mem_metaCapBlock_iff {r m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    {t : Fin r → Fin 3} {x : Fin (r * m) → Fin 3} :
    x ∈ metaCapBlock S₀ S₁ S₂ t ↔
      ∀ i : Fin r,
        (ternaryBlockEquiv r m).symm x i ∈ (match t i with | 0 => S₀ | 1 => S₁ | 2 => S₂) := by
  simp only [metaCapBlock, Finset.mem_map, Fintype.mem_piFinset, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    rw [Equiv.symm_apply_apply]
    exact hf i
  · intro hx
    exact ⟨(ternaryBlockEquiv r m).symm x, hx, (ternaryBlockEquiv r m).apply_symm_apply x⟩

theorem card_metaCapBlock {r m : ℕ} (S₀ S₁ S₂ : Finset (Fin m → Fin 3)) (t : Fin r → Fin 3) :
    (metaCapBlock S₀ S₁ S₂ t).card =
      ∏ i : Fin r, (match t i with | 0 => S₀ | 1 => S₁ | 2 => S₂).card := by
  rw [metaCapBlock, Finset.card_map, Fintype.card_piFinset]
  rfl

private lemma match_fin3_isAdmissible {m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    (h0 : S₀.IsAdmissibleTernary) (h1 : S₁.IsAdmissibleTernary) (h2 : S₂.IsAdmissibleTernary)
    (a : Fin 3) : (match a with | 0 => S₀ | 1 => S₁ | 2 => S₂).IsAdmissibleTernary := by
  fin_cases a <;> assumption

private lemma isAdmissibleTernary_metaCapBlock {r m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    (h0 : S₀.IsAdmissibleTernary) (h1 : S₁.IsAdmissibleTernary) (h2 : S₂.IsAdmissibleTernary)
    (t : Fin r → Fin 3) : (metaCapBlock S₀ S₁ S₂ t).IsAdmissibleTernary := by
  constructor
  · intro x hx y hy hne
    rw [mem_metaCapBlock_iff] at hx hy
    have hex : ∃ i : Fin r, (ternaryBlockEquiv r m).symm x i ≠
        (ternaryBlockEquiv r m).symm y i := by
      by_contra h
      push Not at h
      exact hne ((ternaryBlockEquiv r m).symm.injective (funext h))
    rcases hex with ⟨i, hi⟩
    obtain ⟨⟨k₁, hk10, hk11⟩, ⟨k₂, hk21, hk20⟩⟩ :=
      (match_fin3_isAdmissible h0 h1 h2 (t i)).1 _ (hx i) _ (hy i) hi
    exact ⟨⟨finProdFinEquiv (i, k₁), hk10, hk11⟩, ⟨finProdFinEquiv (i, k₂), hk21, hk20⟩⟩
  · intro x hx y hy z hz hxy hyz hxz
    rw [mem_metaCapBlock_iff] at hx hy hz
    by_cases hex : ∃ i : Fin r,
        (ternaryBlockEquiv r m).symm x i ≠ (ternaryBlockEquiv r m).symm y i ∧
        (ternaryBlockEquiv r m).symm y i ≠ (ternaryBlockEquiv r m).symm z i ∧
        (ternaryBlockEquiv r m).symm x i ≠ (ternaryBlockEquiv r m).symm z i
    · rcases hex with ⟨i, h12, h23, h13⟩
      obtain ⟨k, hk⟩ :=
        (match_fin3_isAdmissible h0 h1 h2 (t i)).2 _ (hx i) _ (hy i) _ (hz i) h12 h23 h13
      exact ⟨finProdFinEquiv (i, k), hk⟩
    · push Not at hex
      have hi_ex : ∃ i : Fin r, (ternaryBlockEquiv r m).symm x i ≠
          (ternaryBlockEquiv r m).symm y i := by
        by_contra h
        push Not at h
        exact hxy ((ternaryBlockEquiv r m).symm.injective (funext h))
      rcases hi_ex with ⟨i, hi_xy⟩
      have hagree_two : ∀ (a : Fin (r * m) → Fin 3),
          (∀ j : Fin r, (ternaryBlockEquiv r m).symm a j ∈
              (match t j with | 0 => S₀ | 1 => S₁ | 2 => S₂)) →
          ∀ (b : Fin (r * m) → Fin 3),
          (∀ j : Fin r, (ternaryBlockEquiv r m).symm b j ∈
              (match t j with | 0 => S₀ | 1 => S₁ | 2 => S₂)) →
          ∀ (c : Fin (r * m) → Fin 3),
          (∀ j : Fin r, (ternaryBlockEquiv r m).symm c j ∈
              (match t j with | 0 => S₀ | 1 => S₁ | 2 => S₂)) →
          a ≠ b → b ≠ c → a ≠ c →
          (∃ u : Fin r, (ternaryBlockEquiv r m).symm a u = (ternaryBlockEquiv r m).symm b u ∧
            (ternaryBlockEquiv r m).symm a u ≠ (ternaryBlockEquiv r m).symm c u) →
          ∃ p, Ternary.IsGoodTriple (a p) (b p) (c p) := by
        intro a ha b hb c hc _ _ _ ⟨u, huab, huac⟩
        obtain ⟨⟨k, hk0, hk1⟩, _⟩ :=
          (match_fin3_isAdmissible h0 h1 h2 (t u)).1 _ (ha u) _ (hc u) huac
        refine ⟨finProdFinEquiv (u, k), Or.inl ⟨hk0, ?_, hk1⟩⟩
        exact (congrFun huab k).symm.trans hk0
      have hi_eq : (ternaryBlockEquiv r m).symm y i = (ternaryBlockEquiv r m).symm z i ∨
          (ternaryBlockEquiv r m).symm x i = (ternaryBlockEquiv r m).symm z i := by
        by_contra h
        push Not at h
        exact h.2 (hex i hi_xy h.1)
      rcases hi_eq with hiyz | hixz
      · have hnot : ¬ (∀ j, (ternaryBlockEquiv r m).symm y j =
            (ternaryBlockEquiv r m).symm z j) := fun h ↦
          hyz ((ternaryBlockEquiv r m).symm.injective (funext h))
        push Not at hnot
        rcases hnot with ⟨j, hjyz⟩
        have hj_eq : (ternaryBlockEquiv r m).symm x j = (ternaryBlockEquiv r m).symm y j ∨
            (ternaryBlockEquiv r m).symm x j = (ternaryBlockEquiv r m).symm z j := by
          by_contra h
          push Not at h
          exact h.2 (hex j h.1 hjyz)
        rcases hj_eq with hjxy | hjxz
        · exact hagree_two x hx y hy z hz hxy hyz hxz ⟨j, hjxy, fun e ↦ hjyz (hjxy.symm.trans e)⟩
        · obtain ⟨p, hp⟩ :=
            hagree_two x hx z hz y hy hxz hyz.symm hxy ⟨j, hjxz, fun e ↦ hjyz (e.symm.trans hjxz)⟩
          exact ⟨p, isGoodTriple_swap23' hp⟩
      · have hnot : ¬ (∀ j, (ternaryBlockEquiv r m).symm x j =
            (ternaryBlockEquiv r m).symm z j) := fun h ↦
          hxz ((ternaryBlockEquiv r m).symm.injective (funext h))
        push Not at hnot
        rcases hnot with ⟨j, hjxz⟩
        have hj_eq : (ternaryBlockEquiv r m).symm x j = (ternaryBlockEquiv r m).symm y j ∨
            (ternaryBlockEquiv r m).symm y j = (ternaryBlockEquiv r m).symm z j := by
          by_contra h
          push Not at h
          exact hjxz (hex j h.1 h.2)
        rcases hj_eq with hjxy | hjyz
        · exact hagree_two x hx y hy z hz hxy hyz hxz ⟨j, hjxy, hjxz⟩
        · obtain ⟨p, hp⟩ :=
            hagree_two y hy z hz x hx hyz hxz.symm hxy.symm
              ⟨j, hjyz, fun e ↦ hjxz (e.symm.trans hjyz)⟩
          exact ⟨p, isGoodTriple_swap13' (isGoodTriple_swap12' hp)⟩

/-- Meta-extended product `T(S₀, S₁, S₂) ⊆ Fin (r * m) → Fin 3` (`def:meta con`). -/
def metaCapProduct {r m : ℕ} (S₀ S₁ S₂ : Finset (Fin m → Fin 3))
    (T : Finset (Fin r → Fin 3)) : Finset (Fin (r * m) → Fin 3) :=
  T.biUnion (metaCapBlock S₀ S₁ S₂)

@[simp, grind =]
theorem mem_metaCapProduct_iff {r m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    {T : Finset (Fin r → Fin 3)} {x : Fin (r * m) → Fin 3} :
    x ∈ metaCapProduct S₀ S₁ S₂ T ↔ ∃ t ∈ T, x ∈ metaCapBlock S₀ S₁ S₂ t := by
  simp [metaCapProduct]

private lemma mem_nonzero_metaBlock {m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    {a : Fin 3} (ha : a ≠ 0) {v : Fin m → Fin 3}
    (hv : v ∈ match a with | 0 => S₀ | 1 => S₁ | 2 => S₂) :
    v ∈ S₁ ∨ v ∈ S₂ := by
  fin_cases a
  · exact absurd rfl ha
  · exact Or.inl hv
  · exact Or.inr hv

private lemma goodTriple_meta_exists {m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    (hS : IsMetaExtendable S₀ S₁ S₂) {a b c : Fin 3} (hgood : Ternary.IsGoodTriple a b c)
    {u : Fin m → Fin 3} (hu : u ∈ match a with | 0 => S₀ | 1 => S₁ | 2 => S₂)
    {v : Fin m → Fin 3} (hv : v ∈ match b with | 0 => S₀ | 1 => S₁ | 2 => S₂)
    {w : Fin m → Fin 3} (hw : w ∈ match c with | 0 => S₀ | 1 => S₁ | 2 => S₂) :
    ∃ k : Fin m, Ternary.IsGoodTriple (u k) (v k) (w k) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hgood
  · exact hS.2.2.2.2.1 u hu v hv w (Or.inl hw)
  · exact hS.2.2.2.2.1 u hu v hv w (Or.inr hw)
  · obtain ⟨k, hk⟩ := hS.2.2.2.2.1 u hu w hw v (Or.inl hv)
    exact ⟨k, isGoodTriple_swap23' hk⟩
  · exact hS.2.2.2.2.2 u hu v hv w hw
  · obtain ⟨k, hk⟩ := hS.2.2.2.2.1 u hu w hw v (Or.inr hv)
    exact ⟨k, isGoodTriple_swap23' hk⟩
  · obtain ⟨k, hk⟩ := hS.2.2.2.2.2 u hu w hw v hv
    exact ⟨k, isGoodTriple_swap23' hk⟩
  · obtain ⟨k, hk⟩ := hS.2.2.2.2.1 v hv w hw u (Or.inl hu)
    exact ⟨k, isGoodTriple_swap13' (isGoodTriple_swap12' hk)⟩
  · obtain ⟨k, hk⟩ := hS.2.2.2.2.2 v hv u hu w hw
    exact ⟨k, isGoodTriple_swap12' hk⟩
  · obtain ⟨k, hk⟩ := hS.2.2.2.2.2 w hw u hu v hv
    exact ⟨k, isGoodTriple_swap23' (isGoodTriple_swap12' hk)⟩
  · obtain ⟨k, hk⟩ := hS.2.2.2.2.1 v hv w hw u (Or.inr hu)
    exact ⟨k, isGoodTriple_swap13' (isGoodTriple_swap12' hk)⟩
  · obtain ⟨k, hk⟩ := hS.2.2.2.2.2 v hv w hw u hu
    exact ⟨k, isGoodTriple_swap13' (isGoodTriple_swap12' hk)⟩
  · obtain ⟨k, hk⟩ := hS.2.2.2.2.2 w hw v hv u hu
    exact ⟨k, isGoodTriple_swap13' hk⟩

/-- Soundness of the meta-extended product (Lemma L331): if `(S₀, S₁, S₂)` is meta-extendable
and `T` is admissible (meta-admissible), then `metaCapProduct S₀ S₁ S₂ T` is admissible. -/
theorem isAdmissibleTernary_metaCapProduct {r m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    {T : Finset (Fin r → Fin 3)} (hS : IsMetaExtendable S₀ S₁ S₂)
    (hT : T.IsAdmissibleTernary) :
    (metaCapProduct S₀ S₁ S₂ T).IsAdmissibleTernary := by
  constructor
  · intro x hx y hy hne
    rw [mem_metaCapProduct_iff] at hx hy
    rcases hx with ⟨t₁, ht₁, hx₁⟩
    rcases hy with ⟨t₂, ht₂, hy₂⟩
    by_cases h12 : t₁ = t₂
    · subst h12
      exact (isAdmissibleTernary_metaCapBlock hS.1 hS.2.1 hS.2.2.1 t₁).1 x hx₁ y hy₂ hne
    · rw [mem_metaCapBlock_iff] at hx₁ hy₂
      obtain ⟨⟨i, hi0, hi_nz⟩, ⟨j, hj_nz, hj0⟩⟩ := hT.1 t₁ ht₁ t₂ ht₂ h12
      have hxi := hx₁ i; rw [hi0] at hxi
      have hyi := hy₂ i
      obtain ⟨k₁, hk10, hk11⟩ :=
        exists_zero_of_ternaryWeight_lt (hS.2.2.2.1 _ hxi _ (mem_nonzero_metaBlock hi_nz hyi))
      have hxj := hx₁ j
      have hyj := hy₂ j; rw [hj0] at hyj
      obtain ⟨k₂, hk20, hk21⟩ :=
        exists_zero_of_ternaryWeight_lt (hS.2.2.2.1 _ hyj _ (mem_nonzero_metaBlock hj_nz hxj))
      exact ⟨⟨finProdFinEquiv (i, k₁), hk10, hk11⟩, ⟨finProdFinEquiv (j, k₂), hk21, hk20⟩⟩
  · intro x hx y hy z hz hxy hyz hxz
    rw [mem_metaCapProduct_iff] at hx hy hz
    rcases hx with ⟨t₁, ht₁, hx₁⟩
    rcases hy with ⟨t₂, ht₂, hy₂⟩
    rcases hz with ⟨t₃, ht₃, hz₃⟩
    by_cases h12 : t₁ = t₂
    · subst h12
      by_cases h23 : t₁ = t₃
      · subst h23
        exact (isAdmissibleTernary_metaCapBlock hS.1 hS.2.1 hS.2.2.1 t₁).2
          x hx₁ y hy₂ z hz₃ hxy hyz hxz
      · rw [mem_metaCapBlock_iff] at hx₁ hy₂ hz₃
        obtain ⟨⟨i, hi0, hi_nz⟩, _⟩ := hT.1 t₁ ht₁ t₃ ht₃ h23
        have hxi := hx₁ i; have hyi := hy₂ i; have hzi := hz₃ i
        rw [hi0] at hxi hyi
        obtain ⟨k, hk⟩ :=
          hS.2.2.2.2.1 _ hxi _ hyi _ (mem_nonzero_metaBlock hi_nz hzi)
        exact ⟨finProdFinEquiv (i, k), hk⟩
    · by_cases h13 : t₁ = t₃
      · subst h13
        rw [mem_metaCapBlock_iff] at hx₁ hy₂ hz₃
        obtain ⟨⟨i, hi0, hi_nz⟩, _⟩ := hT.1 t₁ ht₁ t₂ ht₂ h12
        have hxi := hx₁ i; have hyi := hy₂ i; have hzi := hz₃ i
        rw [hi0] at hxi hzi
        obtain ⟨k, hk⟩ :=
          hS.2.2.2.2.1 _ hxi _ hzi _ (mem_nonzero_metaBlock hi_nz hyi)
        exact ⟨finProdFinEquiv (i, k), isGoodTriple_swap23' hk⟩
      · by_cases h23 : t₂ = t₃
        · subst h23
          rw [mem_metaCapBlock_iff] at hx₁ hy₂ hz₃
          obtain ⟨⟨i, hi0, hi_nz⟩, _⟩ := hT.1 t₂ ht₂ t₁ ht₁ (Ne.symm h12)
          have hxi := hx₁ i; have hyi := hy₂ i; have hzi := hz₃ i
          rw [hi0] at hyi hzi
          obtain ⟨k, hk⟩ :=
            hS.2.2.2.2.1 _ hyi _ hzi _ (mem_nonzero_metaBlock hi_nz hxi)
          exact ⟨finProdFinEquiv (i, k), isGoodTriple_swap13' (isGoodTriple_swap12' hk)⟩
        · rw [mem_metaCapBlock_iff] at hx₁ hy₂ hz₃
          obtain ⟨i, hi⟩ := hT.2 t₁ ht₁ t₂ ht₂ t₃ ht₃ h12 h23 h13
          obtain ⟨k, hk⟩ := goodTriple_meta_exists hS hi (hx₁ i) (hy₂ i) (hz₃ i)
          exact ⟨finProdFinEquiv (i, k), hk⟩

/-- Pairwise disjointness of `metaCapBlock`s across distinct patterns in an admissible `T`. -/
theorem pairwiseDisjoint_metaCapBlock {r m : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    {T : Finset (Fin r → Fin 3)} (h01 : Disjoint S₀ S₁) (h02 : Disjoint S₀ S₂)
    (hT : T.IsAdmissibleTernary) :
    (T : Set (Fin r → Fin 3)).PairwiseDisjoint (metaCapBlock S₀ S₁ S₂) := by
  intro t ht t' ht' hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxt hxt'
  rw [mem_metaCapBlock_iff] at hxt hxt'
  obtain ⟨⟨i, hi0, hi_nz⟩, _⟩ := hT.1 t ht t' ht' hne
  have h1 := hxt i
  have h2 := hxt' i
  rw [hi0] at h1
  rcases mem_nonzero_metaBlock hi_nz h2 with h21 | h22
  · exact (Finset.disjoint_left.mp h01) h1 h21
  · exact (Finset.disjoint_left.mp h02) h1 h22

/-- Cardinality of `metaCapProduct S₀ S₁ S₂ T` when `T` is constant-weight admissible `I(r, w)`
and `S₁.card = S₂.card`. -/
theorem card_metaCapProduct_of_constWeight {r m w : ℕ} {S₀ S₁ S₂ : Finset (Fin m → Fin 3)}
    {T : Finset (Fin r → Fin 3)} (hS : IsMetaExtendable S₀ S₁ S₂)
    (hcard12 : S₁.card = S₂.card) (hT : Finset.IsConstWeightAdmissible r w T) :
    (metaCapProduct S₀ S₁ S₂ T).card = r.choose w * S₀.card ^ (r - w) * S₁.card ^ w := by
  rw [metaCapProduct, Finset.card_biUnion
    (pairwiseDisjoint_metaCapBlock hS.disjoint_zero_one hS.disjoint_zero_two hT.1)]
  have hblock : ∀ t ∈ T, (metaCapBlock S₀ S₁ S₂ t).card = S₀.card ^ (r - w) * S₁.card ^ w := by
    intro t ht
    rw [card_metaCapBlock]
    let nz : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ t i ≠ 0
    have hnz_card : nz.card = w := hT.2.2 t ht
    have hz_card : (Finset.univ \ nz).card = r - w := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ nz), Finset.card_univ, Fintype.card_fin,
        hnz_card]
    rw [← Finset.prod_sdiff (Finset.subset_univ nz)]
    have hprod0 : ∏ i ∈ Finset.univ \ nz,
        (match t i with | 0 => S₀ | 1 => S₁ | 2 => S₂).card = S₀.card ^ (r - w) := by
      calc ∏ i ∈ Finset.univ \ nz, (match t i with | 0 => S₀ | 1 => S₁ | 2 => S₂).card
          = ∏ _i ∈ Finset.univ \ nz, S₀.card := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have h0 : t i = 0 := by
              have hmem := (Finset.mem_sdiff.mp hi).2
              simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
              exact hmem
            simp [h0]
        _ = S₀.card ^ (r - w) := by rw [Finset.prod_const, hz_card]
    have hprod1 : ∏ i ∈ nz, (match t i with | 0 => S₀ | 1 => S₁ | 2 => S₂).card =
        S₁.card ^ w := by
      calc ∏ i ∈ nz, (match t i with | 0 => S₀ | 1 => S₁ | 2 => S₂).card
          = ∏ _i ∈ nz, S₁.card := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : t i ≠ 0 := (Finset.mem_filter.mp hi).2
            match hti : t i with
            | 0 => exact absurd hti hne
            | 1 => rfl
            | 2 => exact hcard12.symm
        _ = S₁.card ^ w := by rw [Finset.prod_const, hnz_card]
    exact congrArg₂ (· * ·) hprod0 hprod1
  rw [Finset.sum_congr rfl hblock, Finset.sum_const, hT.2.1, smul_eq_mul, mul_assoc]

/-- Weight of every vector in `metaCapProduct S₀ S₁ S₂ T` when `S₀` has constant weight `w₀`,
`S₁` and `S₂` have constant weight `w₁`, and `T` has constant weight `w`. -/
theorem ternaryWeight_mem_metaCapProduct {r m w₀ w₁ w : ℕ}
    {S₀ S₁ S₂ : Finset (Fin m → Fin 3)} {T : Finset (Fin r → Fin 3)}
    (hw0 : ∀ s ∈ S₀, Finset.ternaryWeight s = w₀)
    (hw1 : ∀ s ∈ S₁, Finset.ternaryWeight s = w₁)
    (hw2 : ∀ s ∈ S₂, Finset.ternaryWeight s = w₁)
    (hTw : ∀ t ∈ T, Finset.ternaryWeight t = w)
    {x : Fin (r * m) → Fin 3} (hx : x ∈ metaCapProduct S₀ S₁ S₂ T) :
    Finset.ternaryWeight x = (r - w) * w₀ + w * w₁ := by
  rw [mem_metaCapProduct_iff] at hx
  rcases hx with ⟨t, ht, hx⟩
  rw [mem_metaCapBlock_iff] at hx
  have hwt_eq : Finset.ternaryWeight x =
      ∑ i : Fin r, Finset.ternaryWeight ((ternaryBlockEquiv r m).symm x i) := by
    simp only [Finset.ternaryWeight_def]
    have hbij : (Finset.univ.filter fun p : Fin (r * m) ↦ x p ≠ 0) =
        (Finset.univ.sigma fun i : Fin r ↦
          Finset.univ.filter fun j : Fin m ↦ (ternaryBlockEquiv r m).symm x i j ≠ 0).map
          ⟨fun ⟨i, j⟩ ↦ finProdFinEquiv (i, j), fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
            have he := finProdFinEquiv.injective h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
            rfl⟩ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma]
      constructor
      · intro hp
        refine ⟨⟨(finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2⟩, ?_, ?_⟩
        · rw [ternaryBlockEquiv_symm_apply]
          change x (finProdFinEquiv ((finProdFinEquiv.symm p).1,
            (finProdFinEquiv.symm p).2)) ≠ 0
          rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
        · exact (congrArg finProdFinEquiv Prod.mk.eta).trans
            (finProdFinEquiv.apply_symm_apply p)
      · rintro ⟨⟨i, j⟩, hij, rfl⟩
        exact hij
    rw [hbij, Finset.card_map, Finset.card_sigma]
  rw [hwt_eq]
  let nz : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ t i ≠ 0
  have hnz_card : nz.card = w := hTw t ht
  have hz_card : (Finset.univ \ nz).card = r - w := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ nz), Finset.card_univ, Fintype.card_fin,
      hnz_card]
  rw [← Finset.sum_sdiff (Finset.subset_univ nz)]
  have hsum0 : ∑ i ∈ Finset.univ \ nz,
      Finset.ternaryWeight ((ternaryBlockEquiv r m).symm x i) = (r - w) * w₀ := by
    calc ∑ i ∈ Finset.univ \ nz, Finset.ternaryWeight ((ternaryBlockEquiv r m).symm x i)
        = ∑ _i ∈ Finset.univ \ nz, w₀ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have h0 : t i = 0 := by
            have hmem := (Finset.mem_sdiff.mp hi).2
            simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
            exact hmem
          have hxi := hx i
          rw [h0] at hxi
          exact hw0 _ hxi
      _ = (r - w) * w₀ := by rw [Finset.sum_const, hz_card, smul_eq_mul]
  have hsum1 : ∑ i ∈ nz, Finset.ternaryWeight ((ternaryBlockEquiv r m).symm x i) = w * w₁ := by
    calc ∑ i ∈ nz, Finset.ternaryWeight ((ternaryBlockEquiv r m).symm x i)
        = ∑ _i ∈ nz, w₁ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : t i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hxi := hx i
          match hti : t i with
          | 0 => exact absurd hti hne
          | 1 => rw [hti] at hxi; exact hw1 _ hxi
          | 2 => rw [hti] at hxi; exact hw2 _ hxi
      _ = w * w₁ := by rw [Finset.sum_const, hnz_card, smul_eq_mul]
  exact congrArg₂ (· + ·) hsum0 hsum1

end AdmissibleProductsAndMeta

end Papers.arxiv_2209_10045
