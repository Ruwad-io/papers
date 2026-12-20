/-
# Article J — `lem:sunflower` proved (no longer an explicit hypothesis)

`CKRHalf U B` (`J_closure`, the robust sunflower lemma at `p = 1/2`, Cavalar–Kumar–Rossman after
Alweiss–Lovett–Wu–Zhang and Rao) is deduced here, for an explicit-but-unnamed absolute constant `B ≥ 1`,
from Rao's robust sunflower theorem as proved in the Lean 4 library `PaperLib`
(google-deepmind/formal-papers, Apache 2.0, ported in `MonotoneRealSat/Ext/PaperLib/`, see
`Ext/README-EXT.md`): `PaperLib.SetFamily.exists_robustSunflower_of_card_le`.

Dictionary: `PaperLib.SetFamily.IsRobustSunflower ε 𝒮` is `2 ≤ |𝒮|` and
`Pr_{W ∼ (1/2)}[∃ S ∈ 𝒮, S \ core ⊆ W] ≥ 1 − ε`; our `RobustSF ε R` asks moreover `core ∉ R` (automatic
for a uniform family with ≥ 2 members) and a strict inequality (obtained by applying `PaperLib` at `ε/2`).

Consequence: `thm_main_uncond` — `thm:main` of article J without any hypothesis.
-/
import MonotoneRealSat.J_main
import MonotoneRealSat.Ext.PaperLib.Combinatorics.SetFamily.RobustSunflower

open Finset

namespace MonotoneRealSat

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
/-- The `1/2`-biased measure is the uniform measure `unif`. -/
lemma pBiasedMeasure_half_eq (E : Set (Finset U)) [DecidablePred (· ∈ E)] :
    PaperLib.SetFamily.pBiasedMeasure (1 / 2) E = unif (univ.filter (· ∈ E)) := by
  classical
  unfold PaperLib.SetFamily.pBiasedMeasure PaperLib.SetFamily.pBiasedWeight unif
  have h : ∀ W : Finset U, (1 / 2 : ℝ) ^ W.card * (1 - 1 / 2) ^ (Fintype.card U - W.card) =
      (1 / 2) ^ Fintype.card U := by
    intro W
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add,
      Nat.add_sub_cancel' (card_le_univ W)]
  simp only [h, sum_const, nsmul_eq_mul]
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  congr 3
  exact filter_congr_decidable _ _ _

/-- `familyCore` is `inf id` for a nonempty family. -/
lemma familyCore_eq_inf {R : Finset (Finset U)} (hR : R.Nonempty) :
    PaperLib.SetFamily.familyCore R = R.inf id := by
  ext x
  rw [PaperLib.SetFamily.mem_familyCore_iff, Finset.mem_inf]
  simp [hR]

/-- **`lem:sunflower` (`CKRHalf`) is a theorem**: there is `B ≥ 1` such that `CKRHalf U B` holds for
every finite type `U`. -/
theorem ckrHalf : ∃ B : ℝ, 1 ≤ B ∧ ∀ (U : Type) [Fintype U] [DecidableEq U], CKRHalf U B := by
  obtain ⟨C, hC, hR⟩ := PaperLib.SetFamily.exists_robustSunflower_of_card_le.{0}
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max 1 (C * Real.log 2), le_max_left _ _, ?_⟩
  intro U _ _ ε hε0 hε ℓ hℓ F hF hcard
  classical
  set B := max 1 (C * Real.log 2)
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h2le : (2 : ℝ) ≤ ℓ / ε := by rw [le_div_iff₀ hε0]; linarith
  set L := Real.log (ℓ / ε) with hL
  have hLge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2le
  have hlog2 : Real.log (ℓ / (ε / 2)) = Real.log 2 + L := by
    rw [show (ℓ : ℝ) / (ε / 2) = 2 * (ℓ / ε) by field_simp, Real.log_mul (by norm_num) (by positivity)]
  have hsize : (C * Real.log ((ℓ : ℝ) / (ε / 2))) ^ ℓ ≤ (F.card : ℝ) := by
    refine le_trans (pow_le_pow_left₀ (by rw [hlog2]; exact mul_nonneg hC.le (by linarith)) ?_ ℓ) hcard
    rw [hlog2, Real.logb, ← hL]
    have hB : C * Real.log 2 ≤ B := le_max_right _ _
    have hL0 : 0 < L := lt_of_lt_of_le hl2 hLge
    rw [show 2 * B * (L / Real.log 2) = (2 * L / Real.log 2) * B by ring]
    calc C * (Real.log 2 + L) ≤ C * (2 * L) := by gcongr; linarith
      _ = (2 * L / Real.log 2) * (C * Real.log 2) := by field_simp
      _ ≤ (2 * L / Real.log 2) * B := by gcongr
  obtain ⟨R, hRF, h2, hprob⟩ :=
    hR (X := U) (ℓ := ℓ) (ε := ε / 2) (𝒮 := F) hℓ (by positivity) (by linarith)
      (fun S hS => (hF S hS).le) hsize
  have hRne : R.Nonempty := card_pos.1 (by omega)
  refine ⟨R, hRF, h2, ?_, ?_⟩
  · -- the core is not a member: all members have `ℓ` elements and contain the core
    intro hK
    have hall : ∀ S ∈ R, S = R.inf id := fun S hS =>
      (eq_of_subset_of_card_le (inf_le hS : R.inf id ≤ id S)
        (by simp only [id]; rw [hF S (hRF hS), hF _ (hRF hK)])).symm
    have : R ⊆ {R.inf id} := fun S hS => mem_singleton.2 (hall S hS)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  · unfold hitProb
    rw [familyCore_eq_inf hRne] at hprob
    have hset : {W : Finset U | ∃ S ∈ R, S \ R.inf id ⊆ W} =
        {W : Finset U | ∃ S ∈ R, S ⊆ W ∪ R.inf id} := by
      ext W
      simp only [Set.mem_ofPred_eq]
      refine exists_congr fun S => and_congr_right fun _ => ?_
      rw [union_comm]
      exact sdiff_le_iff
    rw [hset, pBiasedMeasure_half_eq] at hprob
    have : unif (univ.filter (· ∈ {W : Finset U | ∃ S ∈ R, S ⊆ W ∪ R.inf id})) =
        unif (univ.filter (fun W => ∃ S ∈ R, S ⊆ W ∪ R.inf id)) := by
      unfold unif; congr 2
    rw [this] at hprob
    linarith

set_option linter.unusedVariables false in
/-- **`thm:main` of article J, without hypothesis**: there is an absolute constant `B ≥ 1` (that of
`lem:sunflower`) such that the conclusion of `thm_main` holds (`n₀ = Nbound 30`, `C = 10240 B`,
`c = 1/(20480 B)`). -/
theorem thm_main_uncond : ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) (hn : nZero ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (hrn : (r : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) / (10240 * B * Real.logb 2 n))
    {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i ∈ I, w i = 1)
    (C : ι → List (MGate (Clause3 n))) (hC : ∀ i, IsCircuit r (C i)) (L : ℕ)
    (hL : ∀ i, (C i).length ≤ L) (j : ι → ℕ) (hj : ∀ i, j i < (C i).length) (τ : ι → ℝ)
    (hacc1 : ∀ D, numModels (toPat D) = 1 → 2 / 3 ≤ accP I w C j τ D)
    (hacc0 : ∀ D, numModels (toPat D) = 0 → accP I w C j τ D ≤ 1 / 3),
    (2 : ℝ) ^ ((n : ℝ) ^ (3 / 4 : ℝ) / (20480 * B * r * Real.logb 2 n)) ≤ L := by
  obtain ⟨B, hB, hCKR⟩ := ckrHalf
  exact ⟨B, hB, fun n hn r hr hrn _ I w hw hw1 C hC L hL j hj τ hacc1 hacc0 =>
    thm_main B hB hCKR n hn r hr hrn I w hw hw1 C hC L hL j hj τ hacc1 hacc0⟩

end MonotoneRealSat

#print axioms MonotoneRealSat.ckrHalf
#print axioms MonotoneRealSat.thm_main_uncond
