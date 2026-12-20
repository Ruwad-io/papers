-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/SetFamily/LovaszShadow.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
-- License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`; any other change is marked `-- PORT:`.
module

public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.Ring.Real

import CompleteInstances.Ext.PaperLib.Combinatorics.SetFamily.Katona
import CompleteInstances.Ext.PaperLib.Combinatorics.SetFamily.UpwardShift
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Lovász's Real-Valued Kruskal–Katona Shadow Theorem and Equality Rigidity

This module develops the real-variable binomial coefficient API on `ℝ` via `Ring.choose` and proves
Lovász's (1979) real-valued Kruskal–Katona shadow theorem (both single-step and iterated) together
with the exact Kruskal–Katona integer equality characterization on arbitrary ground types.

Specifically:
1. **Real-variable binomial coefficients**: `Ring.choose (t : ℝ) r` equals the falling product
   `(∏ i ∈ range r, (t - i)) / r.factorial`, satisfies the absorption identity
   `(r + 1) * Ring.choose t (r + 1) = (t - r) * Ring.choose t r`, vanishes at `t = r - 1`, and is
   continuous, strictly increasing, and surjective onto `[0, ∞)` on `[r - 1, ∞)` for `1 ≤ r`.
2. **Lovász's real-valued shadow theorem**: for any type `α` with `[DecidableEq α]`, `1 ≤ r`, any
   real parameter `t ≥ r`, and any `r`-uniform finite family `ℱ : Finset (Finset α)` satisfying
   `Ring.choose t r ≤ (#ℱ : ℝ)`, the lower shadow obeys `Ring.choose t (r - 1) ≤ (#(∂ ℱ) : ℝ)`, and
   more generally `Ring.choose t (r - k) ≤ (#(∂^[k] ℱ) : ℝ)` for every `k ≤ r`.
3. **Kruskal–Katona integer equality characterization**: for integers `1 ≤ r ≤ t` and an `r`-uniform
   finite family `ℱ : Finset (Finset α)` with `#ℱ = t.choose r`, equality
   `#(∂ ℱ) = t.choose (r - 1)` holds if and only if `ℱ = M.powersetCard r` for some `t`-element
   subset `M : Finset α`.

## Main declarations

- `Ring.choose_real_eq_prod`, `Ring.choose_real_sub_one_add_one`, `Ring.choose_real_self_sub_one`,
  `Ring.choose_real_nonneg_of_sub_one_le`, `Ring.choose_real_pos_of_sub_one_lt`,
  `Ring.strictMonoOn_choose_real`, `Ring.continuous_choose_real`, `Ring.exists_choose_real_eq`,
  `Ring.choose_real_eq_natCast_iff`: real-variable `Ring.choose` API.
- `Finset.choose_pred_le_card_shadow`, `Finset.choose_sub_le_card_shadow_iterate`: Lovász's
  single-step and iterated real-valued Kruskal–Katona shadow bounds.
- `Finset.shadow_powersetCard`, `Finset.exists_eq_powersetCard_of_card_shadow_eq`,
  `Finset.card_shadow_eq_choose_pred_iff_exists_eq_powersetCard`: exact shadow of full uniform
  layers and the Kruskal–Katona integer equality characterization.
- `Finset.exists_lovasz_attainment_witness_fin_four`, `Finset.exists_lovasz_sharpness_witness`:
  positive attainment and hypothesis-sharpness witnesses.
-/

@[expose] public section

open Finset Nat
open scoped FinsetFamily

namespace Ring

/-- For a real number `t` and a natural number `r`, `Ring.choose t r` equals the falling product
`(∏ i ∈ range r, (t - i)) / r.factorial`. -/
theorem choose_real_eq_prod (t : ℝ) (r : ℕ) :
    Ring.choose t r = (∏ i ∈ Finset.range r, (t - i)) / r.factorial := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose t r
  have heval : (descPochhammer ℤ r).smeval t = ∏ i ∈ Finset.range r, (t - i) := by
    rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, algebraMap_int_eq,
      ← Polynomial.eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range]
  rw [heval, nsmul_eq_mul] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr r.factorial_ne_zero), mul_comm, h]

/-- Absorption identity for real binomial coefficients:
`(r + 1) * Ring.choose t (r + 1) = (t - r) * Ring.choose t r`. -/
theorem choose_real_sub_one_add_one (t : ℝ) (r : ℕ) :
    (r + 1 : ℝ) * Ring.choose t (r + 1) = (t - r) * Ring.choose t r := by
  rw [choose_real_eq_prod, choose_real_eq_prod, Finset.prod_range_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
  field_simp

/-- At `t = r - 1` (for `1 ≤ r`), `Ring.choose ((r - 1 : ℕ) : ℝ) r = 0`. -/
theorem choose_real_self_sub_one {r : ℕ} (hr : 1 ≤ r) :
    Ring.choose ((r - 1 : ℕ) : ℝ) r = 0 := by
  rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- For `t ≥ r - 1`, `0 ≤ Ring.choose t r`. -/
theorem choose_real_nonneg_of_sub_one_le {t : ℝ} {r : ℕ} (ht : ((r - 1 : ℕ) : ℝ) ≤ t) :
    0 ≤ Ring.choose t r := by
  rw [choose_real_eq_prod]
  refine div_nonneg (Finset.prod_nonneg fun i hi ↦ ?_) (Nat.cast_nonneg _)
  have hi' : (i : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  linarith

/-- For `1 ≤ r` and `t > r - 1`, `0 < Ring.choose t r`. -/
theorem choose_real_pos_of_sub_one_lt {t : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (ht : ((r - 1 : ℕ) : ℝ) < t) : 0 < Ring.choose t r := by
  have hrpos : 0 < r := hr
  rw [choose_real_eq_prod]
  refine div_pos (Finset.prod_pos fun i hi ↦ ?_) (Nat.cast_pos.mpr (Nat.factorial_pos r))
  have hi' : (i : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := Finset.mem_range.mp hi; omega : i ≤ r - 1)
  linarith

/-- For `1 ≤ r`, `t ↦ Ring.choose t r` is strictly increasing on `[r - 1, ∞)`. -/
theorem strictMonoOn_choose_real {r : ℕ} (hr : 1 ≤ r) :
    StrictMonoOn (fun t : ℝ ↦ Ring.choose t r) (Set.Ici ((r - 1 : ℕ) : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction k with
  | zero =>
    intro a _ b _ hab
    simpa [Ring.choose_one_right] using hab
  | succ k ih =>
    intro a ha b hb hab
    dsimp only
    rw [Set.mem_Ici, Nat.add_sub_cancel] at ha hb
    have hpos_k : (0 : ℝ) < ((k + 1 : ℕ) + 1 : ℝ) := by positivity
    rw [← mul_lt_mul_iff_right₀ hpos_k, choose_real_sub_one_add_one a (k + 1),
      choose_real_sub_one_add_one b (k + 1)]
    have ha_sub : ((k + 1 - 1 : ℕ) : ℝ) ≤ a := by
      have : ((k + 1 - 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      exact this.trans ha
    have hb_sub : ((k + 1 - 1 : ℕ) : ℝ) < b := lt_of_le_of_lt ha_sub hab
    have hb_mem : b ∈ Set.Ici ((k + 1 - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr hb_sub.le
    have ha_mem : a ∈ Set.Ici ((k + 1 - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr ha_sub
    have hch_lt : Ring.choose a (k + 1) < Ring.choose b (k + 1) := ih ha_mem hb_mem hab
    have hch_b_pos : 0 < Ring.choose b (k + 1) :=
      choose_real_pos_of_sub_one_lt (Nat.le_add_left 1 k) hb_sub
    have ha_nonneg : 0 ≤ a - ((k + 1 : ℕ) : ℝ) := sub_nonneg.mpr ha
    calc (a - ↑(k + 1)) * Ring.choose a (k + 1)
        ≤ (a - ↑(k + 1)) * Ring.choose b (k + 1) :=
          mul_le_mul_of_nonneg_left hch_lt.le ha_nonneg
      _ < (b - ↑(k + 1)) * Ring.choose b (k + 1) :=
          mul_lt_mul_of_pos_right (sub_lt_sub_right hab _) hch_b_pos

/-- Continuity of the polynomial function `t ↦ Ring.choose t r` on `ℝ`. -/
theorem continuous_choose_real (r : ℕ) : Continuous (fun t : ℝ ↦ Ring.choose t r) := by
  simp_rw [choose_real_eq_prod]
  fun_prop

/-- Every `y ≥ 0` is attained by `t ↦ Ring.choose t r` at some `t ≥ r - 1` when `1 ≤ r`. -/
theorem exists_choose_real_eq {r : ℕ} (hr : 1 ≤ r) {y : ℝ} (hy : 0 ≤ y) :
    ∃ t : ℝ, ((r - 1 : ℕ) : ℝ) ≤ t ∧ Ring.choose t r = y := by
  let a : ℝ := ((r - 1 : ℕ) : ℝ)
  let B : ℝ := a + r.factorial * (y + 1)
  have haB : a ≤ B := by
    have : 0 ≤ (r.factorial : ℝ) * (y + 1) := by positivity
    linarith
  have hB_ge : y ≤ Ring.choose B r := by
    rw [choose_real_eq_prod]
    have hprod : (r.factorial * (y + 1)) ^ r ≤ ∏ i ∈ Finset.range r, (B - i) := by
      calc (r.factorial * (y + 1)) ^ r
          = ∏ _ ∈ Finset.range r, (r.factorial * (y + 1)) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range r, (B - i) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
            have hi' : (i : ℝ) ≤ a := by
              dsimp only [a]
              exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
            dsimp only [B]
            linarith
    have h1 : 1 ≤ (r.factorial : ℝ) * (y + 1) := by
      have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
      nlinarith
    have hpow : (r.factorial : ℝ) * (y + 1) ≤ ((r.factorial : ℝ) * (y + 1)) ^ r :=
      le_self_pow₀ h1 (by omega)
    have hdiv : y + 1 ≤ (∏ i ∈ Finset.range r, (B - i)) / r.factorial := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr r.factorial_pos), mul_comm]
      exact hpow.trans hprod
    linarith
  have hy_mem : y ∈ Set.Icc (Ring.choose a r) (Ring.choose B r) := by
    rw [Set.mem_Icc, choose_real_self_sub_one hr]
    exact ⟨hy, hB_ge⟩
  obtain ⟨t, htIcc, hty⟩ :=
    intermediate_value_Icc haB (continuous_choose_real r).continuousOn hy_mem
  exact ⟨t, htIcc.1, hty⟩

/-- On `[r - 1, ∞)` with `1 ≤ r ≤ t`, `Ring.choose s r = (t.choose r : ℝ)` iff `s = t`. -/
theorem choose_real_eq_natCast_iff {r t : ℕ} {s : ℝ} (hr : 1 ≤ r) (hrt : r ≤ t)
    (hs : ((r - 1 : ℕ) : ℝ) ≤ s) :
    Ring.choose s r = (t.choose r : ℝ) ↔ s = (t : ℝ) := by
  rw [← Ring.choose_natCast]
  have ht_le : ((r - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Nat.sub_le r 1).trans hrt
  exact (strictMonoOn_choose_real hr).injOn.eq_iff (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr ht_le)

end Ring

namespace Finset

section LovaszShadow

private lemma card_powersetCard_sub_one_le_card_shadow {α : Type*} [DecidableEq α] {r : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (r + 1)) (hne : ℱ.Nonempty) :
    r + 1 ≤ #(∂ ℱ) := by
  obtain ⟨A, hA⟩ := hne
  have hsub : A.powersetCard r ⊆ ∂ ℱ := by
    intro B hB
    rw [mem_powersetCard] at hB
    refine mem_shadow_iff_exists_mem_card_add_one.mpr ⟨A, hA, hB.1, ?_⟩
    rw [hℱ hA, hB.2]
  calc r + 1 = (r + 1).choose r := (Nat.choose_succ_self_right r).symm
    _ = #(A.powersetCard r) := by rw [card_powersetCard, hℱ hA]
    _ ≤ #(∂ ℱ) := card_le_card hsub

private def finZeroMemTrace {n : ℕ} (ℒ : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  univ.filter fun B ↦ insert 0 (B.map (Fin.succEmb n)) ∈ ℒ

private def finZeroNotMemTrace {n : ℕ} (ℒ : Finset (Finset (Fin (n + 1)))) :
    Finset (Finset (Fin n)) :=
  univ.filter fun B ↦ B.map (Fin.succEmb n) ∈ ℒ

private lemma zero_notMem_map_succEmb {n : ℕ} (B : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∉ B.map (Fin.succEmb n) := fun hz ↦ by
  obtain ⟨y, -, hy⟩ := mem_map.mp hz
  exact (Fin.succ_ne_zero y) hy

private lemma exists_map_succEmb_eq {n : ℕ} {A : Finset (Fin (n + 1))}
    (hzA : (0 : Fin (n + 1)) ∉ A) :
    ∃ B : Finset (Fin n), B.map (Fin.succEmb n) = A := by
  refine ⟨univ.filter (fun i : Fin n ↦ Fin.succEmb n i ∈ A), ?_⟩
  ext y; rw [mem_map]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ (mem_filter.mp hi).2, fun hy ↦ ?_⟩
  have hy0 : y ≠ 0 := fun h ↦ hzA (h ▸ hy)
  exact ⟨y.pred hy0, mem_filter.mpr ⟨mem_univ _, by simpa [Fin.succ_pred] using hy⟩,
    Fin.succ_pred y hy0⟩

private lemma finZeroTrace_props {n k : ℕ} {ℒ : Finset (Finset (Fin (n + 1)))}
    (hℒcomp : ∀ i j : Fin (n + 1), i < j → coordShift i j ℒ = ℒ)
    (hℒsz : (ℒ : Set (Finset (Fin (n + 1)))).Sized (k + 2)) :
    #ℒ = #(finZeroMemTrace ℒ) + #(finZeroNotMemTrace ℒ) ∧
    (finZeroMemTrace ℒ : Set (Finset (Fin n))).Sized (k + 1) ∧
    (finZeroNotMemTrace ℒ : Set (Finset (Fin n))).Sized (k + 2) ∧
    ∂ (finZeroNotMemTrace ℒ) ⊆ finZeroMemTrace ℒ ∧
    #(finZeroMemTrace ℒ) + #(∂ (finZeroMemTrace ℒ)) ≤ #(∂ ℒ) := by
  let z : Fin (n + 1) := 0
  let f : Fin n ↪ Fin (n + 1) := Fin.succEmb n
  have hcard₁ : #(finZeroMemTrace ℒ) = #{A ∈ ℒ | z ∈ A} := by
    refine card_nbij (fun B ↦ insert z (B.map f)) (fun B hB ↦ ?_) ?_ ?_
    · exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_coe.mp hB)).2, mem_insert_self z _⟩)
    · intro B₁ _ B₂ _ heq
      have heq' := congrArg (fun S : Finset (Fin (n + 1)) ↦ S.erase z) heq
      rw [erase_insert (zero_notMem_map_succEmb B₁),
        erase_insert (zero_notMem_map_succEmb B₂)] at heq'
      exact map_injective f heq'
    · intro A hA
      obtain ⟨hAℒ, hzA⟩ := mem_filter.mp (mem_coe.mp hA)
      obtain ⟨B, hBeq⟩ := exists_map_succEmb_eq (notMem_erase z A)
      have hins : insert z (B.map f) = A := by rw [hBeq, insert_erase hzA]
      exact ⟨B, mem_coe.mpr (mem_filter.mpr ⟨mem_univ B, hins ▸ hAℒ⟩), hins⟩
  have hcard₀ : #(finZeroNotMemTrace ℒ) = #{A ∈ ℒ | z ∉ A} := by
    refine card_nbij (fun B ↦ B.map f) (fun B hB ↦ ?_) (fun _ _ _ _ h ↦ map_injective f h) ?_
    · exact mem_coe.mpr (mem_filter.mpr
        ⟨(mem_filter.mp (mem_coe.mp hB)).2, zero_notMem_map_succEmb B⟩)
    · intro A hA
      obtain ⟨hAℒ, hzA⟩ := mem_filter.mp (mem_coe.mp hA)
      obtain ⟨B, rfl⟩ := exists_map_succEmb_eq hzA
      exact ⟨B, mem_coe.mpr (mem_filter.mpr ⟨mem_univ B, hAℒ⟩), rfl⟩
  refine ⟨by rw [hcard₁, hcard₀, card_filter_add_card_filter_not], ?_, ?_, ?_, ?_⟩
  · intro B hB
    have hc := hℒsz (mem_filter.mp (mem_coe.mp hB)).2
    rw [card_insert_of_notMem (zero_notMem_map_succEmb B), card_map] at hc; omega
  · intro B hB
    rw [← card_map f]; exact hℒsz (mem_filter.mp (mem_coe.mp hB)).2
  · intro C hC
    obtain ⟨B, hB, x, hxB, rfl⟩ := mem_shadow_iff.mp hC
    have hBℒ : B.map f ∈ ℒ := (mem_filter.mp hB).2
    have hsh : B.map f ∈ coordShift z (f x) ℒ := (hℒcomp z (f x) (Fin.succ_pos x)).symm ▸ hBℒ
    have hins_mem : insert z ((B.map f).erase (f x)) ∈ ℒ := by
      rcases mem_coordShift.mp hsh with ⟨_, himp⟩ | ⟨hnot, _⟩
      · exact himp (zero_notMem_map_succEmb B) (mem_map.mpr ⟨x, hxB, rfl⟩)
      · exact (hnot hBℒ).elim
    rw [← map_erase] at hins_mem
    exact mem_filter.mpr ⟨mem_univ _, hins_mem⟩
  · let 𝒮₀ : Finset (Finset (Fin (n + 1))) := (finZeroMemTrace ℒ).image (fun B ↦ B.map f)
    let 𝒮₁ : Finset (Finset (Fin (n + 1))) :=
      (∂ (finZeroMemTrace ℒ)).image (fun C ↦ insert z (C.map f))
    have h𝒮₀_sub : 𝒮₀ ⊆ ∂ ℒ := by
      intro T hT; obtain ⟨B, hB, rfl⟩ := mem_image.mp hT
      have her := erase_mem_shadow (mem_filter.mp hB).2 (mem_insert_self z (B.map f))
      rwa [erase_insert (zero_notMem_map_succEmb B)] at her
    have h𝒮₁_sub : 𝒮₁ ⊆ ∂ ℒ := by
      intro T hT; obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
      obtain ⟨B, hB, x, hxB, rfl⟩ := mem_shadow_iff.mp hC
      have her := erase_mem_shadow (mem_filter.mp hB).2
        (mem_insert_of_mem (mem_map.mpr ⟨x, hxB, rfl⟩))
      have heq_er : (insert z (B.map f)).erase (f x) = insert z ((B.erase x).map f) := by
        rw [map_erase]
        exact erase_insert_of_ne (show z ≠ f x from (Fin.succ_ne_zero x).symm)
      rwa [heq_er] at her
    have hdisj : Disjoint 𝒮₀ 𝒮₁ := by
      rw [disjoint_left]; intro T hT₀ hT₁
      obtain ⟨B, -, rfl⟩ := mem_image.mp hT₀; obtain ⟨C, -, heq⟩ := mem_image.mp hT₁
      exact zero_notMem_map_succEmb B (heq ▸ mem_insert_self z (C.map f))
    have hcard_𝒮₀ : #𝒮₀ = #(finZeroMemTrace ℒ) :=
      card_image_of_injective _ fun _ _ h ↦ map_injective f h
    have hcard_𝒮₁ : #𝒮₁ = #(∂ (finZeroMemTrace ℒ)) := by
      refine card_image_of_injective _ fun C₁ C₂ h ↦ ?_
      have h' := congrArg (fun S : Finset (Fin (n + 1)) ↦ S.erase z) h
      rw [erase_insert (zero_notMem_map_succEmb C₁),
        erase_insert (zero_notMem_map_succEmb C₂)] at h'
      exact map_injective f h'
    calc #(finZeroMemTrace ℒ) + #(∂ (finZeroMemTrace ℒ))
        = #𝒮₀ + #𝒮₁ := by rw [hcard_𝒮₀, hcard_𝒮₁]
      _ = #(𝒮₀ ∪ 𝒮₁) := (card_union_of_disjoint hdisj).symm
      _ ≤ #(∂ ℒ) := card_le_card (union_subset h𝒮₀_sub h𝒮₁_sub)

private lemma choose_pred_le_card_shadow_fin :
    ∀ (n : ℕ) {r : ℕ}, 1 ≤ r → ∀ {t : ℝ}, (r : ℝ) ≤ t →
      ∀ {ℱ : Finset (Finset (Fin n))}, (ℱ : Set (Finset (Fin n))).Sized r →
        Ring.choose t r ≤ (#ℱ : ℝ) → Ring.choose t (r - 1) ≤ (#(∂ ℱ) : ℝ)
  | 0, r, hr, t, ht, ℱ, hℱ, hcard => by
    have hpos : 0 < Ring.choose t r := by
      refine Ring.choose_real_pos_of_sub_one_lt hr ?_
      have hsub : ((r - 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : r - 1 < r)
      exact hsub.trans_le ht
    obtain ⟨A, hA⟩ := card_pos.mp (by exact_mod_cast hpos.trans_le hcard)
    have hA0 : #A = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem fun x ↦ Fin.elim0 x)
    have hr0 : r = 0 := (hℱ hA).symm.trans hA0
    omega
  | n + 1, r, hr, t, ht, ℱ, hℱ, hcard => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    clear hr
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, Ring.choose_zero_right]
      rw [Nat.zero_add, Nat.cast_one] at ht
      rw [Nat.zero_add, Ring.choose_one_right] at hcard
      obtain ⟨A, hA⟩ := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < (#ℱ : ℝ)))
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hℱ hA]; omega)
      exact_mod_cast card_pos.mpr ⟨A.erase x, erase_mem_shadow hA hx⟩
    | succ k =>
      obtain ⟨ℒ, hℒcomp, hℒcard, hℒsz, -, hℒshad⟩ :=
        exists_leftCompressed_card_shadow_iterate_le 1 ℱ
      rw [Function.iterate_one] at hℒshad
      obtain ⟨hsplit, hℱ₁_sz, hℱ₀_sz, hshad₀_sub, hshad_ℒ⟩ :=
        finZeroTrace_props hℒcomp (hℒsz (k + 2) hℱ)
      let ℱ₁ := finZeroMemTrace ℒ
      let ℱ₀ := finZeroNotMemTrace ℒ
      have hcard_split : #ℱ = #ℱ₁ + #ℱ₀ := hℒcard.symm.trans hsplit
      have hshad_ge : #ℱ₁ + #(∂ ℱ₁) ≤ #(∂ ℱ) := hshad_ℒ.trans hℒshad
      have ht1 : ((k + 1 : ℕ) : ℝ) ≤ t - 1 := by push_cast at ht ⊢; linarith
      have hpascal1 : Ring.choose t (k + 2) =
          Ring.choose (t - 1) (k + 1) + Ring.choose (t - 1) (k + 2) := by
        have hp := Ring.choose_succ_succ (t - 1) (k + 1); rwa [sub_add_cancel] at hp
      have hpascal0 : Ring.choose t (k + 1) =
          Ring.choose (t - 1) k + Ring.choose (t - 1) (k + 1) := by
        have hp := Ring.choose_succ_succ (t - 1) k; rwa [sub_add_cancel] at hp
      by_cases hcase : Ring.choose (t - 1) (k + 1) ≤ (#ℱ₁ : ℝ)
      · have ih₁ := choose_pred_le_card_shadow_fin n (Nat.le_add_left 1 k) ht1 hℱ₁_sz hcase
        rw [Nat.add_sub_cancel] at ih₁
        have hshad_real : (#ℱ₁ : ℝ) + (#(∂ ℱ₁) : ℝ) ≤ (#(∂ ℱ) : ℝ) := by exact_mod_cast hshad_ge
        rw [Nat.add_sub_cancel, hpascal0]
        linarith
      · push Not at hcase
        have hℱ₀_gt : Ring.choose (t - 1) (k + 2) < (#ℱ₀ : ℝ) := by
          have hcs : (#ℱ : ℝ) = (#ℱ₁ : ℝ) + (#ℱ₀ : ℝ) := by exact_mod_cast hcard_split
          linarith
        have hch_nonneg : 0 ≤ Ring.choose (t - 1) (k + 2) :=
          Ring.choose_real_nonneg_of_sub_one_le (by simpa using ht1)
        have hℱ₀_ne : ℱ₀.Nonempty :=
          card_pos.mp (by exact_mod_cast (lt_of_le_of_lt hch_nonneg hℱ₀_gt))
        have hℱ₁_ge : k + 2 ≤ #ℱ₁ :=
          (card_powersetCard_sub_one_le_card_shadow hℱ₀_sz hℱ₀_ne).trans (card_le_card hshad₀_sub)
        have ht2 : ((k + 2 : ℕ) : ℝ) ≤ t - 1 := by
          by_contra! hlt
          have hmono := Ring.strictMonoOn_choose_real (r := k + 1) (Nat.le_add_left 1 k)
          have hmem_l : t - 1 ∈ Set.Ici ((k + 1 - 1 : ℕ) : ℝ) := by
            rw [Set.mem_Ici]
            have : ((k + 1 - 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
            exact this.trans ht1
          have hmem_r : ((k + 2 : ℕ) : ℝ) ∈ Set.Ici ((k + 1 - 1 : ℕ) : ℝ) := by
            rw [Set.mem_Ici]; exact_mod_cast (by omega : k + 1 - 1 ≤ k + 2)
          have hlt_ch : Ring.choose (t - 1) (k + 1) < Ring.choose ((k + 2 : ℕ) : ℝ) (k + 1) :=
            hmono hmem_l hmem_r hlt
          rw [Ring.choose_natCast, Nat.choose_succ_self_right (k + 1)] at hlt_ch
          have hℱ₁_real : ((k + 1 + 1 : ℕ) : ℝ) ≤ (#ℱ₁ : ℝ) := by exact_mod_cast hℱ₁_ge
          linarith
        have ih₀ := choose_pred_le_card_shadow_fin n (by omega : 1 ≤ k + 2) ht2 hℱ₀_sz hℱ₀_gt.le
        rw [show k + 2 - 1 = k + 1 by omega] at ih₀
        have hℱ₁_ge_ch : Ring.choose (t - 1) (k + 1) ≤ (#ℱ₁ : ℝ) :=
          ih₀.trans (by exact_mod_cast card_le_card hshad₀_sub)
        linarith

private lemma exists_fin_rep_of_sized {α : Type*} [DecidableEq α] {r : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized r) :
    ∃ (n : ℕ) (emb : Fin n ↪ α) (ℱ' : Finset (Finset (Fin n))),
      (ℱ' : Set (Finset (Fin n))).Sized r ∧ #ℱ' = #ℱ ∧ #(∂ ℱ') = #(∂ ℱ) ∧
      ℱ'.image (fun T ↦ T.map emb) = ℱ := by
  let U : Finset α := ℱ.sup id
  have hsubU : ∀ ⦃A : Finset α⦄, A ∈ ℱ → A ⊆ U := fun A hA ↦ le_sup (f := id) hA
  let e : {x // x ∈ U} ≃ Fin #U := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let emb : Fin #U ↪ α := ⟨fun i ↦ (e.symm i).1, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
  let toFin (S : Finset α) : Finset (Fin #U) := univ.filter fun i : Fin #U ↦ emb i ∈ S
  have hmap_toFin {S : Finset α} (hSU : S ⊆ U) : (toFin S).map emb = S := by
    ext a; rw [mem_map]
    refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ (mem_filter.mp hi).2, fun ha ↦ ?_⟩
    have hemb : emb (e ⟨a, hSU ha⟩) = a := by change (e.symm (e ⟨a, hSU ha⟩)).1 = a; simp
    exact ⟨e ⟨a, hSU ha⟩, mem_filter.mpr ⟨mem_univ _, hemb.symm ▸ ha⟩, hemb⟩
  have htoFin_inj : Set.InjOn toFin (ℱ : Set (Finset α)) := fun A hA B hB hab ↦ by
    rw [← hmap_toFin (hsubU (mem_coe.mp hA)), ← hmap_toFin (hsubU (mem_coe.mp hB)), hab]
  let ℱ' : Finset (Finset (Fin #U)) := ℱ.image toFin
  refine ⟨#U, emb, ℱ', ?_, card_image_of_injOn htoFin_inj, ?_, ?_⟩
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    rw [← card_map emb, hmap_toFin (hsubU hA)]; exact hℱ hA
  · have hshad_eq : (∂ ℱ').image (fun T ↦ T.map emb) = ∂ ℱ := by
      ext S; rw [mem_image, mem_shadow_iff]
      constructor
      · rintro ⟨T, hT, rfl⟩
        obtain ⟨A', hA', i, hi, rfl⟩ := mem_shadow_iff.mp hT
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
        exact ⟨A, hA, emb i, (mem_filter.mp hi).2, by rw [map_erase, hmap_toFin (hsubU hA)]⟩
      · rintro ⟨A, hA, a, haA, rfl⟩
        have haU : a ∈ U := hsubU hA haA
        have hemb : emb (e ⟨a, haU⟩) = a := by change (e.symm (e ⟨a, haU⟩)).1 = a; simp
        have hi : e ⟨a, haU⟩ ∈ toFin A := mem_filter.mpr ⟨mem_univ _, hemb.symm ▸ haA⟩
        exact ⟨(toFin A).erase (e ⟨a, haU⟩), erase_mem_shadow (mem_image_of_mem toFin hA) hi,
          by rw [map_erase, hmap_toFin (hsubU hA), hemb]⟩
    rw [← hshad_eq, card_image_of_injective _ fun _ _ h ↦ map_injective emb h]
  · ext A; rw [mem_image]
    refine ⟨fun ⟨A', hA', hmap⟩ ↦ ?_,
      fun hA ↦ ⟨toFin A, mem_image_of_mem _ hA, hmap_toFin (hsubU hA)⟩⟩
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA'
    rwa [← hmap, hmap_toFin (hsubU hB)]

/-- **Lovász's Real-Valued Kruskal–Katona Shadow Theorem**: for any type `α` with `[DecidableEq α]`,
`1 ≤ r`, any real number `t ≥ r`, and any `r`-uniform finite family `ℱ : Finset (Finset α)` with
`Ring.choose t r ≤ (#ℱ : ℝ)`, the lower shadow satisfies `Ring.choose t (r - 1) ≤ (#(∂ ℱ) : ℝ)`. -/
theorem choose_pred_le_card_shadow {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r) {t : ℝ}
    (ht : (r : ℝ) ≤ t) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized r)
    (hcard : Ring.choose t r ≤ (#ℱ : ℝ)) :
    Ring.choose t (r - 1) ≤ (#(∂ ℱ) : ℝ) := by
  obtain ⟨n, -, ℱ', hℱ'_sz, hℱ'_card, hshad_card, -⟩ := exists_fin_rep_of_sized hℱ
  have hres := choose_pred_le_card_shadow_fin n hr ht hℱ'_sz (hℱ'_card.symm ▸ hcard)
  rwa [hshad_card] at hres

/-- **Iterated Lovász Real-Valued Shadow Theorem**: for any type `α` with `[DecidableEq α]`,
`k ≤ r`, any real number `t ≥ r`, and any `r`-uniform finite family `ℱ : Finset (Finset α)` with
`Ring.choose t r ≤ (#ℱ : ℝ)`, the `k`-th iterated shadow satisfies
`Ring.choose t (r - k) ≤ (#(∂^[k] ℱ) : ℝ)`. -/
theorem choose_sub_le_card_shadow_iterate {α : Type*} [DecidableEq α] {r k : ℕ} (hkr : k ≤ r)
    {t : ℝ} (ht : (r : ℝ) ≤ t) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized r)
    (hcard : Ring.choose t r ≤ (#ℱ : ℝ)) :
    Ring.choose t (r - k) ≤ (#(∂^[k] ℱ) : ℝ) := by
  induction k with
  | zero => simpa using hcard
  | succ k ih =>
    have hk_le : k ≤ r := Nat.le_of_succ_le hkr
    have ih' := ih hk_le
    have hrk_pos : 1 ≤ r - k := by omega
    have htrk : ((r - k : ℕ) : ℝ) ≤ t :=
      (by exact_mod_cast Nat.sub_le r k : ((r - k : ℕ) : ℝ) ≤ (r : ℝ)).trans ht
    have hstep := choose_pred_le_card_shadow hrk_pos htrk (hℱ.shadow_iterate (k := k)) ih'
    rw [← Function.iterate_succ_apply' shadow k ℱ, show r - k - 1 = r - (k + 1) by omega] at hstep
    exact hstep

end LovaszShadow

section LovaszEquality

/-- For `1 ≤ r ≤ #M`, the lower shadow of the full `r`-uniform layer `M.powersetCard r` is
`M.powersetCard (r - 1)`. -/
theorem shadow_powersetCard {α : Type*} [DecidableEq α] {M : Finset α} {r : ℕ} (hr : 1 ≤ r)
    (hrM : r ≤ #M) :
    ∂ (M.powersetCard r) = M.powersetCard (r - 1) := by
  ext B
  rw [mem_shadow_iff_insert_mem, mem_powersetCard]
  constructor
  · rintro ⟨a, haB, hins⟩
    rw [mem_powersetCard] at hins
    refine ⟨(subset_insert a B).trans hins.1, ?_⟩
    have hc := hins.2
    rw [card_insert_of_notMem haB] at hc
    omega
  · rintro ⟨hBM, hcardB⟩
    have hlt : #B < #M := by omega
    obtain ⟨a, haM, haB⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨a, haB, mem_powersetCard.mpr ⟨insert_subset haM hBM, ?_⟩⟩
    rw [card_insert_of_notMem haB, hcardB]
    omega

private lemma exists_eq_powersetCard_of_coordShift_eq {α : Type*} [DecidableEq α] {r : ℕ}
    (hr : 1 ≤ r) {i j : α} {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized r)
    {M : Finset α} (hrM : r ≤ #M) (hshift : coordShift i j 𝒜 = M.powersetCard r)
    (hshad : #(∂ 𝒜) = (#M).choose (r - 1)) :
    ∃ M' : Finset α, #M' = #M ∧ 𝒜 = M'.powersetCard r := by
  by_cases hij : i = j
  · subst hij
    have hid : coordShift i i 𝒜 = 𝒜 := by ext A; simp
    exact ⟨M, rfl, hid.symm.trans hshift⟩
  have hshad_sh_sub : ∂ (coordShift i j 𝒜) ⊆ coordShift i j (∂ 𝒜) :=
    shadow_coordShift_subset i j 𝒜
  have hcard_shad_sh : #(∂ (coordShift i j 𝒜)) = #(coordShift i j (∂ 𝒜)) := by
    rw [hshift, shadow_powersetCard hr hrM, card_powersetCard, card_coordShift, hshad]
  have hshad_eq : coordShift i j (∂ 𝒜) = M.powersetCard (r - 1) := by
    rw [← shadow_powersetCard hr hrM, ← hshift]
    exact (eq_of_subset_of_card_le hshad_sh_sub hcard_shad_sh.ge).symm
  have hmem_sh_of_notMem {A : Finset α} (hA : A ∈ 𝒜) (hA_not : A ∉ coordShift i j 𝒜) :
      i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∈ coordShift i j 𝒜 := by
    have hcond : i ∉ A ∧ j ∈ A := by
      by_contra hnot
      exact hA_not (mem_coordShift.mpr (Or.inl ⟨hA, fun hiA hjA ↦ (hnot ⟨hiA, hjA⟩).elim⟩))
    refine ⟨hcond.1, hcond.2, mem_coordShift.mpr (Or.inr ⟨?_, mem_insert_self _ _, ?_, ?_⟩)⟩
    · intro hins_A
      exact hA_not (mem_coordShift.mpr (Or.inl ⟨hA, fun _ _ ↦ hins_A⟩))
    · exact fun hj_in ↦ (mem_insert.mp hj_in).elim (fun hji ↦ hij hji.symm) (notMem_erase j A)
    · rwa [erase_insert (mt mem_of_mem_erase hcond.1), insert_erase hcond.2]
  by_cases hiM : i ∈ M
  · by_cases hjM : j ∈ M
    · refine ⟨M, rfl, eq_of_subset_of_card_le (fun A hA ↦ ?_) ?_⟩
      · rw [mem_powersetCard]
        refine ⟨fun x hxA ↦ ?_, h𝒜 hA⟩
        by_cases hA_sh : A ∈ coordShift i j 𝒜
        · rw [hshift, mem_powersetCard] at hA_sh
          exact hA_sh.1 hxA
        · obtain ⟨_, _, hins_sh⟩ := hmem_sh_of_notMem hA hA_sh
          rw [hshift, mem_powersetCard] at hins_sh
          by_cases hxj : x = j
          · exact hxj ▸ hjM
          · exact hins_sh.1 (mem_insert_of_mem (mem_erase.mpr ⟨hxj, hxA⟩))
      · rw [← card_coordShift i j 𝒜, hshift]
    · by_cases hex_j : ∃ A ∈ 𝒜, j ∈ A
      · have hno_both : ¬ (∃ A₁ ∈ 𝒜, i ∈ A₁) := by
          rintro ⟨A₁, hA₁, hiA₁⟩
          have hsub_i {A : Finset α} (hA : A ∈ 𝒜) (hiA : i ∈ A) : A.erase i ⊆ M.erase i := by
            have hA_sh : A ∈ coordShift i j 𝒜 :=
              mem_coordShift.mpr (Or.inl ⟨hA, fun hi_not _ ↦ (hi_not hiA).elim⟩)
            rw [hshift, mem_powersetCard] at hA_sh
            exact fun x hx ↦ mem_erase.mpr ⟨ne_of_mem_erase hx, hA_sh.1 (mem_of_mem_erase hx)⟩
          have hsub_j {A : Finset α} (hA : A ∈ 𝒜) (hjA : j ∈ A) :
              i ∉ A ∧ A ∉ coordShift i j 𝒜 ∧ A.erase j ⊆ M.erase i := by
            have hnot_sh : A ∉ coordShift i j 𝒜 := fun hm ↦
              hjM ((mem_powersetCard.mp (hshift ▸ hm)).1 hjA)
            obtain ⟨hiA, -, hins_sh⟩ := hmem_sh_of_notMem hA hnot_sh
            rw [hshift, mem_powersetCard] at hins_sh
            refine ⟨hiA, hnot_sh, fun x hx ↦ mem_erase.mpr ⟨?_, hins_sh.1 (mem_insert_of_mem hx)⟩⟩
            exact fun hxi ↦ hiA (hxi ▸ mem_of_mem_erase hx)
          obtain ⟨A₀, hA₀, hjA₀⟩ := hex_j
          let ℱ_i : Finset (Finset α) := (M.erase i).powersetCard (r - 1) |>.filter
            fun C ↦ insert i C ∈ 𝒜
          let ℱ_j : Finset (Finset α) := (M.erase i).powersetCard (r - 1) |>.filter
            fun C ↦ insert j C ∈ 𝒜
          have hdisj_ij : Disjoint ℱ_i ℱ_j := by
            rw [disjoint_left]; intro C hCi hCj
            have hiC : insert i C ∈ 𝒜 := (mem_filter.mp hCi).2
            have hjC : insert j C ∈ 𝒜 := (mem_filter.mp hCj).2
            have hCj_er : j ∉ C := fun hm ↦ hjM ((mem_erase.mp ((mem_powersetCard.mp
              (mem_filter.mp hCj).1).1 hm)).2)
            obtain ⟨hi_not, hnot_sh, -⟩ := hsub_j hjC (mem_insert_self j C)
            refine hnot_sh (mem_coordShift.mpr (Or.inl ⟨hjC, fun _ _ ↦ ?_⟩))
            rwa [erase_insert hCj_er]
          have hunion_ij : ℱ_i ∪ ℱ_j = (M.erase i).powersetCard (r - 1) := by
            ext C; rw [mem_union, mem_filter, mem_filter]
            refine ⟨fun h ↦ h.elim And.left And.left, fun hC ↦ ?_⟩
            have hiC_not : i ∉ C := fun hm ↦ notMem_erase i M ((mem_powersetCard.mp hC).1 hm)
            have hins_M : insert i C ∈ M.powersetCard r := by
              rw [mem_powersetCard]
              refine ⟨insert_subset hiM ((mem_powersetCard.mp hC).1.trans (erase_subset _ _)), ?_⟩
              rw [card_insert_of_notMem hiC_not, (mem_powersetCard.mp hC).2]; omega
            rw [← hshift, mem_coordShift] at hins_M
            rcases hins_M with ⟨hins_𝒜, _⟩ | ⟨_, _, _, horig⟩
            · exact Or.inl ⟨hC, hins_𝒜⟩
            · rw [erase_insert hiC_not] at horig
              exact Or.inr ⟨hC, horig⟩
          have hC₁_mem : A₁.erase i ∈ ℱ_i := by
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub_i hA₁ hiA₁, ?_⟩, ?_⟩
            · rw [card_erase_of_mem hiA₁, h𝒜 hA₁]
            · rwa [insert_erase hiA₁]
          have hC₀_mem : A₀.erase j ∈ ℱ_j := by
            obtain ⟨_, _, her₀⟩ := hsub_j hA₀ hjA₀
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨her₀, ?_⟩, ?_⟩
            · rw [card_erase_of_mem hjA₀, h𝒜 hA₀]
            · rwa [insert_erase hjA₀]
          have hex_swap : ∃ C₁ ∈ ℱ_i, ∃ C₀ ∈ ℱ_j, #(C₀ \ C₁) = 1 := by
            suffices hwalk : ∀ (d : ℕ) {C₁ C₀ : Finset α}, C₁ ∈ ℱ_i →
                C₀ ∈ (M.erase i).powersetCard (r - 1) → C₀ ∉ ℱ_i → #(C₀ \ C₁) = d →
                ∃ D₁ ∈ ℱ_i, ∃ D₀ ∈ ℱ_j, #(D₀ \ D₁) = 1 by
              exact hwalk #(A₀.erase j \ A₁.erase i) hC₁_mem (mem_filter.mp hC₀_mem).1
                (disjoint_right.mp hdisj_ij hC₀_mem) rfl
            intro d; induction d with
            | zero =>
              intro C₁ C₀ hC₁ hC₀ hnot hd
              have hsub : C₀ ⊆ C₁ := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hd)
              have hcard_eq : #C₀ = #C₁ :=
                (mem_powersetCard.mp hC₀).2.trans (mem_powersetCard.mp (mem_filter.mp hC₁).1).2.symm
              exact (hnot (eq_of_subset_of_card_le hsub hcard_eq.ge ▸ hC₁)).elim
            | succ d ih_d =>
              intro C₁ C₀ hC₁ hC₀ hnot hd
              rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
              · have hC₀_j : C₀ ∈ ℱ_j :=
                  (mem_union.mp (hunion_ij.symm ▸ hC₀)).resolve_left hnot
                exact ⟨C₁, hC₁, C₀, hC₀_j, hd⟩
              · obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(C₀ \ C₁))
                have hcC₁ : #C₁ = r - 1 := (mem_powersetCard.mp (mem_filter.mp hC₁).1).2
                have hcC₀ : #C₀ = r - 1 := (mem_powersetCard.mp hC₀).2
                have hsd_symm : #(C₁ \ C₀) = d + 1 := by
                  have h1 := card_sdiff_add_card_inter C₁ C₀
                  have h2 := card_sdiff_add_card_inter C₀ C₁
                  rw [inter_comm] at h1; omega
                obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(C₁ \ C₀))
                let C' : Finset α := insert y (C₁.erase x)
                have hxC₁ : x ∈ C₁ := (mem_sdiff.mp hx).1
                have hx_not_C₀ : x ∉ C₀ := (mem_sdiff.mp hx).2
                have hyC₀ : y ∈ C₀ := (mem_sdiff.mp hy).1
                have hy_not_C₁ : y ∉ C₁ := (mem_sdiff.mp hy).2
                have hy_not_er : y ∉ C₁.erase x := mt mem_of_mem_erase hy_not_C₁
                have hC'_pow : C' ∈ (M.erase i).powersetCard (r - 1) := by
                  rw [mem_powersetCard]
                  refine ⟨insert_subset ((mem_powersetCard.mp hC₀).1 hyC₀)
                    ((erase_subset _ _).trans (mem_powersetCard.mp (mem_filter.mp hC₁).1).1), ?_⟩
                  rw [card_insert_of_notMem hy_not_er, card_erase_of_mem hxC₁, hcC₁]
                  have : 1 ≤ r - 1 := by rw [← hcC₁]; exact card_pos.mpr ⟨x, hxC₁⟩
                  omega
                have hsd_C' : #(C₀ \ C') = d := by
                  have heq_sd : C₀ \ C' = (C₀ \ C₁).erase y := by
                    ext w; simp only [C', mem_sdiff, mem_insert, mem_erase]
                    constructor
                    · rintro ⟨hw₀, hw_not⟩
                      refine ⟨fun hwy ↦ hw_not (Or.inl hwy), hw₀,
                        fun hw₁ ↦ hw_not (Or.inr ⟨?_, hw₁⟩)⟩
                      exact fun hwx ↦ hx_not_C₀ (hwx ▸ hw₀)
                    · rintro ⟨hwy, hw₀, hw₁⟩
                      exact ⟨hw₀, fun h ↦ h.elim hwy fun ⟨_, hw₁'⟩ ↦ hw₁ hw₁'⟩
                  rw [heq_sd, card_erase_of_mem hy, hd, Nat.add_sub_cancel]
                by_cases hC'_in : C' ∈ ℱ_i
                · exact ih_d hC'_in hC₀ hnot hsd_C'
                · have hC'_j : C' ∈ ℱ_j :=
                    (mem_union.mp (hunion_ij.symm ▸ hC'_pow)).resolve_left hC'_in
                  refine ⟨C₁, hC₁, C', hC'_j, ?_⟩
                  have heq_sd1 : C' \ C₁ = {y} := by
                    ext w; simp only [C', mem_sdiff, mem_insert, mem_erase, mem_singleton]
                    exact ⟨fun ⟨h, hw₁⟩ ↦ h.resolve_right fun ⟨_, hw⟩ ↦ hw₁ hw,
                      fun hwy ↦ ⟨Or.inl hwy, hwy ▸ hy_not_C₁⟩⟩
                  rw [heq_sd1, card_singleton]
          obtain ⟨C₁, hCi, C₀, hCj, hsd1⟩ := hex_swap
          obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < #(C₀ \ C₁))
          have hzC₀ : z ∈ C₀ := (mem_sdiff.mp hz).1
          have hz_not_C₁ : z ∉ C₁ := (mem_sdiff.mp hz).2
          have hcC₁ : #C₁ = r - 1 := (mem_powersetCard.mp (mem_filter.mp hCi).1).2
          have hcC₀ : #C₀ = r - 1 := (mem_powersetCard.mp (mem_filter.mp hCj).1).2
          have hsd1' : #(C₁ \ C₀) = 1 := by
            have h1 := card_sdiff_add_card_inter C₁ C₀
            have h2 := card_sdiff_add_card_inter C₀ C₁
            rw [inter_comm] at h1; omega
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(C₁ \ C₀))
          have hyC₁ : y ∈ C₁ := (mem_sdiff.mp hy).1
          have hy_not_C₀ : y ∉ C₀ := (mem_sdiff.mp hy).2
          have her_eq : C₀.erase z = C₁.erase y := by
            have hsub : C₀.erase z ⊆ C₁.erase y := by
              intro w hw
              obtain ⟨hwz, hw₀⟩ := mem_erase.mp hw
              have hw₁ : w ∈ C₁ := by
                by_contra hwn
                have hmem_sd : w ∈ C₀ \ C₁ := mem_sdiff.mpr ⟨hw₀, hwn⟩
                have heq_sd : C₀ \ C₁ = {z} :=
                  (eq_of_subset_of_card_le (singleton_subset_iff.mpr hz)
                    (by rw [hsd1, card_singleton])).symm
                exact hwz (mem_singleton.mp (heq_sd ▸ hmem_sd))
              exact mem_erase.mpr ⟨fun hwy ↦ hy_not_C₀ (hwy ▸ hw₀), hw₁⟩
            exact eq_of_subset_of_card_le hsub
              (by rw [card_erase_of_mem hzC₀, card_erase_of_mem hyC₁, hcC₀, hcC₁])
          have hj_not_C₀ : j ∉ C₀ := fun hm ↦
            hjM ((mem_erase.mp ((mem_powersetCard.mp (mem_filter.mp hCj).1).1 hm)).2)
          have hi_not_C₀ : i ∉ C₀ := fun hm ↦
            notMem_erase i M ((mem_powersetCard.mp (mem_filter.mp hCj).1).1 hm)
          have hi_not_C₁ : i ∉ C₁ := fun hm ↦
            notMem_erase i M ((mem_powersetCard.mp (mem_filter.mp hCi).1).1 hm)
          have hB_shad : insert j (C₀.erase z) ∈ ∂ 𝒜 := by
            have hmem0 : insert j C₀ ∈ 𝒜 := (mem_filter.mp hCj).2
            have hzj : z ≠ j := fun h ↦ hj_not_C₀ (h ▸ hzC₀)
            have her := erase_mem_shadow hmem0 (mem_insert_of_mem hzC₀)
            rwa [erase_insert_of_ne hzj.symm] at her
          have hins_shad : insert i (C₁.erase y) ∈ ∂ 𝒜 := by
            have hmem1 : insert i C₁ ∈ 𝒜 := (mem_filter.mp hCi).2
            have hyi : y ≠ i := fun h ↦ hi_not_C₁ (h ▸ hyC₁)
            have her := erase_mem_shadow hmem1 (mem_insert_of_mem hyC₁)
            rwa [erase_insert_of_ne hyi.symm] at her
          have hB_in_sh : insert j (C₀.erase z) ∈ coordShift i j (∂ 𝒜) := by
            refine mem_coordShift.mpr (Or.inl ⟨hB_shad, fun _ _ ↦ ?_⟩)
            rwa [erase_insert (mt mem_of_mem_erase hj_not_C₀), her_eq]
          rw [hshad_eq, mem_powersetCard] at hB_in_sh
          exact hjM (hB_in_sh.1 (mem_insert_self j _))
        push Not at hno_both
        let M' : Finset α := insert j (M.erase i)
        have hM'_card : #M' = #M := by
          rw [card_insert_of_notMem (mt mem_of_mem_erase hjM), card_erase_of_mem hiM]
          exact Nat.sub_add_cancel (card_pos.mpr ⟨i, hiM⟩)
        refine ⟨M', hM'_card, eq_of_subset_of_card_le (fun A hA ↦ ?_) ?_⟩
        · rw [mem_powersetCard]
          refine ⟨fun x hxA ↦ ?_, h𝒜 hA⟩
          have hxi : x ≠ i := fun h ↦ hno_both A hA (h ▸ hxA)
          by_cases hA_sh : A ∈ coordShift i j 𝒜
          · rw [hshift, mem_powersetCard] at hA_sh
            exact mem_insert_of_mem (mem_erase.mpr ⟨hxi, hA_sh.1 hxA⟩)
          · obtain ⟨_, _, hins_sh⟩ := hmem_sh_of_notMem hA hA_sh
            rw [hshift, mem_powersetCard] at hins_sh
            by_cases hxj : x = j
            · exact hxj ▸ mem_insert_self j _
            · exact mem_insert_of_mem
                (mem_erase.mpr ⟨hxi, hins_sh.1 (mem_insert_of_mem (mem_erase.mpr ⟨hxj, hxA⟩))⟩)
        · rw [card_powersetCard, hM'_card, ← card_powersetCard, ← hshift, card_coordShift]
      · push Not at hex_j
        have hid : coordShift i j 𝒜 = 𝒜 := by
          ext A; rw [mem_coordShift]
          constructor
          · rintro (⟨hA, _⟩ | ⟨_, _, _, hins⟩)
            · exact hA
            · exact (hex_j _ hins (mem_insert_self _ _)).elim
          · intro hA
            exact Or.inl ⟨hA, fun _ hjA ↦ (hex_j A hA hjA).elim⟩
        exact ⟨M, rfl, hid.symm.trans hshift⟩
  · have hid : coordShift i j 𝒜 = 𝒜 := by
      ext A; rw [mem_coordShift]
      constructor
      · rintro (⟨hA, _⟩ | ⟨hnot, hiA, hjA, hins⟩)
        · exact hA
        · exfalso
          have hmem : A ∈ coordShift i j 𝒜 :=
            mem_coordShift.mpr (Or.inr ⟨hnot, hiA, hjA, hins⟩)
          rw [hshift, mem_powersetCard] at hmem
          exact hiM (hmem.1 hiA)
      · intro hA
        by_cases hmem : A ∈ coordShift i j 𝒜
        · rcases mem_coordShift.mp hmem with ⟨_, hfix⟩ | ⟨hnot, _⟩
          · exact Or.inl ⟨hA, hfix⟩
          · exact (hnot hA).elim
        · exfalso
          obtain ⟨_, _, hins_mem⟩ := hmem_sh_of_notMem hA hmem
          rw [hshift, mem_powersetCard] at hins_mem
          exact hiM (hins_mem.1 (mem_insert_self _ _))
    exact ⟨M, rfl, hid.symm.trans hshift⟩

private lemma exists_leftCompressed_eq_powersetCard_imp {n r t : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r)
    (hcard : #𝒜 = t.choose r) (hshad : #(∂ 𝒜) = t.choose (r - 1)) :
    ∃ ℒ : Finset (Finset (Fin n)),
      (∀ i j : Fin n, i < j → coordShift i j ℒ = ℒ) ∧
      (ℒ : Set (Finset (Fin n))).Sized r ∧ #ℒ = t.choose r ∧ #(∂ ℒ) = t.choose (r - 1) ∧
      ((∃ M : Finset (Fin n), #M = t ∧ ℒ = M.powersetCard r) →
        ∃ M' : Finset (Fin n), #M' = t ∧ 𝒜 = M'.powersetCard r) := by
  let P (ℱ : Finset (Finset (Fin n))) : Prop :=
    (ℱ : Set (Finset (Fin n))).Sized r ∧ #ℱ = t.choose r ∧ #(∂ ℱ) = t.choose (r - 1) ∧
    ((∃ M : Finset (Fin n), #M = t ∧ ℱ = M.powersetCard r) →
      ∃ M' : Finset (Fin n), #M' = t ∧ 𝒜 = M'.powersetCard r)
  obtain ⟨ℒ, -, hℒlc, ⟨hℒsz, hℒcard, hℒshad, hback⟩, -, -⟩ :=
    exists_isCoordShiftReachable_isLeftCompressed_of_invariant (P := P)
      ⟨h𝒜, hcard, hshad, id⟩ fun ℱ ⟨hℱ_sz, hℱ_card, hℱ_shad, hℱ_back⟩ i j _ ↦ by
        have hsz' : (coordShift i j ℱ : Set (Finset (Fin n))).Sized r := hℱ_sz.coordShift
        have hcard' : #(coordShift i j ℱ) = t.choose r := (card_coordShift i j ℱ).trans hℱ_card
        have hshad_le : #(∂ (coordShift i j ℱ)) ≤ t.choose (r - 1) := by
          have hle := card_shadow_iterate_coordShift_le 1 i j ℱ
          rw [Function.iterate_one] at hle
          exact hle.trans_eq hℱ_shad
        have hshad_ge : (t.choose (r - 1) : ℝ) ≤ (#(∂ (coordShift i j ℱ)) : ℝ) := by
          have hlov := choose_pred_le_card_shadow hr (by exact_mod_cast hrt : (r : ℝ) ≤ (t : ℝ))
            hsz' (by rw [Ring.choose_natCast, hcard'])
          rwa [Ring.choose_natCast] at hlov
        have hshad' : #(∂ (coordShift i j ℱ)) = t.choose (r - 1) :=
          le_antisymm hshad_le (by exact_mod_cast hshad_ge)
        refine ⟨hsz', hcard', hshad', fun ⟨M, hMt, hpow⟩ ↦ hℱ_back ?_⟩
        obtain ⟨M', hM'M, hℱ_pow⟩ := exists_eq_powersetCard_of_coordShift_eq hr hℱ_sz
          (hMt ▸ hrt) hpow (hMt.symm ▸ hℱ_shad)
        exact ⟨M', hM'M.trans hMt, hℱ_pow⟩
  exact ⟨ℒ, isLeftCompressed_iff.mp hℒlc, hℒsz, hℒcard, hℒshad, hback⟩

private lemma exists_eq_powersetCard_of_card_shadow_eq_fin :
    ∀ (n : ℕ) {r t : ℕ}, 1 ≤ r → r ≤ t →
      ∀ {ℱ : Finset (Finset (Fin n))}, (ℱ : Set (Finset (Fin n))).Sized r →
        #ℱ = t.choose r → #(∂ ℱ) = t.choose (r - 1) →
        ∃ M : Finset (Fin n), #M = t ∧ ℱ = M.powersetCard r
  | 0, r, t, hr, hrt, ℱ, hℱ, hcard, _ => by
    obtain ⟨A, hA⟩ := card_pos.mp (hcard ▸ Nat.choose_pos hrt)
    have hA0 : #A = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem fun x ↦ Fin.elim0 x)
    have hr0 : r = 0 := (hℱ hA).symm.trans hA0
    omega
  | n + 1, r, t, hr, hrt, ℱ, hℱ, hcard, hshadow => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    clear hr
    cases k with
    | zero =>
      let M : Finset (Fin (n + 1)) := ℱ.sup id
      have hsub : ℱ ⊆ M.powersetCard 1 := fun A hA ↦
        mem_powersetCard.mpr ⟨le_sup (f := id) hA, hℱ hA⟩
      have hM_sub_img : M ⊆ ℱ.biUnion id := fun x hx ↦ by simpa [M] using hx
      have hcardM_le : #M ≤ #ℱ :=
        calc #M ≤ #(ℱ.biUnion id) := card_le_card hM_sub_img
          _ ≤ ∑ A ∈ ℱ, #(id A) := card_biUnion_le
          _ = ∑ _A ∈ ℱ, 1 := sum_congr rfl fun A hA ↦ hℱ hA
          _ = #ℱ := by simp
      have hℱ_le : #ℱ ≤ #(M.powersetCard 1) := card_le_card hsub
      rw [card_powersetCard, Nat.choose_one_right] at hℱ_le
      have hcard' : #ℱ = t := by simpa using hcard
      have hMeq : #M = t := by omega
      refine ⟨M, hMeq, eq_of_subset_of_card_le hsub ?_⟩
      rw [card_powersetCard, Nat.choose_one_right, hMeq, hcard']
    | succ k =>
      obtain ⟨ℒ, hℒcomp, hℒsz, hℒcard, hℒshad, hback⟩ :=
        exists_leftCompressed_eq_powersetCard_imp (by omega : 1 ≤ k + 2) hrt hℱ hcard hshadow
      apply hback
      rcases eq_or_lt_of_le hrt with rfl | hrt_lt
      · rw [Nat.choose_self] at hℒcard
        obtain ⟨A₀, rfl⟩ := card_eq_one.mp hℒcard
        have hA₀_card : #A₀ = k + 2 := hℒsz (mem_singleton_self A₀)
        refine ⟨A₀, hA₀_card, ?_⟩
        ext A; rw [mem_singleton, mem_powersetCard, ← hA₀_card]
        exact ⟨fun h ↦ ⟨h ▸ Subset.rfl, h ▸ rfl⟩,
          fun ⟨hsub, hsz⟩ ↦ eq_of_subset_of_card_le hsub hsz.ge⟩
      · obtain ⟨hcard_split, hℒ₁_sz, hℒ₀_sz, hshad₀_sub, hshad_ge⟩ :=
          finZeroTrace_props hℒcomp hℒsz
        set ℒ₁ := finZeroMemTrace ℒ
        set ℒ₀ := finZeroNotMemTrace ℒ
        have hℒ_shad' : #(∂ ℒ) = t.choose (k + 1) := by
          simpa [Nat.add_sub_cancel] using hℒshad
        have hℒ₁_le : #ℒ₁ ≤ (t - 1).choose (k + 1) := by
          by_contra! hgt₁
          obtain ⟨s, hs_lo, hs_eq⟩ := Ring.exists_choose_real_eq (r := k + 1) (Nat.le_add_left 1 k)
            (show (0 : ℝ) ≤ (#ℒ₁ : ℝ) by positivity)
          have hs_gt : ((t - 1 : ℕ) : ℝ) < s := by
            by_contra! hs_le
            have hch_le : Ring.choose s (k + 1) ≤ Ring.choose ((t - 1 : ℕ) : ℝ) (k + 1) :=
              (Ring.strictMonoOn_choose_real (r := k + 1) (Nat.le_add_left 1 k)).monotoneOn
                (Set.mem_Ici.mpr hs_lo) (by rw [Set.mem_Ici]; exact_mod_cast (by omega)) hs_le
            rw [hs_eq, Ring.choose_natCast] at hch_le
            linarith [show (((t - 1).choose (k + 1) : ℕ) : ℝ) < (#ℒ₁ : ℝ) by exact_mod_cast hgt₁]
          have hs_ge_r : ((k + 1 : ℕ) : ℝ) ≤ s :=
            (by exact_mod_cast (by omega : k + 1 ≤ t - 1) :
              ((k + 1 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ)).trans hs_gt.le
          have hlov₁ := choose_pred_le_card_shadow (Nat.le_add_left 1 k) hs_ge_r hℒ₁_sz hs_eq.le
          rw [Nat.add_sub_cancel] at hlov₁
          have hsum_s : Ring.choose (s + 1) (k + 1) ≤ (#(∂ ℒ) : ℝ) := by
            rw [Ring.choose_succ_succ s k, hs_eq]
            linarith [show (#ℒ₁ : ℝ) + (#(∂ ℒ₁) : ℝ) ≤ (#(∂ ℒ) : ℝ) by exact_mod_cast hshad_ge]
          have ht_eq : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
            exact_mod_cast (by omega : t - 1 + 1 = t)
          have ht_mem : (t : ℝ) ∈ Set.Ici ((k + 1 - 1 : ℕ) : ℝ) := by
            rw [Set.mem_Ici]; exact_mod_cast (by omega : k + 1 - 1 ≤ t)
          have hch_strict : Ring.choose (t : ℝ) (k + 1) < Ring.choose (s + 1) (k + 1) :=
            Ring.strictMonoOn_choose_real (Nat.le_add_left 1 k) ht_mem
              (by rw [Set.mem_Ici]; linarith [Set.mem_Ici.mp ht_mem]) (by linarith)
          rw [Ring.choose_natCast] at hch_strict
          linarith [show (#(∂ ℒ) : ℝ) = (t.choose (k + 1) : ℝ) by exact_mod_cast hℒ_shad']
        have hp2 : (t - 1).choose (k + 1) + (t - 1).choose (k + 2) = t.choose (k + 2) := by
          have hp := Nat.choose_succ_succ (t - 1) (k + 1)
          rwa [show (t - 1).succ = t by omega, show (k + 1).succ = k + 2 from rfl, eq_comm] at hp
        have hℒ₀_ge : (t - 1).choose (k + 2) ≤ #ℒ₀ := by omega
        have hlov₀ := choose_pred_le_card_shadow (by omega : 1 ≤ k + 2)
          (show ((k + 2 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) by exact_mod_cast (by omega))
          hℒ₀_sz (by rw [Ring.choose_natCast]; exact_mod_cast hℒ₀_ge)
        rw [show k + 2 - 1 = k + 1 by omega, Ring.choose_natCast] at hlov₀
        have hshad₀_ge : (t - 1).choose (k + 1) ≤ #(∂ ℒ₀) := by exact_mod_cast hlov₀
        have hℒ₁_eq : #ℒ₁ = (t - 1).choose (k + 1) :=
          le_antisymm hℒ₁_le (hshad₀_ge.trans (card_le_card hshad₀_sub))
        have hℒ₀_eq : #ℒ₀ = (t - 1).choose (k + 2) := by omega
        have hshad₀_eq : #(∂ ℒ₀) = (t - 1).choose (k + 1) :=
          le_antisymm ((card_le_card hshad₀_sub).trans_eq hℒ₁_eq) hshad₀_ge
        obtain ⟨M₀, hM₀_card, hℒ₀_pow⟩ :=
          exists_eq_powersetCard_of_card_shadow_eq_fin n (by omega : 1 ≤ k + 2)
            (by omega : k + 2 ≤ t - 1) hℒ₀_sz hℒ₀_eq
            (by simpa [show k + 2 - 1 = k + 1 by omega] using hshad₀_eq)
        have hℒ₁_pow : ℒ₁ = M₀.powersetCard (k + 1) := by
          have hℒ₁_eq_shad : ℒ₁ = ∂ ℒ₀ :=
            (eq_of_subset_of_card_le hshad₀_sub (by rw [hℒ₁_eq, hshad₀_eq])).symm
          rw [hℒ₁_eq_shad, hℒ₀_pow,
            shadow_powersetCard (by omega : 1 ≤ k + 2) (by omega : k + 2 ≤ #M₀)]
          rfl
        let f : Fin n ↪ Fin (n + 1) := Fin.succEmb n
        let M_ℒ : Finset (Fin (n + 1)) := insert 0 (M₀.map f)
        have hM_ℒ_card : #M_ℒ = t := by
          rw [card_insert_of_notMem (zero_notMem_map_succEmb M₀), card_map, hM₀_card]; omega
        refine ⟨M_ℒ, hM_ℒ_card, eq_of_subset_of_card_le (fun A hA ↦ ?_) ?_⟩
        · rw [mem_powersetCard]
          refine ⟨?_, hℒsz hA⟩
          by_cases hzA : (0 : Fin (n + 1)) ∈ A
          · obtain ⟨B, hBeq⟩ := exists_map_succEmb_eq (notMem_erase 0 A)
            have hins : insert 0 (B.map f) = A := by rw [hBeq, insert_erase hzA]
            have hB_mem : B ∈ ℒ₁ := mem_filter.mpr ⟨mem_univ B, hins ▸ hA⟩
            rw [hℒ₁_pow, mem_powersetCard] at hB_mem
            rw [← hins]
            exact insert_subset_insert 0 (map_subset_map.mpr hB_mem.1)
          · obtain ⟨B, rfl⟩ := exists_map_succEmb_eq hzA
            have hB_mem : B ∈ ℒ₀ := mem_filter.mpr ⟨mem_univ B, hA⟩
            rw [hℒ₀_pow, mem_powersetCard] at hB_mem
            exact (map_subset_map.mpr hB_mem.1).trans (subset_insert 0 _)
        · rw [card_powersetCard, hM_ℒ_card, hℒcard]

/-- **Lovász's Kruskal–Katona Equality Rigidity Theorem**: for any type `α` with `[DecidableEq α]`,
integers `1 ≤ r ≤ t`, and any `r`-uniform finite family `ℱ : Finset (Finset α)` with
`#ℱ = t.choose r` and `#(∂ ℱ) = t.choose (r - 1)`, there exists a finite subset `M : Finset α` of
cardinality `#M = t` such that `ℱ = M.powersetCard r`. -/
theorem exists_eq_powersetCard_of_card_shadow_eq {α : Type*} [DecidableEq α] {r t : ℕ}
    (hr : 1 ≤ r) (hrt : r ≤ t) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized r)
    (hcard : #ℱ = t.choose r) (hshadow : #(∂ ℱ) = t.choose (r - 1)) :
    ∃ M : Finset α, #M = t ∧ ℱ = M.powersetCard r := by
  obtain ⟨n, emb, ℱ', hℱ'_sz, hℱ'_card, hshad_card, himg⟩ := exists_fin_rep_of_sized hℱ
  obtain ⟨M', hM'_card, hℱ'_pow⟩ :=
    exists_eq_powersetCard_of_card_shadow_eq_fin n hr hrt hℱ'_sz (hℱ'_card.trans hcard)
      (hshad_card.trans hshadow)
  refine ⟨M'.map emb, (card_map emb).trans hM'_card, ?_⟩
  rw [← himg, hℱ'_pow]
  ext A; rw [mem_image, mem_powersetCard]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rw [mem_powersetCard] at hT
    exact ⟨map_subset_map.mpr hT.1, (card_map emb).trans hT.2⟩
  · rintro ⟨hAM, hAcard⟩
    let T : Finset (Fin n) := univ.filter fun i : Fin n ↦ emb i ∈ A
    have hTmap : T.map emb = A := by
      ext a; rw [mem_map]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ (mem_filter.mp hi).2, fun ha ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := mem_map.mp (hAM ha)
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, ha⟩, rfl⟩
    refine ⟨T, mem_powersetCard.mpr ⟨fun i hi ↦ ?_, ?_⟩, hTmap⟩
    · obtain ⟨j, hjM', heq⟩ := mem_map.mp (hAM (mem_filter.mp hi).2)
      exact emb.injective heq ▸ hjM'
    · rw [← card_map emb, hTmap, hAcard]

/-- Two-way Kruskal–Katona integer equality characterization: for `1 ≤ r ≤ t` and any `r`-uniform
family `ℱ : Finset (Finset α)` of cardinality `t.choose r`, `#(∂ ℱ) = t.choose (r - 1)` holds iff
`ℱ = M.powersetCard r` for some `t`-element subset `M : Finset α`. -/
theorem card_shadow_eq_choose_pred_iff_exists_eq_powersetCard {α : Type*} [DecidableEq α]
    {r t : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized r) (hcard : #ℱ = t.choose r) :
    #(∂ ℱ) = t.choose (r - 1) ↔ ∃ M : Finset α, #M = t ∧ ℱ = M.powersetCard r := by
  refine ⟨exists_eq_powersetCard_of_card_shadow_eq hr hrt hℱ hcard, ?_⟩
  rintro ⟨M, rfl, rfl⟩
  rw [shadow_powersetCard hr hrt, card_powersetCard]

end LovaszEquality

section Witnesses

/-- Positive attainment witness on `Fin 4` (`r = 2`, `t = 3`): the `2`-uniform clique
`({0, 1, 2} : Finset (Fin 4)).powersetCard 2` has `#ℱ = 3 = Nat.choose 3 2` and
`#(∂ ℱ) = 3 = Nat.choose 3 1`. -/
theorem exists_lovasz_attainment_witness_fin_four :
    ∃ ℱ : Finset (Finset (Fin 4)),
      (ℱ : Set (Finset (Fin 4))).Sized 2 ∧ #ℱ = Nat.choose 3 2 ∧ #(∂ ℱ) = Nat.choose 3 1 ∧
      ∃ M : Finset (Fin 4), #M = 3 ∧ ℱ = M.powersetCard 2 := by
  let M : Finset (Fin 4) := {0, 1, 2}
  have hM : #M = 3 := by decide
  refine ⟨M.powersetCard 2, fun A hA ↦ (mem_powersetCard.mp hA).2, ?_, ?_, M, hM, rfl⟩
  · rw [card_powersetCard, hM]
  · rw [shadow_powersetCard (by omega) (by omega), card_powersetCard, hM]

/-- Sharpness witness on any `[Nontrivial α]` (`r = 2`, `t = 3`): dropping the cardinality
hypothesis `Ring.choose 3 2 ≤ (#ℱ : ℝ)` allows a `2`-uniform family `ℱ` of size `1 < Nat.choose 3 2`
whose shadow has cardinality `2 < 3 = Nat.choose 3 1`. -/
theorem exists_lovasz_sharpness_witness {α : Type*} [DecidableEq α] [Nontrivial α] :
    ∃ ℱ : Finset (Finset α),
      (ℱ : Set (Finset α)).Sized 2 ∧ #ℱ < Nat.choose 3 2 ∧ #(∂ ℱ) < Nat.choose 3 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let A : Finset α := {a, b}
  have hA : #A = 2 := card_pair hab
  refine ⟨{A}, fun S hS ↦ by rw [mem_singleton.mp hS]; exact hA, ?_, ?_⟩
  · rw [card_singleton]; decide
  · have hpow : ({A} : Finset (Finset α)) = A.powersetCard 2 := by
      ext S; rw [mem_singleton, mem_powersetCard, ← hA]
      exact ⟨fun h ↦ ⟨h ▸ Subset.rfl, h ▸ rfl⟩,
        fun ⟨hsub, hsz⟩ ↦ eq_of_subset_of_card_le hsub hsz.ge⟩
    rw [hpow, shadow_powersetCard (by omega) (by omega), card_powersetCard, hA]
    decide

end Witnesses

end Finset
