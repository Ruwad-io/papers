-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/SetFamily/Katona.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
-- License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`; any other change is marked `-- PORT:`.
module

public import CompleteInstances.Ext.PaperLib.Combinatorics.SetFamily.Shifting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Ring

/-!
# Katona's Exact Intersection Shadow and Non-Uniform $t$-Intersection Theorems

This module proves Katona's exact shadow lower bound for uniform $t$-intersecting families and
deduces Katona's 1964 non-uniform $t$-intersection theorem together with its extremal families:

1. **Katona's exact intersection shadow theorem**: for `1 ≤ t ≤ k` and any `k`-sized
   `t`-intersecting finite set family `𝒜` over any type `α` with `[DecidableEq α]`,
   `k * #𝒜 ≤ (k - t + 1) * #(∂^[t - 1] 𝒜)`. The proof reduces to `Fin n` on the finite
   union of members of `𝒜`, handles `k = t` directly and `n ≤ 2 * k - t` via iterated downward
   local LYM, and for `n > 2 * k - t` and `t < k` passes to a left-compressed family via
   `Finset.coordShift` (using shadow monotonicity of `UV.compression`) and splits along
   `Fin.last (n - 1)`.
2. **Katona's non-uniform `t`-intersection theorem**: defines `Finset.katonaBound n t`,
   establishes the complementary layer shadow pairing bound
   `#(ℱ # k) + #(ℱ # (n + t - 1 - k)) ≤ n.choose (n + t - 1 - k)` for `1 ≤ t ≤ k` and the
   middle-layer bound `#(ℱ # m) ≤ (n - 1).choose m` when `n + t = 2 * m + 1`, and sums across
   all layers `t ≤ r ≤ n` to prove `#ℱ ≤ Finset.katonaBound (Fintype.card α) t` with
   explicit even and odd parity forms.
3. **Extremal families and sharpness witnesses**: defines `Finset.katonaEvenFamily` and
   `Finset.katonaOddFamily`, proves their `t`-intersection property and exact cardinalities, and
   exhibits `[Nontrivial]` non-vacuity and sharpness witnesses on `Fin 4` and `Fin 5`.

## Main declarations

- `Finset.shadow_coordShift_subset`, `Finset.shadow_iterate_coordShift_subset`,
  `Finset.card_shadow_iterate_coordShift_le`,
  `Finset.exists_leftCompressed_card_shadow_iterate_le`: shadow inclusion and monotonicity under
  coordinate shifting and left-compression termination.
- `Finset.mul_card_le_mul_card_shadow_iterate_of_isTIntersecting`: Katona's exact intersection
  shadow theorem for `k`-sized `t`-intersecting families.
- `Finset.katonaBound`, `Finset.katonaBound_def`, `Finset.katonaBound_of_even`,
  `Finset.katonaBound_of_odd`: Katona's extremal bound function and parity characterizations.
- `Finset.card_slice_add_card_slice_le_choose_of_isTIntersecting`,
  `Finset.card_le_katonaBound_of_isTIntersecting`,
  `Finset.card_le_sum_choose_of_isTIntersecting_even`,
  `Finset.card_le_sum_choose_add_choose_of_isTIntersecting_odd`: Katona's non-uniform
  `t`-intersection theorem in general, even, and odd forms.
- `Finset.katonaEvenFamily`, `Finset.katonaEvenFamily_def`, `Finset.mem_katonaEvenFamily`,
  `Finset.isTIntersecting_katonaEvenFamily`, `Finset.card_katonaEvenFamily`,
  `Finset.katonaOddFamily`, `Finset.katonaOddFamily_def`, `Finset.mem_katonaOddFamily`,
  `Finset.isTIntersecting_katonaOddFamily`, `Finset.card_katonaOddFamily`,
  `Finset.exists_katona_even_witness_fin_four`, `Finset.exists_katona_odd_witness_fin_five`:
  attaining extremal families and concrete `[Nontrivial]` sharpness witnesses.
-/

@[expose] public section

open Finset Nat
open scoped FinsetFamily

namespace Finset

/-! ### 1. Shadow monotonicity under coordinate shifting and Katona's shadow theorem -/

section ShadowCoordShift
variable {α : Type*} [DecidableEq α]

/-- Shadow inclusion under elementary `(i, j)`-coordinate shifting:
`∂ (coordShift i j 𝒜) ⊆ coordShift i j (∂ 𝒜)`. -/
theorem shadow_coordShift_subset (i j : α) (𝒜 : Finset (Finset α)) :
    ∂ (coordShift i j 𝒜) ⊆ coordShift i j (∂ 𝒜) := by
  rw [coordShift_def, coordShift_def]
  refine UV.shadow_compression_subset_compression_shadow {i} {j} ?_
  intro x hx
  rw [mem_singleton.mp hx]
  exact ⟨j, mem_singleton_self j, by simp [UV.isCompressed_self]⟩

/-- Iterated shadow inclusion under elementary `(i, j)`-coordinate shifting:
`∂^[m] (coordShift i j 𝒜) ⊆ coordShift i j (∂^[m] 𝒜)`. -/
theorem shadow_iterate_coordShift_subset (m : ℕ) (i j : α) (𝒜 : Finset (Finset α)) :
    ∂^[m] (coordShift i j 𝒜) ⊆ coordShift i j (∂^[m] 𝒜) := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (shadow_mono ih).trans (shadow_coordShift_subset i j (∂^[m] 𝒜))

/-- Iterated shadow cardinality does not increase under elementary `(i, j)`-coordinate shifting:
`#(∂^[m] (coordShift i j 𝒜)) ≤ #(∂^[m] 𝒜)`. -/
theorem card_shadow_iterate_coordShift_le (m : ℕ) (i j : α) (𝒜 : Finset (Finset α)) :
    #(∂^[m] (coordShift i j 𝒜)) ≤ #(∂^[m] 𝒜) :=
  (card_le_card (shadow_iterate_coordShift_subset m i j 𝒜)).trans
    (card_coordShift i j (∂^[m] 𝒜)).le

end ShadowCoordShift

section LeftCompressedShadow

private def katonaCoordWeight {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ ℱ, ∑ x ∈ A, x.val

private lemma katonaCoordWeight_coordShift_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} (hne : coordShift i j ℱ ≠ ℱ) :
    katonaCoordWeight (coordShift i j ℱ) < katonaCoordWeight ℱ := by
  have huniv (A : Finset (Fin n)) :
      UV.compress {i} {j} A = if i ∉ A ∧ j ∈ A then insert i (A.erase j) else A := by
    rw [UV.compress]
    have hcond : (Disjoint ({i} : Finset (Fin n)) A ∧ ({j} : Finset (Fin n)) ≤ A) ↔
        (i ∉ A ∧ j ∈ A) := by simp
    by_cases h : i ∉ A ∧ j ∈ A
    · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
      have hij' : i ≠ j := fun heq ↦ h.1 (heq ▸ h.2)
      ext x; simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
      exact ⟨fun ⟨hx, hxj⟩ ↦ hx.elim (fun hxA ↦ Or.inr ⟨hxj, hxA⟩) Or.inl,
        fun hx ↦ hx.elim (fun hxi ↦ ⟨Or.inr hxi, hxi ▸ hij'⟩)
          fun ⟨hxj, hxA⟩ ↦ ⟨Or.inl hxA, hxj⟩⟩
    · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]
  rw [coordShift_def, UV.compression] at hne ⊢
  have huℱ : {A ∈ ℱ | UV.compress {i} {j} A ∈ ℱ} ∪
      {A ∈ ℱ | UV.compress {i} {j} A ∉ ℱ} = ℱ := filter_union_filter_not_eq _ _
  have hmov_ne : {A ∈ ℱ | UV.compress {i} {j} A ∉ ℱ}.Nonempty := by
    contrapose! hne
    rw [filter_image, hne, image_empty, union_empty]
    rwa [hne, union_empty] at huℱ
  rw [katonaCoordWeight, katonaCoordWeight, sum_union UV.compress_disjoint]
  conv_rhs => rw [← huℱ]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  refine sum_lt_sum_of_nonempty hmov_ne fun A hA ↦ ?_
  rw [mem_filter] at hA
  have hcond : i ∉ A ∧ j ∈ A := by
    by_contra hnot
    exact hA.2 (by rw [huniv, ite_eq_right hnot]; exact hA.1)
  rw [huniv, ite_eq_left hcond, sum_insert (mt mem_of_mem_erase hcond.1),
    ← add_sum_erase A (fun x : Fin n ↦ x.val) hcond.2]
  exact Nat.add_lt_add_right hij _

/-- Left-compression termination on `Fin n` preserving cardinality, uniformity,
`t`-intersection, and not increasing the cardinality of the `m`-th shadow `∂^[m]`. -/
theorem exists_leftCompressed_card_shadow_iterate_le {n : ℕ} (m : ℕ)
    (𝒜 : Finset (Finset (Fin n))) :
    ∃ ℒ : Finset (Finset (Fin n)),
      (∀ i j : Fin n, i < j → coordShift i j ℒ = ℒ) ∧ #ℒ = #𝒜 ∧
      (∀ r, (𝒜 : Set (Finset (Fin n))).Sized r → (ℒ : Set (Finset (Fin n))).Sized r) ∧
      (∀ t, (𝒜 : Set (Finset (Fin n))).IsTIntersecting t →
        (ℒ : Set (Finset (Fin n))).IsTIntersecting t) ∧
      #(∂^[m] ℒ) ≤ #(∂^[m] 𝒜) := by
  let w := katonaCoordWeight 𝒜
  have hw : katonaCoordWeight 𝒜 = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing 𝒜 with
  | ind w ih =>
    by_cases hcomp : ∀ i j : Fin n, i < j → coordShift i j 𝒜 = 𝒜
    · exact ⟨𝒜, hcomp, rfl, fun _ h ↦ h, fun _ h ↦ h, le_rfl⟩
    · push Not at hcomp
      obtain ⟨i, j, hij, hne⟩ := hcomp
      have hlt : katonaCoordWeight (coordShift i j 𝒜) < w :=
        hw ▸ katonaCoordWeight_coordShift_lt hij hne
      obtain ⟨ℒ, hℒcomp, hℒcard, hℒsz, hℒtint, hℒshad⟩ :=
        ih _ hlt (coordShift i j 𝒜) rfl
      exact ⟨ℒ, hℒcomp, hℒcard.trans (card_coordShift i j 𝒜),
        fun r hr ↦ hℒsz r hr.coordShift,
        fun t ht ↦ hℒtint t (ht.coordShift hij.ne),
        hℒshad.trans (card_shadow_iterate_coordShift_le m i j 𝒜)⟩

end LeftCompressedShadow

section KatonaShadowTheorem

private lemma choose_le_choose_of_le_half {n r a : ℕ} (hra : r ≤ a) (ha : a ≤ n / 2) :
    n.choose r ≤ n.choose a := by
  induction hra using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (hj.trans_le ha)).trans ih

private lemma choose_le_choose_of_le_of_add_le {n r a : ℕ} (hra : r ≤ a) (han : a + r ≤ n) :
    n.choose r ≤ n.choose a := by
  by_cases ha : a ≤ n / 2
  · exact choose_le_choose_of_le_half hra ha
  · have hle :=
      choose_le_choose_of_le_half (show r ≤ n - a by omega) (show n - a ≤ n / 2 by omega)
    rwa [Nat.choose_symm (by omega : a ≤ n)] at hle

private lemma mul_choose_le_mul_choose_of_le_add_sub {n a b : ℕ} (hab : a ≤ b)
    (hbn : b ≤ n) (hsum : n ≤ a + b - 1) : b * n.choose b ≤ a * n.choose a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · set r := n - b + 1
    have hmul : b * n.choose b = r * n.choose r := by
      have heq := Nat.choose_succ_right_eq n (n - b)
      rw [Nat.choose_symm hbn, show n - (n - b) = b by omega] at heq
      rw [mul_comm b, ← heq, mul_comm]
    rw [hmul]
    exact Nat.mul_le_mul (by omega)
      (choose_le_choose_of_le_of_add_le (by omega) (by omega))

private lemma card_mul_choose_le_card_shadow_iterate_mul_choose {n k : ℕ} (hkn : k ≤ n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized k) :
    ∀ j < k, #𝒜 * n.choose (k - j) ≤ #(∂^[j] 𝒜) * n.choose k
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := card_mul_choose_le_card_shadow_iterate_mul_choose hkn h𝒜 j (Nat.lt_of_succ_lt hj)
    have hlym := local_lubell_yamamoto_meshalkin_inequality_mul (h𝒜.shadow_iterate (k := j))
    rw [Fintype.card_fin] at hlym
    have hch : n.choose (k - j) * (k - j) =
        n.choose (k - (j + 1)) * (n - (k - j) + 1) := by
      have heq := Nat.choose_succ_right_eq n (k - (j + 1))
      rw [show k - (j + 1) + 1 = k - j by omega,
        show n - (k - (j + 1)) = n - (k - j) + 1 by omega] at heq
      exact heq
    have hstep1 : #(∂^[j] 𝒜) * n.choose (k - (j + 1)) * (k - j) ≤
        #(∂^[j + 1] 𝒜) * n.choose (k - j) * (k - j) := by
      rw [Function.iterate_succ_apply']
      calc #(∂^[j] 𝒜) * n.choose (k - (j + 1)) * (k - j)
          = (#(∂^[j] 𝒜) * (k - j)) * n.choose (k - (j + 1)) := by ring
        _ ≤ (#(∂ (∂^[j] 𝒜)) * (n - (k - j) + 1)) * n.choose (k - (j + 1)) :=
          Nat.mul_le_mul_right _ hlym
        _ = #(∂ (∂^[j] 𝒜)) * (n.choose (k - (j + 1)) * (n - (k - j) + 1)) := by ring
        _ = #(∂ (∂^[j] 𝒜)) * (n.choose (k - j) * (k - j)) := by rw [← hch]
        _ = #(∂ (∂^[j] 𝒜)) * n.choose (k - j) * (k - j) := by ring
    have hstep : #(∂^[j] 𝒜) * n.choose (k - (j + 1)) ≤
        #(∂^[j + 1] 𝒜) * n.choose (k - j) :=
      Nat.le_of_mul_le_mul_right hstep1 (by omega)
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (by omega : k - j ≤ n))
    calc #𝒜 * n.choose (k - (j + 1)) * n.choose (k - j)
        = (#𝒜 * n.choose (k - j)) * n.choose (k - (j + 1)) := by ring
      _ ≤ (#(∂^[j] 𝒜) * n.choose k) * n.choose (k - (j + 1)) := Nat.mul_le_mul_right _ ih
      _ = (#(∂^[j] 𝒜) * n.choose (k - (j + 1))) * n.choose k := by ring
      _ ≤ (#(∂^[j + 1] 𝒜) * n.choose (k - j)) * n.choose k := Nat.mul_le_mul_right _ hstep
      _ = #(∂^[j + 1] 𝒜) * n.choose k * n.choose (k - j) := by ring

private lemma mul_card_le_mul_card_shadow_iterate_of_isTIntersecting_fin :
    ∀ (n k t : ℕ) (𝒜 : Finset (Finset (Fin n))),
      1 ≤ t → t ≤ k → (𝒜 : Set (Finset (Fin n))).Sized k →
      (𝒜 : Set (Finset (Fin n))).IsTIntersecting t →
      k * #𝒜 ≤ (k - t + 1) * #(∂^[t - 1] 𝒜)
  | n, k, t, 𝒜, ht, htk, h𝒜, h𝒜t => by
    by_cases hne : 𝒜 = ∅
    · subst hne; simp
    obtain ⟨A₀, hA₀⟩ := nonempty_iff_ne_empty.mpr hne
    have hkn : k ≤ n := by rw [← h𝒜 hA₀]; simpa using A₀.card_le_univ
    rcases eq_or_lt_of_le htk with rfl | htk_lt
    · have hle1 : #𝒜 ≤ 1 := by
        refine card_le_one.mpr fun A hA B hB ↦ ?_
        have hA' : #(A ∩ B) = #A :=
          le_antisymm (card_le_card inter_subset_left) ((h𝒜 hA).symm ▸ h𝒜t hA hB)
        have hB' : #(A ∩ B) = #B :=
          le_antisymm (card_le_card inter_subset_right) ((h𝒜 hB).symm ▸ h𝒜t hA hB)
        exact (eq_of_subset_of_card_le inter_subset_left hA'.ge).symm.trans
          (eq_of_subset_of_card_le inter_subset_right hB'.ge)
      have hshad : t ≤ #(∂^[t - 1] 𝒜) := by
        have hsub : A₀.image (fun x ↦ ({x} : Finset (Fin n))) ⊆ ∂^[t - 1] 𝒜 := by
          intro S hS
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hS
          refine mem_shadow_iterate_iff_exists_sdiff.mpr
            ⟨A₀, hA₀, singleton_subset_iff.mpr ha, ?_⟩
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha), card_singleton, h𝒜 hA₀]
        calc t = #A₀ := (h𝒜 hA₀).symm
          _ = #(A₀.image (fun x ↦ ({x} : Finset (Fin n)))) :=
            (card_image_of_injective _ fun _ _ h ↦ singleton_injective h).symm
          _ ≤ #(∂^[t - 1] 𝒜) := card_le_card hsub
      rw [Nat.sub_self, zero_add, one_mul]
      exact (Nat.mul_le_mul_left t hle1).trans (by rw [mul_one]; exact hshad)
    · by_cases hsmall : n ≤ 2 * k - t
      · have hlym := card_mul_choose_le_card_shadow_iterate_mul_choose hkn h𝒜 (t - 1) (by omega)
        rw [show k - (t - 1) = k - t + 1 by omega] at hlym
        have hch := mul_choose_le_mul_choose_of_le_add_sub
          (by omega : k - t + 1 ≤ k) hkn (by omega : n ≤ (k - t + 1) + k - 1)
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (by omega : k - t + 1 ≤ n))
        calc k * #𝒜 * n.choose (k - t + 1)
            = k * (#𝒜 * n.choose (k - t + 1)) := by ring
          _ ≤ k * (#(∂^[t - 1] 𝒜) * n.choose k) := Nat.mul_le_mul_left k hlym
          _ = #(∂^[t - 1] 𝒜) * (k * n.choose k) := by ring
          _ ≤ #(∂^[t - 1] 𝒜) * ((k - t + 1) * n.choose (k - t + 1)) :=
            Nat.mul_le_mul_left _ hch
          _ = (k - t + 1) * #(∂^[t - 1] 𝒜) * n.choose (k - t + 1) := by ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨ℒ, hℒcomp, hℒcard, hℒsz, hℒtint, hℒshad⟩ :=
          exists_leftCompressed_card_shadow_iterate_le (t - 1) 𝒜
        have hℒk := hℒsz k h𝒜
        have hℒt := hℒtint t h𝒜t
        let x : Fin (m + 1) := Fin.last m
        let f : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb
        let 𝒜₀ : Finset (Finset (Fin m)) := univ.filter (fun A ↦ A.map f ∈ ℒ)
        let 𝒜₁ : Finset (Finset (Fin m)) := univ.filter (fun A ↦ insert x (A.map f) ∈ ℒ)
        have hx_not_map (A : Finset (Fin m)) : x ∉ A.map f := fun hx ↦ by
          obtain ⟨y, -, hy⟩ := mem_map.mp hx; exact (Fin.castSucc_lt_last y).ne hy
        have hexists_map (B : Finset (Fin (m + 1))) (hxB : x ∉ B) :
            ∃ A : Finset (Fin m), A.map f = B := by
          refine ⟨univ.filter (fun i : Fin m ↦ f i ∈ B), ?_⟩
          ext y; rw [mem_map]
          refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ (mem_filter.mp hi).2, fun hy ↦ ?_⟩
          obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (fun heq : y = x ↦ hxB (heq ▸ hy))
          exact ⟨i, mem_filter.mpr ⟨mem_univ i, hy⟩, rfl⟩
        have hcard₀ : #𝒜₀ = #{B ∈ ℒ | x ∉ B} := by
          refine card_nbij (fun A ↦ A.map f) (fun A hA ↦ ?_)
            (fun _ _ _ _ h ↦ map_injective f h) ?_
          · exact mem_coe.mpr (mem_filter.mpr
              ⟨(mem_filter.mp (mem_coe.mp hA)).2, hx_not_map A⟩)
          · intro B hB
            obtain ⟨hBℒ, hxB⟩ := mem_filter.mp (mem_coe.mp hB)
            obtain ⟨A, rfl⟩ := hexists_map B hxB
            exact ⟨A, mem_coe.mpr (mem_filter.mpr ⟨mem_univ A, hBℒ⟩), rfl⟩
        have hcard₁ : #𝒜₁ = #{B ∈ ℒ | x ∈ B} := by
          refine card_nbij (fun A ↦ insert x (A.map f)) (fun A hA ↦ ?_) ?_ ?_
          · exact mem_coe.mpr (mem_filter.mpr
              ⟨(mem_filter.mp (mem_coe.mp hA)).2, mem_insert_self x _⟩)
          · intro A₁ _ A₂ _ heq
            have heq' := congrArg (fun S : Finset (Fin (m + 1)) ↦ S.erase x) heq
            rw [erase_insert (hx_not_map A₁), erase_insert (hx_not_map A₂)] at heq'
            exact map_injective f heq'
          · intro B hB
            obtain ⟨hBℒ, hxB⟩ := mem_filter.mp (mem_coe.mp hB)
            obtain ⟨A, hAeq⟩ := hexists_map (B.erase x) (notMem_erase x B)
            have hins : insert x (A.map f) = B := by rw [hAeq, insert_erase hxB]
            exact ⟨A, mem_coe.mpr (mem_filter.mpr ⟨mem_univ A, hins ▸ hBℒ⟩), hins⟩
        have h𝒜₀_sz : (𝒜₀ : Set (Finset (Fin m))).Sized k := fun A hA ↦ by
          rw [← card_map f]; exact hℒk (mem_filter.mp (mem_coe.mp hA)).2
        have h𝒜₁_sz : (𝒜₁ : Set (Finset (Fin m))).Sized (k - 1) := fun A hA ↦ by
          have hc := hℒk (mem_filter.mp (mem_coe.mp hA)).2
          rw [card_insert_of_notMem (hx_not_map A), card_map] at hc; omega
        have h𝒜₀_tint : (𝒜₀ : Set (Finset (Fin m))).IsTIntersecting t :=
          fun A hA B hB ↦ by
            have hinter :=
              hℒt (mem_filter.mp (mem_coe.mp hA)).2 (mem_filter.mp (mem_coe.mp hB)).2
            rwa [← map_inter, card_map] at hinter
        have h𝒜₁_tint : (𝒜₁ : Set (Finset (Fin m))).IsTIntersecting t := by
          intro A hA B hB
          have hmemA : insert x (A.map f) ∈ ℒ := (mem_filter.mp (mem_coe.mp hA)).2
          have hmemB : insert x (B.map f) ∈ ℒ := (mem_filter.mp (mem_coe.mp hB)).2
          have hinter1 : t - 1 ≤ #(A ∩ B) := by
            have h1 := hℒt hmemA hmemB
            rw [← insert_inter_distrib, ← map_inter,
              card_insert_of_notMem (hx_not_map (A ∩ B)), card_map] at h1
            omega
          by_contra! hlt
          have hcu := card_union_add_card_inter A B
          rw [h𝒜₁_sz hA, h𝒜₁_sz hB] at hcu
          obtain ⟨y, hy⟩ := card_pos.mp
            (by rw [card_compl, Fintype.card_fin]; omega : 0 < #(A ∪ B)ᶜ)
          have hyA : y ∉ A := fun h ↦ (mem_compl.mp hy) (mem_union_left B h)
          have hyB : y ∉ B := fun h ↦ (mem_compl.mp hy) (mem_union_right A h)
          have hfy_lt : f y < x := Fin.castSucc_lt_last y
          have hfy_notA : f y ∉ insert x (A.map f) := by
            rw [mem_insert]
            rintro (heq | hmap)
            · exact hfy_lt.ne heq
            · obtain ⟨z, hzA, hz⟩ := mem_map.mp hmap
              exact hyA (f.injective hz ▸ hzA)
          have hsh := (hℒcomp (f y) x hfy_lt) ▸ hmemA
          have hmem_shift : insert (f y) (A.map f) ∈ ℒ := by
            rcases mem_coordShift.mp hsh with ⟨_, himp⟩ | ⟨hnot, _⟩
            · have hres := himp hfy_notA (mem_insert_self x (A.map f))
              rwa [erase_insert (hx_not_map A)] at hres
            · exact (hnot hmemA).elim
          have hinter2 := hℒt hmem_shift hmemB
          have heq2 : insert (f y) (A.map f) ∩ insert x (B.map f) = (A ∩ B).map f := by
            ext z; simp only [mem_inter, mem_insert, mem_map]
            refine ⟨?_, fun ⟨a, ha, h⟩ ↦ ⟨Or.inr ⟨a, ha.1, h⟩, Or.inr ⟨a, ha.2, h⟩⟩⟩
            rintro ⟨hz1 | ⟨a, ha, rfl⟩, hz2 | ⟨b, hb, hfb⟩⟩
            · exact (hfy_lt.ne (hz1.symm.trans hz2)).elim
            · exact (hyB (f.injective (hfb.trans hz1) ▸ hb)).elim
            · exact ((Fin.castSucc_lt_last a).ne hz2).elim
            · exact ⟨a, ⟨ha, f.injective hfb ▸ hb⟩, rfl⟩
          rw [heq2, card_map] at hinter2
          omega
        have ih₀ := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting_fin
          m k t 𝒜₀ ht htk h𝒜₀_sz h𝒜₀_tint
        have ih₁ := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting_fin
          m (k - 1) t 𝒜₁ ht (by omega) h𝒜₁_sz h𝒜₁_tint
        have hmul_arith : k * (k - t) ≤ (k - 1) * (k - t + 1) := by
          calc k * (k - t) = (k - 1 + 1) * (k - t) := by rw [Nat.sub_add_cancel (by omega)]
            _ = (k - 1) * (k - t) + (k - t) := by rw [add_mul, one_mul]
            _ ≤ (k - 1) * (k - t) + (k - 1) := Nat.add_le_add_left (by omega) _
            _ = (k - 1) * (k - t + 1) := by rw [mul_add, mul_one]
        have hstep₁ : k * #𝒜₁ ≤ (k - t + 1) * #(∂^[t - 1] 𝒜₁) := by
          refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < k - 1)
          calc k * #𝒜₁ * (k - 1)
              = k * ((k - 1) * #𝒜₁) := by ring
            _ ≤ k * ((k - 1 - t + 1) * #(∂^[t - 1] 𝒜₁)) := Nat.mul_le_mul_left k ih₁
            _ = (k * (k - t)) * #(∂^[t - 1] 𝒜₁) := by
              rw [show k - 1 - t + 1 = k - t by omega]; ring
            _ ≤ ((k - 1) * (k - t + 1)) * #(∂^[t - 1] 𝒜₁) :=
              Nat.mul_le_mul_right _ hmul_arith
            _ = (k - t + 1) * #(∂^[t - 1] 𝒜₁) * (k - 1) := by ring
        let 𝒮₀ : Finset (Finset (Fin (m + 1))) :=
          (∂^[t - 1] 𝒜₀).image (fun S ↦ S.map f)
        let 𝒮₁ : Finset (Finset (Fin (m + 1))) :=
          (∂^[t - 1] 𝒜₁).image (fun S ↦ insert x (S.map f))
        have h𝒮₀_sub : 𝒮₀ ⊆ ∂^[t - 1] ℒ := by
          intro T hT
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
          obtain ⟨A, hA, hSA, hcard⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hS
          refine mem_shadow_iterate_iff_exists_sdiff.mpr
            ⟨A.map f, (mem_filter.mp hA).2, map_subset_map.mpr hSA, ?_⟩
          rw [← map_sdiff, card_map, hcard]
        have h𝒮₁_sub : 𝒮₁ ⊆ ∂^[t - 1] ℒ := by
          intro T hT
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
          obtain ⟨A, hA, hSA, hcard⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hS
          refine mem_shadow_iterate_iff_exists_sdiff.mpr
            ⟨insert x (A.map f), (mem_filter.mp hA).2,
              insert_subset_insert x (map_subset_map.mpr hSA), ?_⟩
          have hsd : insert x (A.map f) \ insert x (S.map f) = (A \ S).map f := by
            ext z; simp only [mem_sdiff, mem_insert, mem_map]
            constructor
            · rintro ⟨hz | ⟨a, ha, rfl⟩, hnot⟩
              · exact (hnot (Or.inl hz)).elim
              · exact ⟨a, ⟨ha, fun haS ↦ hnot (Or.inr ⟨a, haS, rfl⟩)⟩, rfl⟩
            · rintro ⟨a, ⟨haA, haS⟩, rfl⟩
              refine ⟨Or.inr ⟨a, haA, rfl⟩, ?_⟩
              rintro (heq | ⟨b, hb, hbf⟩)
              · exact (Fin.castSucc_lt_last a).ne heq
              · exact haS (f.injective hbf ▸ hb)
          rw [hsd, card_map, hcard]
        have hdisj : Disjoint 𝒮₀ 𝒮₁ := by
          rw [disjoint_left]; intro T hT₀ hT₁
          obtain ⟨S₀, -, rfl⟩ := mem_image.mp hT₀
          obtain ⟨S₁, -, heq⟩ := mem_image.mp hT₁
          exact hx_not_map S₀ (heq ▸ mem_insert_self x (S₁.map f))
        have hcard_𝒮₀ : #𝒮₀ = #(∂^[t - 1] 𝒜₀) :=
          card_image_of_injective _ fun _ _ h ↦ map_injective f h
        have hcard_𝒮₁ : #𝒮₁ = #(∂^[t - 1] 𝒜₁) := by
          refine card_image_of_injective _ fun S₁ S₂ h ↦ ?_
          have h' := congrArg (fun S : Finset (Fin (m + 1)) ↦ S.erase x) h
          rw [erase_insert (hx_not_map S₁), erase_insert (hx_not_map S₂)] at h'
          exact map_injective f h'
        have hshad_sum :
            #(∂^[t - 1] 𝒜₀) + #(∂^[t - 1] 𝒜₁) ≤ #(∂^[t - 1] 𝒜) :=
          calc #(∂^[t - 1] 𝒜₀) + #(∂^[t - 1] 𝒜₁)
              = #𝒮₀ + #𝒮₁ := by rw [hcard_𝒮₀, hcard_𝒮₁]
            _ = #(𝒮₀ ∪ 𝒮₁) := (card_union_of_disjoint hdisj).symm
            _ ≤ #(∂^[t - 1] ℒ) := card_le_card (union_subset h𝒮₀_sub h𝒮₁_sub)
            _ ≤ #(∂^[t - 1] 𝒜) := hℒshad
        have hcard_sum : #𝒜₀ + #𝒜₁ = #𝒜 := by
          rw [hcard₀, hcard₁, add_comm, card_filter_add_card_filter_not, hℒcard]
        calc k * #𝒜 = k * #𝒜₀ + k * #𝒜₁ := by rw [← hcard_sum, Nat.mul_add]
          _ ≤ (k - t + 1) * #(∂^[t - 1] 𝒜₀) + (k - t + 1) * #(∂^[t - 1] 𝒜₁) :=
            Nat.add_le_add ih₀ hstep₁
          _ = (k - t + 1) * (#(∂^[t - 1] 𝒜₀) + #(∂^[t - 1] 𝒜₁)) := by rw [Nat.mul_add]
          _ ≤ (k - t + 1) * #(∂^[t - 1] 𝒜) := Nat.mul_le_mul_left _ hshad_sum

/-- **Katona's Exact Intersection Shadow Theorem**: for any type `α` with `[DecidableEq α]`,
`1 ≤ t ≤ k`, and any `k`-sized `t`-intersecting family `𝒜 : Finset (Finset α)`,
`k * #𝒜 ≤ (k - t + 1) * #(∂^[t - 1] 𝒜)`. -/
theorem mul_card_le_mul_card_shadow_iterate_of_isTIntersecting
    {α : Type*} [DecidableEq α] {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized k)
    (h𝒜t : (𝒜 : Set (Finset α)).IsTIntersecting t) :
    k * #𝒜 ≤ (k - t + 1) * #(∂^[t - 1] 𝒜) := by
  let U : Finset α := 𝒜.sup id
  have hsubU : ∀ ⦃A : Finset α⦄, A ∈ 𝒜 → A ⊆ U := fun A hA ↦ le_sup (f := id) hA
  let e : {x // x ∈ U} ≃ Fin #U := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let emb : Fin #U ↪ α :=
    ⟨fun i ↦ (e.symm i).1, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
  let toFin (S : Finset α) : Finset (Fin #U) := univ.filter fun i : Fin #U ↦ emb i ∈ S
  have hmap_toFin {S : Finset α} (hSU : S ⊆ U) : (toFin S).map emb = S := by
    ext a; rw [mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro ha
      have hemb : emb (e ⟨a, hSU ha⟩) = a := by
        change (e.symm (e ⟨a, hSU ha⟩)).1 = a; simp
      exact ⟨e ⟨a, hSU ha⟩, mem_filter.mpr ⟨mem_univ _, hemb.symm ▸ ha⟩, hemb⟩
  have hcard_toFin {S : Finset α} (hSU : S ⊆ U) : #(toFin S) = #S := by
    rw [← card_map emb, hmap_toFin hSU]
  have htoFin_inter (S₁ S₂ : Finset α) :
      toFin (S₁ ∩ S₂) = toFin S₁ ∩ toFin S₂ := by
    ext i; simp [toFin, mem_filter, mem_inter]
  have htoFin_inj : Set.InjOn toFin (𝒜 : Set (Finset α)) := fun A hA B hB hab ↦ by
    rw [← hmap_toFin (hsubU (mem_coe.mp hA)), ← hmap_toFin (hsubU (mem_coe.mp hB)), hab]
  let 𝒜' : Finset (Finset (Fin #U)) := 𝒜.image toFin
  have h𝒜'_sz : (𝒜' : Set (Finset (Fin #U))).Sized k := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    rw [hcard_toFin (hsubU hA)]; exact h𝒜 hA
  have h𝒜'_t : (𝒜' : Set (Finset (Fin #U))).IsTIntersecting t := fun A' hA' B' hB' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    rw [← htoFin_inter, hcard_toFin (inter_subset_left.trans (hsubU hA))]
    exact h𝒜t hA hB
  have hshad_sub : (∂^[t - 1] 𝒜').image (fun T ↦ T.map emb) ⊆ ∂^[t - 1] 𝒜 := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
    obtain ⟨A', hA', hTA', hcard⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    refine mem_shadow_iterate_iff_exists_sdiff.mpr ⟨A, hA, ?_, ?_⟩
    · rw [← hmap_toFin (hsubU hA)]; exact map_subset_map.mpr hTA'
    · rw [← hmap_toFin (hsubU hA), ← map_sdiff, card_map, hcard]
  have hshad_le : #(∂^[t - 1] 𝒜') ≤ #(∂^[t - 1] 𝒜) := by
    rw [← card_image_of_injective (∂^[t - 1] 𝒜') (fun _ _ h ↦ map_injective emb h)]
    exact card_le_card hshad_sub
  have hres := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting_fin
    #U k t 𝒜' ht htk h𝒜'_sz h𝒜'_t
  rw [card_image_of_injOn htoFin_inj] at hres
  exact hres.trans (Nat.mul_le_mul_left _ hshad_le)

end KatonaShadowTheorem

/-! ### 2. Katona's non-uniform `t`-intersection theorem -/

section KatonaTheorem

/-- Katona's extremal bound `katonaBound n t` for non-uniform `t`-intersecting families on an
`n`-element ground set: `∑ i ∈ Icc ((n + t) / 2) n, n.choose i` when `n + t` is even, and
`(∑ i ∈ Icc ((n + t + 1) / 2) n, n.choose i) + (n - 1).choose ((n + t - 1) / 2)` when `n + t`
is odd. -/
def katonaBound (n t : ℕ) : ℕ :=
  if Even (n + t) then ∑ i ∈ Icc ((n + t) / 2) n, n.choose i
  else (∑ i ∈ Icc ((n + t + 1) / 2) n, n.choose i) + (n - 1).choose ((n + t - 1) / 2)

/-- Definitional unfolding of `Finset.katonaBound`. -/
theorem katonaBound_def (n t : ℕ) :
    katonaBound n t =
      if Even (n + t) then ∑ i ∈ Icc ((n + t) / 2) n, n.choose i
      else (∑ i ∈ Icc ((n + t + 1) / 2) n, n.choose i) + (n - 1).choose ((n + t - 1) / 2) := rfl

/-- Evaluation of `Finset.katonaBound` when `n + t` is even. -/
theorem katonaBound_of_even {n t : ℕ} (h : Even (n + t)) :
    katonaBound n t = ∑ i ∈ Icc ((n + t) / 2) n, n.choose i := by
  rw [katonaBound_def, ite_eq_left h]

/-- Evaluation of `Finset.katonaBound` when `n + t` is odd. -/
theorem katonaBound_of_odd {n t : ℕ} (h : Odd (n + t)) :
    katonaBound n t =
      (∑ i ∈ Icc ((n + t + 1) / 2) n, n.choose i) + (n - 1).choose ((n + t - 1) / 2) := by
  rw [katonaBound_def, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

private lemma disjoint_shadow_iterate_slice_compls_slice {α : Type*} [Fintype α] [DecidableEq α]
    {t k : ℕ} (ht : 1 ≤ t) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    Disjoint (∂^[t - 1] (ℱ # k)) ((ℱ # (Fintype.card α + t - 1 - k))ᶜˢ) := by
  rw [disjoint_left]
  intro S hS hSc
  obtain ⟨A, hA, -, hcard⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hS
  have hinter := hℱ (slice_subset hA) (slice_subset (mem_compls.mp hSc))
  have heq : A ∩ Sᶜ = A \ S := by ext x; simp [mem_inter, mem_compl, mem_sdiff]
  rw [heq, hcard] at hinter
  omega

private lemma card_shadow_iterate_slice_add_card_slice_le_choose
    {α : Type*} [Fintype α] [DecidableEq α] {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hkn : k ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #(∂^[t - 1] (ℱ # k)) + #(ℱ # (Fintype.card α + t - 1 - k)) ≤
      (Fintype.card α).choose (Fintype.card α + t - 1 - k) := by
  set n := Fintype.card α
  have hsz1 : (∂^[t - 1] (ℱ # k) : Set (Finset α)).Sized (k - t + 1) := by
    have h := (sized_slice (𝒜 := ℱ) (r := k)).shadow_iterate (k := t - 1)
    rwa [show k - (t - 1) = k - t + 1 by omega] at h
  have hsz2 : ((ℱ # (n + t - 1 - k))ᶜˢ : Set (Finset α)).Sized (k - t + 1) := by
    have h := (sized_slice (𝒜 := ℱ) (r := n + t - 1 - k)).compls
    rwa [show n - (n + t - 1 - k) = k - t + 1 by omega] at h
  have hsz_union :
      ((∂^[t - 1] (ℱ # k) ∪ (ℱ # (n + t - 1 - k))ᶜˢ : Finset (Finset α)) :
        Set (Finset α)).Sized (k - t + 1) := by
    rw [coe_union, Set.sized_union]; exact ⟨hsz1, hsz2⟩
  have hcard_le := hsz_union.card_le
  rw [card_union_of_disjoint (disjoint_shadow_iterate_slice_compls_slice ht hℱ), card_compls]
    at hcard_le
  rwa [← Nat.choose_symm (show k - t + 1 ≤ n by omega),
    show n - (k - t + 1) = n + t - 1 - k by omega] at hcard_le

/-- Layer shadow pairing bound for `t`-intersecting families: if `1 ≤ t ≤ k`, then
`#(ℱ # k) + #(ℱ # (n + t - 1 - k)) ≤ n.choose (n + t - 1 - k)` where `n = Fintype.card α`. -/
theorem card_slice_add_card_slice_le_choose_of_isTIntersecting
    {α : Type*} [Fintype α] [DecidableEq α] {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #(ℱ # k) + #(ℱ # (Fintype.card α + t - 1 - k)) ≤
      (Fintype.card α).choose (Fintype.card α + t - 1 - k) := by
  by_cases hkn : k ≤ Fintype.card α
  · have hshad := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting ht htk
      (sized_slice (𝒜 := ℱ) (r := k)) (hℱ.mono_right (by exact_mod_cast slice_subset))
    have hle_shad : #(ℱ # k) ≤ #(∂^[t - 1] (ℱ # k)) :=
      Nat.le_of_mul_le_mul_left
        (hshad.trans (Nat.mul_le_mul_right _ (by omega : k - t + 1 ≤ k))) (by omega : 0 < k)
    have hmain := card_shadow_iterate_slice_add_card_slice_le_choose ht htk hkn hℱ
    omega
  · have hzero : ℱ # k = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro A hA
      have hc := (mem_slice.mp hA).2
      have hle := A.card_le_univ
      omega
    rw [hzero, card_empty, zero_add]
    exact sized_slice.card_le

private lemma card_slice_middle_le_choose_of_isTIntersecting
    {α : Type*} [Fintype α] [DecidableEq α] {t m : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ Fintype.card α) (hm : Fintype.card α + t = 2 * m + 1) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #(ℱ # m) ≤ (Fintype.card α - 1).choose m := by
  set n := Fintype.card α
  have htm : t ≤ m := by omega
  have hmn : m < n := by omega
  have hmain := card_shadow_iterate_slice_add_card_slice_le_choose ht htm hmn.le hℱ
  rw [show n + t - 1 - m = m by omega] at hmain
  have hshad := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting ht htm
    (sized_slice (𝒜 := ℱ) (r := m)) (hℱ.mono_right (by exact_mod_cast slice_subset))
  have hmul : n * #(ℱ # m) ≤ (n - m) * n.choose m :=
    calc n * #(ℱ # m)
        = m * #(ℱ # m) + (m - t + 1) * #(ℱ # m) := by
          rw [← Nat.add_mul, show m + (m - t + 1) = n by omega]
      _ ≤ (m - t + 1) * #(∂^[t - 1] (ℱ # m)) + (m - t + 1) * #(ℱ # m) :=
        Nat.add_le_add_right hshad _
      _ = (m - t + 1) * (#(∂^[t - 1] (ℱ # m)) + #(ℱ # m)) := by rw [Nat.mul_add]
      _ ≤ (m - t + 1) * n.choose m := Nat.mul_le_mul_left _ hmain
      _ = (n - m) * n.choose m := by rw [show m - t + 1 = n - m by omega]
  have hch : (n - 1).choose m * n = n.choose m * (n - m) := by
    have heq := Nat.choose_mul_succ_eq (n - 1) m
    rwa [show n - 1 + 1 = n by omega] at heq
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n)
  calc n * #(ℱ # m) ≤ (n - m) * n.choose m := hmul
    _ = n.choose m * (n - m) := mul_comm _ _
    _ = (n - 1).choose m * n := hch.symm
    _ = n * (n - 1).choose m := mul_comm _ _

private lemma card_slice_eq_zero_of_lt_of_isTIntersecting {α : Type*} [DecidableEq α] {t r : ℕ}
    (hr : r < t) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #(ℱ # r) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨hAℱ, hAr⟩ := mem_slice.mp hA
  have hinter := hℱ hAℱ hAℱ
  rw [inter_self, hAr] at hinter
  omega

private lemma sum_slice_pair_le_sum_choose {α : Type*} [Fintype α] [DecidableEq α]
    {t m : ℕ} (ht : 1 ≤ t) (hmn : m ≤ Fintype.card α) (hm2 : 2 * m ≤ Fintype.card α + t)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    (∑ r ∈ Ico t m, #(ℱ # r)) +
        (∑ j ∈ Ico (Fintype.card α + t - m) (Fintype.card α), #(ℱ # j)) ≤
      ∑ j ∈ Ico (Fintype.card α + t - m) (Fintype.card α), (Fintype.card α).choose j := by
  set n := Fintype.card α
  have hbij {g : ℕ → ℕ} : ∑ j ∈ Ico (n + t - m) n, g j =
      ∑ r ∈ Ico t m, g (n + t - 1 - r) := by
    refine sum_nbij' (fun j ↦ n + t - 1 - j) (fun r ↦ n + t - 1 - r) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Ico] at hj ⊢; omega
    · intro r hr; rw [mem_Ico] at hr ⊢; omega
    · intro j hj; rw [mem_Ico] at hj; omega
    · intro r hr; rw [mem_Ico] at hr; omega
    · intro j hj; rw [mem_Ico] at hj; congr 1; omega
  rw [hbij (g := fun j ↦ #(ℱ # j)), hbij (g := n.choose), ← sum_add_distrib]
  exact sum_le_sum fun r hr ↦
    card_slice_add_card_slice_le_choose_of_isTIntersecting ht (mem_Ico.mp hr).1 hℱ

/-- **Katona's Non-Uniform `t`-Intersection Theorem (1964)**: for any finite type `α` and
`1 ≤ t ≤ Fintype.card α`, every `t`-intersecting family `ℱ : Finset (Finset α)` satisfies
`#ℱ ≤ katonaBound (Fintype.card α) t`. -/
theorem card_le_katonaBound_of_isTIntersecting
    {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #ℱ ≤ katonaBound (Fintype.card α) t := by
  set n := Fintype.card α
  have hsum_eq : #ℱ = ∑ r ∈ Icc t n, #(ℱ # r) := by
    have htotal : ∑ r ∈ Iic n, #(ℱ # r) = #ℱ := sum_card_slice ℱ
    have hunion : range t ∪ Icc t n = Iic n := by
      ext r; simp only [mem_union, mem_range, mem_Icc, mem_Iic]; omega
    have hdisj : Disjoint (range t) (Icc t n) := by
      rw [disjoint_left]; intro r hr1 hr2; rw [mem_range] at hr1; rw [mem_Icc] at hr2; omega
    rw [← hunion, sum_union hdisj,
      sum_eq_zero fun r hr ↦ card_slice_eq_zero_of_lt_of_isTIntersecting (mem_range.mp hr) hℱ,
      zero_add] at htotal
    exact htotal.symm
  have htop : #(ℱ # n) ≤ n.choose n := by
    simpa [n] using (sized_slice (𝒜 := ℱ) (r := n)).card_le
  rcases Nat.even_or_odd (n + t) with heven | hodd
  · rw [katonaBound_of_even heven]
    obtain ⟨m, hm⟩ := heven
    rw [show (n + t) / 2 = m by omega]
    have h1 : Ico t m ∪ Ico m n = Ico t n := by ext r; simp only [mem_union, mem_Ico]; omega
    have h2 : Disjoint (Ico t m) (Ico m n) := by
      rw [disjoint_left]; intro r ha hb; rw [mem_Ico] at ha hb; omega
    have h3 : insert n (Ico t n) = Icc t n := by
      ext r; simp only [mem_insert, mem_Ico, mem_Icc]; omega
    have h4 : insert n (Ico m n) = Icc m n := by
      ext r; simp only [mem_insert, mem_Ico, mem_Icc]; omega
    have hpair' : (∑ r ∈ Ico t m, #(ℱ # r)) + (∑ j ∈ Ico m n, #(ℱ # j)) ≤
        ∑ j ∈ Ico m n, n.choose j := by
      simpa [n, show n + t - m = m by omega] using
        sum_slice_pair_le_sum_choose (m := m) ht (by omega) (by omega) hℱ
    rw [hsum_eq, ← h3, sum_insert (by simp), ← h1, sum_union h2, ← h4, sum_insert (by simp)]
    omega
  · rw [katonaBound_of_odd hodd]
    obtain ⟨m, hm⟩ := hodd
    rw [show (n + t + 1) / 2 = m + 1 by omega, show (n + t - 1) / 2 = m by omega]
    have h0 : insert m (Ico (m + 1) n) = Ico m n := by
      ext r; simp only [mem_insert, mem_Ico]; omega
    have h1 : Ico t m ∪ Ico m n = Ico t n := by ext r; simp only [mem_union, mem_Ico]; omega
    have h2 : Disjoint (Ico t m) (Ico m n) := by
      rw [disjoint_left]; intro r ha hb; rw [mem_Ico] at ha hb; omega
    have h3 : insert n (Ico t n) = Icc t n := by
      ext r; simp only [mem_insert, mem_Ico, mem_Icc]; omega
    have h4 : insert n (Ico (m + 1) n) = Icc (m + 1) n := by
      ext r; simp only [mem_insert, mem_Ico, mem_Icc]; omega
    have hpair' : (∑ r ∈ Ico t m, #(ℱ # r)) + (∑ j ∈ Ico (m + 1) n, #(ℱ # j)) ≤
        ∑ j ∈ Ico (m + 1) n, n.choose j := by
      simpa [n, show n + t - m = m + 1 by omega] using
        sum_slice_pair_le_sum_choose (m := m) ht (by omega) (by omega) hℱ
    have hmid : #(ℱ # m) ≤ (n - 1).choose m :=
      card_slice_middle_le_choose_of_isTIntersecting ht htn hm hℱ
    rw [hsum_eq, ← h3, sum_insert (by simp), ← h1, sum_union h2, ← h0, sum_insert (by simp),
      ← h4, sum_insert (by simp)]
    omega

/-- Even-parity specialization of Katona's non-uniform `t`-intersection theorem. -/
theorem card_le_sum_choose_of_isTIntersecting_even
    {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ Fintype.card α) (heven : Even (Fintype.card α + t)) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #ℱ ≤ ∑ i ∈ Icc ((Fintype.card α + t) / 2) (Fintype.card α),
      (Fintype.card α).choose i := by
  simpa [katonaBound_of_even heven] using card_le_katonaBound_of_isTIntersecting ht htn hℱ

/-- Odd-parity specialization of Katona's non-uniform `t`-intersection theorem. -/
theorem card_le_sum_choose_add_choose_of_isTIntersecting_odd
    {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ Fintype.card α) (hodd : Odd (Fintype.card α + t)) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #ℱ ≤ (∑ i ∈ Icc ((Fintype.card α + t + 1) / 2) (Fintype.card α),
        (Fintype.card α).choose i) +
      (Fintype.card α - 1).choose ((Fintype.card α + t - 1) / 2) := by
  simpa [katonaBound_of_odd hodd] using card_le_katonaBound_of_isTIntersecting ht htn hℱ

end KatonaTheorem

/-! ### 3. Extremal families and sharpness witnesses -/

section ExtremalFamilies

/-- Katona's extremal `t`-intersecting family in the even case `Even (Fintype.card α + t)`:
all subsets `A : Finset α` of cardinality at least `(Fintype.card α + t) / 2`. -/
def katonaEvenFamily (α : Type*) [Fintype α] (t : ℕ) : Finset (Finset α) :=
  {A : Finset α | (Fintype.card α + t) / 2 ≤ #A}

/-- Definitional unfolding of `Finset.katonaEvenFamily`. -/
theorem katonaEvenFamily_def (α : Type*) [Fintype α] (t : ℕ) :
    katonaEvenFamily α t =
      ({A : Finset α | (Fintype.card α + t) / 2 ≤ #A} : Finset (Finset α)) := rfl

/-- Membership characterization for `Finset.katonaEvenFamily`. -/
@[simp, grind =] theorem mem_katonaEvenFamily {α : Type*} [Fintype α]
    {t : ℕ} {A : Finset α} :
    A ∈ katonaEvenFamily α t ↔ (Fintype.card α + t) / 2 ≤ #A := by
  simp [katonaEvenFamily_def]

/-- When `Even (Fintype.card α + t)`, `Finset.katonaEvenFamily α t` is `t`-intersecting. -/
theorem isTIntersecting_katonaEvenFamily {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (heven : Even (Fintype.card α + t)) :
    (katonaEvenFamily α t : Set (Finset α)).IsTIntersecting t := by
  intro A hA B hB
  rw [mem_coe, mem_katonaEvenFamily] at hA hB
  obtain ⟨m, hm⟩ := heven
  rw [show (Fintype.card α + t) / 2 = m by omega] at hA hB
  have hunion : #(A ∪ B) ≤ Fintype.card α := by simpa using (A ∪ B).card_le_univ
  have hcu := card_union_add_card_inter A B
  omega

/-- Exact cardinality of `Finset.katonaEvenFamily α t`. -/
theorem card_katonaEvenFamily (α : Type*) [Fintype α] (t : ℕ) :
    #(katonaEvenFamily α t) =
      ∑ i ∈ Icc ((Fintype.card α + t) / 2) (Fintype.card α), (Fintype.card α).choose i := by
  classical
  set n := Fintype.card α
  set m := (n + t) / 2
  have hbi : katonaEvenFamily α t = (Icc m n).biUnion fun i ↦ powersetCard i univ := by
    ext A
    simp only [mem_katonaEvenFamily, mem_biUnion, mem_Icc, mem_powersetCard_univ]
    exact ⟨fun h ↦ ⟨#A, ⟨h, by simpa [n] using A.card_le_univ⟩, rfl⟩,
      fun ⟨i, hi, heq⟩ ↦ heq ▸ hi.1⟩
  rw [hbi, card_biUnion]
  · exact sum_congr rfl fun i _ ↦ by rw [card_powersetCard, card_univ]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [disjoint_left]; intro A hAi hAj
    rw [mem_powersetCard_univ] at hAi hAj
    exact hij (hAi.symm.trans hAj)

/-- Katona's extremal `t`-intersecting family in the odd case `Odd (Fintype.card α + t)` with
excluded anchor `x₀ : α`: all subsets `A : Finset α` with
`(Fintype.card α + t - 1) / 2 ≤ #(A.erase x₀)`. -/
def katonaOddFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (t : ℕ) :
    Finset (Finset α) :=
  {A : Finset α | (Fintype.card α + t - 1) / 2 ≤ #(A.erase x₀)}

/-- Definitional unfolding of `Finset.katonaOddFamily`. -/
theorem katonaOddFamily_def {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (t : ℕ) :
    katonaOddFamily x₀ t =
      ({A : Finset α | (Fintype.card α + t - 1) / 2 ≤ #(A.erase x₀)} :
        Finset (Finset α)) := rfl

/-- Membership characterization for `Finset.katonaOddFamily`. -/
@[simp, grind =] theorem mem_katonaOddFamily {α : Type*} [Fintype α] [DecidableEq α]
    {x₀ : α} {t : ℕ} {A : Finset α} :
    A ∈ katonaOddFamily x₀ t ↔ (Fintype.card α + t - 1) / 2 ≤ #(A.erase x₀) := by
  simp [katonaOddFamily_def]

/-- When `Odd (Fintype.card α + t)`, `Finset.katonaOddFamily x₀ t` is `t`-intersecting. -/
theorem isTIntersecting_katonaOddFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α)
    {t : ℕ} (hodd : Odd (Fintype.card α + t)) :
    (katonaOddFamily x₀ t : Set (Finset α)).IsTIntersecting t := by
  intro A hA B hB
  rw [mem_coe, mem_katonaOddFamily] at hA hB
  obtain ⟨m, hm⟩ := hodd
  rw [show (Fintype.card α + t - 1) / 2 = m by omega] at hA hB
  have hsub : A.erase x₀ ∪ B.erase x₀ ⊆ univ.erase x₀ :=
    union_subset (erase_subset_erase x₀ (subset_univ A))
      (erase_subset_erase x₀ (subset_univ B))
  have hunion : #(A.erase x₀ ∪ B.erase x₀) ≤ Fintype.card α - 1 :=
    (card_le_card hsub).trans_eq (by rw [card_erase_of_mem (mem_univ x₀), card_univ])
  have hcu := card_union_add_card_inter (A.erase x₀) (B.erase x₀)
  have hinter_le : #(A.erase x₀ ∩ B.erase x₀) ≤ #(A ∩ B) :=
    card_le_card (inter_subset_inter (erase_subset x₀ A) (erase_subset x₀ B))
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨x₀⟩
  omega

/-- Exact cardinality of `Finset.katonaOddFamily x₀ t`. -/
theorem card_katonaOddFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (t : ℕ) :
    #(katonaOddFamily x₀ t) =
      (∑ i ∈ Icc ((Fintype.card α + t + 1) / 2) (Fintype.card α),
        (Fintype.card α).choose i) +
        (Fintype.card α - 1).choose ((Fintype.card α + t - 1) / 2) := by
  set n := Fintype.card α
  set m := (n + t - 1) / 2
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨x₀⟩
  rw [show (n + t + 1) / 2 = m + 1 by omega]
  let ℱ₀ : Finset (Finset α) := {A ∈ katonaOddFamily x₀ t | x₀ ∉ A}
  let ℱ₁ : Finset (Finset α) := {A ∈ katonaOddFamily x₀ t | x₀ ∈ A}
  have hpart : #ℱ₁ + #ℱ₀ = #(katonaOddFamily x₀ t) :=
    card_filter_add_card_filter_not (s := katonaOddFamily x₀ t) (fun A : Finset α ↦ x₀ ∈ A)
  have hbij₀₁ : #ℱ₁ = #ℱ₀ := by
    refine card_nbij' (fun A ↦ A.erase x₀) (fun B ↦ insert x₀ B) ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_coe, mem_filter, mem_katonaOddFamily] at hA
      rw [mem_coe, mem_filter, mem_katonaOddFamily, erase_idem]
      exact ⟨hA.1, notMem_erase x₀ A⟩
    · intro B hB
      rw [mem_coe, mem_filter, mem_katonaOddFamily] at hB
      rw [mem_coe, mem_filter, mem_katonaOddFamily, erase_insert hB.2]
      rw [erase_eq_of_notMem hB.2] at hB
      exact ⟨hB.1, mem_insert_self x₀ B⟩
    · intro A hA; rw [mem_coe, mem_filter] at hA; exact insert_erase hA.2
    · intro B hB; rw [mem_coe, mem_filter] at hB; exact erase_insert hB.2
  have hℱ₀_eq :
      ℱ₀ = (Icc m (n - 1)).biUnion fun j ↦ powersetCard j (univ.erase x₀) := by
    ext A
    simp only [ℱ₀, mem_filter, mem_katonaOddFamily, mem_biUnion, mem_Icc, mem_powersetCard,
      subset_erase, subset_univ, true_and]
    constructor
    · rintro ⟨hmA, hxA⟩
      rw [erase_eq_of_notMem hxA] at hmA
      refine ⟨#A, ⟨hmA, ?_⟩, hxA, rfl⟩
      have hcard := card_le_card (subset_erase.mpr ⟨subset_univ A, hxA⟩)
      rwa [card_erase_of_mem (mem_univ x₀), card_univ] at hcard
    · rintro ⟨j, hj, hxA, rfl⟩
      rw [erase_eq_of_notMem hxA]; exact ⟨hj.1, hxA⟩
  have hcard_ℱ₀ : #ℱ₀ = ∑ j ∈ Icc m (n - 1), (n - 1).choose j := by
    rw [hℱ₀_eq, card_biUnion]
    · exact sum_congr rfl fun j _ ↦ by
        rw [card_powersetCard, card_erase_of_mem (mem_univ x₀), card_univ]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [disjoint_left]; intro A hAi hAj
      rw [mem_powersetCard] at hAi hAj
      exact hij (hAi.2.symm.trans hAj.2)
  have hcomb : 2 * ∑ j ∈ Icc m (n - 1), (n - 1).choose j =
      (∑ i ∈ Icc (m + 1) n, n.choose i) + (n - 1).choose m := by
    by_cases hmn : n ≤ m
    · rw [Icc_eq_empty (by omega), Icc_eq_empty (by omega), sum_empty, sum_empty, mul_zero,
        zero_add, Nat.choose_eq_zero_of_lt (by omega : n - 1 < m)]
    · push Not at hmn
      have hsplit : ∑ j ∈ Icc m (n - 1), (n - 1).choose j =
          (n - 1).choose m + ∑ j ∈ Icc (m + 1) (n - 1), (n - 1).choose j := by
        have h3 : insert m (Icc (m + 1) (n - 1)) = Icc m (n - 1) := by
          ext j; simp only [mem_insert, mem_Icc]; omega
        rw [← h3, sum_insert (by simp)]
      have hshift : ∑ j ∈ Icc m (n - 1), (n - 1).choose j =
          ∑ i ∈ Icc (m + 1) n, (n - 1).choose (i - 1) := by
        refine sum_nbij' (fun j ↦ j + 1) (fun i ↦ i - 1) ?_ ?_ ?_ ?_ fun j _ ↦ by simp
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro i hi; rw [mem_Icc] at hi ⊢; omega
        · intro j _; omega
        · intro i hi; rw [mem_Icc] at hi; omega
      have hpad : ∑ j ∈ Icc (m + 1) (n - 1), (n - 1).choose j =
          ∑ i ∈ Icc (m + 1) n, (n - 1).choose i := by
        have h3 : insert n (Icc (m + 1) (n - 1)) = Icc (m + 1) n := by
          ext i; simp only [mem_insert, mem_Icc]; omega
        rw [← h3, sum_insert (by rw [mem_Icc]; omega),
          Nat.choose_eq_zero_of_lt (by omega : n - 1 < n), zero_add]
      have hpascal : ∑ i ∈ Icc (m + 1) n, ((n - 1).choose (i - 1) + (n - 1).choose i) =
          ∑ i ∈ Icc (m + 1) n, n.choose i := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mem_Icc] at hi
        have hp := Nat.choose_succ_succ (n - 1) (i - 1)
        simp only [Nat.succ_eq_add_one] at hp
        rw [show n - 1 + 1 = n by omega, show i - 1 + 1 = i by omega] at hp
        exact hp.symm
      calc 2 * ∑ j ∈ Icc m (n - 1), (n - 1).choose j
          = (∑ j ∈ Icc m (n - 1), (n - 1).choose j) +
              (∑ j ∈ Icc m (n - 1), (n - 1).choose j) := two_mul _
        _ = ((n - 1).choose m + ∑ j ∈ Icc (m + 1) (n - 1), (n - 1).choose j) +
              ∑ i ∈ Icc (m + 1) n, (n - 1).choose (i - 1) := by
          conv_lhs => arg 1; rw [hsplit]
          conv_lhs => arg 2; rw [hshift]
        _ = (n - 1).choose m +
              ∑ i ∈ Icc (m + 1) n, ((n - 1).choose (i - 1) + (n - 1).choose i) := by
          rw [hpad, add_assoc, add_comm (∑ i ∈ Icc (m + 1) n, _), ← sum_add_distrib]
        _ = (∑ i ∈ Icc (m + 1) n, n.choose i) + (n - 1).choose m := by
          rw [hpascal, add_comm]
  omega

end ExtremalFamilies

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity and sharpness witness for Katona's theorem in the even
case (`Fin 4`, `t = 2`): `Finset.katonaEvenFamily (Fin 4) 2` is `2`-intersecting of cardinality
`5 = Finset.katonaBound 4 2`, while not `3`-intersecting. -/
theorem exists_katona_even_witness_fin_four :
    let ℱ := Finset.katonaEvenFamily (Fin 4) 2
    Nontrivial (Fin 4) ∧ (ℱ : Set (Finset (Fin 4))).IsTIntersecting 2 ∧
      ¬ (ℱ : Set (Finset (Fin 4))).IsTIntersecting 3 ∧
      #ℱ = Finset.katonaBound (Fintype.card (Fin 4)) 2 ∧ #ℱ = 5 := by
  dsimp only
  have heven : Even (Fintype.card (Fin 4) + 2) := by decide
  have hcard : #(Finset.katonaEvenFamily (Fin 4) 2) = 5 := by
    rw [Finset.card_katonaEvenFamily, Fintype.card_fin]; decide
  have hbound : Finset.katonaBound (Fintype.card (Fin 4)) 2 = 5 := by
    rw [Finset.katonaBound_of_even heven, Fintype.card_fin]; decide
  refine ⟨inferInstance, Finset.isTIntersecting_katonaEvenFamily heven, ?_,
    hcard.trans hbound.symm, hcard⟩
  intro h3
  have hle := h3
    (mem_coe.mpr (mem_katonaEvenFamily.mpr (by decide : (Fintype.card (Fin 4) + 2) / 2 ≤
      #({0, 1, 2} : Finset (Fin 4)))))
    (mem_coe.mpr (mem_katonaEvenFamily.mpr (by decide : (Fintype.card (Fin 4) + 2) / 2 ≤
      #({0, 1, 3} : Finset (Fin 4)))))
  revert hle; decide

/-- Concrete `[Nontrivial]` non-vacuity and sharpness witness for Katona's theorem in the odd
case (`Fin 5`, `t = 2`, `x₀ = 0`): `Finset.katonaOddFamily (0 : Fin 5) 2` is `2`-intersecting of
cardinality `10 = Finset.katonaBound 5 2`, while not `3`-intersecting. -/
theorem exists_katona_odd_witness_fin_five :
    let ℱ := Finset.katonaOddFamily (0 : Fin 5) 2
    Nontrivial (Fin 5) ∧ (ℱ : Set (Finset (Fin 5))).IsTIntersecting 2 ∧
      ¬ (ℱ : Set (Finset (Fin 5))).IsTIntersecting 3 ∧
      #ℱ = Finset.katonaBound (Fintype.card (Fin 5)) 2 ∧ #ℱ = 10 := by
  dsimp only
  have hodd : Odd (Fintype.card (Fin 5) + 2) := by decide
  have hcard : #(Finset.katonaOddFamily (0 : Fin 5) 2) = 10 := by
    rw [Finset.card_katonaOddFamily, Fintype.card_fin]; decide
  have hbound : Finset.katonaBound (Fintype.card (Fin 5)) 2 = 10 := by
    rw [Finset.katonaBound_of_odd hodd, Fintype.card_fin]; decide
  refine ⟨inferInstance, Finset.isTIntersecting_katonaOddFamily 0 hodd, ?_,
    hcard.trans hbound.symm, hcard⟩
  intro h3
  have hle := h3
    (mem_coe.mpr (mem_katonaOddFamily.mpr (by decide : (Fintype.card (Fin 5) + 2 - 1) / 2 ≤
      #(({1, 2, 3} : Finset (Fin 5)).erase 0))))
    (mem_coe.mpr (mem_katonaOddFamily.mpr (by decide : (Fintype.card (Fin 5) + 2 - 1) / 2 ≤
      #(({1, 2, 4} : Finset (Fin 5)).erase 0))))
  revert hle; decide

end Witnesses

end Finset
