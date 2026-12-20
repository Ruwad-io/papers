-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/SetFamily/Shifting.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
-- License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`; any other change is marked `-- PORT:`.
module

public import Mathlib.Combinatorics.SetFamily.Compression.UV
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SetFamily.Shatter

import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Tactic.Ring

/-!
# Down-Compression, Coordinate Shifting, and Cross-Intersecting Families

This module develops fixed-point characterizations and shadow/weight monotonicity for elementwise
down-compressions, cross-intersecting and `t`-intersecting set families, elementary `(i, j)`
coordinate shifts, left-compression termination on `Fin n`, Kruskal–Katona cross-intersecting
bounds, the uniform cross-intersecting Erdős–Ko–Rado theorem on arbitrary finite types, and
enumeration and non-starness of Hilton–Milner families.

## Main declarations

- `Down.IsCompressed`, `Down.isLowerSet_iff_forall_isCompressed`,
  `Down.compression_eq_uvCompression`, `Down.shadow_compression_subset`,
  `Down.card_shadow_compression_le`, `Down.sum_card_compression_le`,
  `Down.sum_card_compression_eq_iff`, `Finset.exists_isLowerSet_card_eq`: down-compression fixed
  points, shadow/size monotonicity, and lower-set termination.
- `Set.CrossIntersecting`, `Set.CrossIntersecting.disjoint_map_compl`,
  `Set.CrossIntersecting.card_add_card_le`, `Set.CrossIntersecting.four_mul_card_mul_card_le`,
  `Finset.crossIntersecting_filter_mem`, `Finset.card_filter_mem_add_self`,
  `Finset.four_mul_card_filter_mem_sq`: cross-intersecting families and Boolean-algebra bounds.
- `Set.IsTIntersecting`, `Set.isTIntersecting_one_iff`,
  `Set.IsTIntersecting.two_mul_card_le_two_pow`: `t`-intersecting families of finite subsets.
- `Set.IsStarFamily`, `Finset.hiltonMilnerFamily`, `Finset.sized_hiltonMilnerFamily`,
  `Finset.intersecting_hiltonMilnerFamily`, `Finset.card_hiltonMilnerFamily`,
  `Finset.not_isStarFamily_hiltonMilnerFamily`: star-contained and Hilton–Milner families.
- `Finset.coordShift`, `Set.Sized.coordShift`, `Finset.le_card_inter_of_mem_coordShift`,
  `Set.IsTIntersecting.coordShift`, `Set.Intersecting.coordShift`,
  `Set.CrossIntersecting.coordShift`, `Finset.exists_leftCompressed`: elementary coordinate shifts
  and left-compression termination on `Fin n`.
- `Set.CrossIntersecting.disjoint_shadow_iterate_compls`,
  `Finset.card_add_card_shadow_iterate_compls_le_choose_fin`,
  `Finset.card_le_choose_sub_choose_of_crossIntersecting`,
  `Finset.min_card_le_choose_pred_of_sized_crossIntersecting`,
  `Finset.min_card_le_choose_pred_of_sized_of_crossIntersecting_coe`,
  `Finset.min_card_filter_powersetCard_eq_choose_pred`: Kruskal–Katona cross-intersecting bounds
  and the uniform cross-intersecting Erdős–Ko–Rado theorem.
-/

@[expose] public section

open Finset
open scoped FinsetFamily

/-! ### 1. Down-compression fixed points, shadow monotonicity, and lower-set termination -/

namespace Down
section DownCompression
variable {α : Type*} [DecidableEq α] {a : α} {𝒜 : Finset (Finset α)}

/-- Down-compressing the empty family along `a` yields the empty family. -/
@[simp] theorem compression_empty (a : α) : 𝓓 a (∅ : Finset (Finset α)) = ∅ := by
  ext s; simp [mem_compression]

/-- A finite family `𝒜` of finite subsets of `α` is `a`-down-compressed if `𝓓 a 𝒜 = 𝒜`. -/
def IsCompressed (a : α) (𝒜 : Finset (Finset α)) : Prop := 𝓓 a 𝒜 = 𝒜

/-- Definitional unfolding of `Down.IsCompressed`. -/
theorem isCompressed_def (a : α) (𝒜 : Finset (Finset α)) : IsCompressed a 𝒜 = (𝓓 a 𝒜 = 𝒜) := rfl

/-- Characterization of `Down.IsCompressed` as a fixed point of `𝓓 a`. -/
@[grind =] theorem isCompressed_iff : IsCompressed a 𝒜 ↔ 𝓓 a 𝒜 = 𝒜 := Iff.rfl

/-- Rewriting projection for `Down.IsCompressed`. -/
protected theorem IsCompressed.eq (h : IsCompressed a 𝒜) : 𝓓 a 𝒜 = 𝒜 := h

/-- The empty family is `a`-down-compressed for every element `a`. -/
@[simp] theorem isCompressed_empty (a : α) : IsCompressed a (∅ : Finset (Finset α)) :=
  compression_empty a

/-- Applying `a`-down-compression produces an `a`-down-compressed family. -/
@[simp] theorem isCompressed_compression (a : α) (𝒜 : Finset (Finset α)) :
    IsCompressed a (𝓓 a 𝒜) := compression_idem a 𝒜

/-- A family `𝒜` is `a`-down-compressed iff removing `a` from any member keeps it in `𝒜`. -/
theorem isCompressed_iff_forall_erase_mem :
    IsCompressed a 𝒜 ↔ ∀ ⦃A⦄, A ∈ 𝒜 → A.erase a ∈ 𝒜 := by
  rw [isCompressed_iff]
  refine ⟨fun h A hA ↦ h ▸ erase_mem_compression hA, fun h ↦ ?_⟩
  ext s; rw [mem_compression]
  refine ⟨?_, fun hs ↦ Or.inl ⟨hs, h hs⟩⟩
  rintro (hs | ⟨hs, hins⟩)
  · exact hs.1
  · have hmem : (insert a s).erase a ∈ 𝒜 := h hins
    by_cases ha : a ∈ s
    · rw [insert_eq_of_mem ha] at hins; exact (hs hins).elim
    · rw [erase_insert ha] at hmem; exact (hs hmem).elim

/-- Every downward-closed finite set family is `a`-down-compressed along every coordinate `a`. -/
theorem _root_.IsLowerSet.isCompressed (h𝒜 : IsLowerSet (𝒜 : Set (Finset α))) (a : α) :
    IsCompressed a 𝒜 :=
  isCompressed_iff_forall_erase_mem.mpr fun _A hA ↦ h𝒜 (erase_subset a _) hA

/-- A finite family `𝒜` is downward-closed (`IsLowerSet`) iff `𝓓 a 𝒜 = 𝒜` for all `a : α`. -/
theorem isLowerSet_iff_forall_isCompressed :
    IsLowerSet (𝒜 : Set (Finset α)) ↔ ∀ a : α, IsCompressed a 𝒜 := by
  refine ⟨fun h a ↦ h.isCompressed a, fun h ↦ ?_⟩
  have herase : ∀ a : α, ∀ ⦃A⦄, A ∈ 𝒜 → A.erase a ∈ 𝒜 :=
    fun a ↦ isCompressed_iff_forall_erase_mem.mp (h a)
  suffices hstep : ∀ (k : ℕ) {A B : Finset α}, B ⊆ A → #(A \ B) = k → A ∈ 𝒜 → B ∈ 𝒜 from
    fun A B hBA hA ↦ hstep #(A \ B) hBA rfl hA
  intro k; induction k with
  | zero =>
    intro A B hBA hcard hA
    rwa [Subset.antisymm hBA (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hcard))]
  | succ k ih =>
    intro A B hBA hcard hA
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #(A \ B))
    have hcard' : #(A.erase a \ B) = k := by
      rw [erase_sdiff_comm, card_erase_of_mem ha, hcard, Nat.add_sub_cancel]
    exact ih (subset_erase.mpr ⟨hBA, (mem_sdiff.mp ha).2⟩) hcard' (herase a hA)

private lemma uvCompress_empty_singleton (a : α) (s : Finset α) :
    UV.compress ∅ {a} s = s.erase a := by
  rw [UV.compress]
  split_ifs with h
  · simp [sdiff_singleton_eq_erase]
  · simp only [disjoint_empty_left, singleton_subset_iff, true_and] at h
    exact (erase_eq_of_notMem h).symm

/-- Elementwise `a`-down-compression coincides with `(∅, {a})`-compression. -/
theorem compression_eq_uvCompression (a : α) (𝒜 : Finset (Finset α)) :
    𝓓 a 𝒜 = UV.compression ∅ {a} 𝒜 := by
  ext s; simp only [mem_compression, UV.mem_compression, uvCompress_empty_singleton]
  refine or_congr_right (and_congr_right fun hs ↦ ⟨fun hins ↦ ?_, ?_⟩)
  · have ha : a ∉ s := fun ha ↦ hs (by rwa [← insert_eq_of_mem ha])
    exact ⟨insert a s, hins, erase_insert ha⟩
  · rintro ⟨b, hb, rfl⟩
    have ha : a ∈ b := erase_ne_self.mp fun heq ↦ hs (by rw [heq]; exact hb)
    rwa [insert_erase ha]

/-- Shadow inclusion under `a`-down-compression: `∂ (𝓓 a 𝒜) ⊆ 𝓓 a (∂ 𝒜)`. -/
theorem shadow_compression_subset (a : α) (𝒜 : Finset (Finset α)) : ∂ (𝓓 a 𝒜) ⊆ 𝓓 a (∂ 𝒜) := by
  rw [compression_eq_uvCompression, compression_eq_uvCompression]
  exact UV.shadow_compression_subset_compression_shadow ∅ {a} (by simp)

/-- Shadow cardinality does not increase under `a`-down-compression: `#(∂ (𝓓 a 𝒜)) ≤ #(∂ 𝒜)`. -/
theorem card_shadow_compression_le (a : α) (𝒜 : Finset (Finset α)) : #(∂ (𝓓 a 𝒜)) ≤ #(∂ 𝒜) :=
  (card_le_card (shadow_compression_subset a 𝒜)).trans (card_compression a (∂ 𝒜)).le

/-- Exact total-cardinality drop under `a`-down-compression: the sum of member sizes decreases by
`#{A ∈ 𝒜 | A.erase a ∉ 𝒜}`. -/
theorem sum_card_compression_add_card_filter (a : α) (𝒜 : Finset (Finset α)) :
    (∑ B ∈ 𝓓 a 𝒜, #B) + #{A ∈ 𝒜 | A.erase a ∉ 𝒜} = ∑ A ∈ 𝒜, #A := by
  have hmem : ∀ A ∈ {A ∈ 𝒜 | A.erase a ∉ 𝒜}, a ∈ A := fun A hA ↦ by
    rw [mem_filter] at hA
    exact erase_ne_self.mp fun heq ↦ hA.2 (by rw [heq]; exact hA.1)
  have hinj : Set.InjOn (fun s : Finset α ↦ s.erase a) ↑{A ∈ 𝒜 | A.erase a ∉ 𝒜} :=
    (erase_injOn' a).mono fun s hs ↦ hmem s hs
  rw [compression, sum_disjUnion, filter_image, sum_image hinj, add_assoc]
  have hmov : (∑ x ∈ {A ∈ 𝒜 | A.erase a ∉ 𝒜}, #(x.erase a)) + #{A ∈ 𝒜 | A.erase a ∉ 𝒜} =
      ∑ x ∈ {A ∈ 𝒜 | A.erase a ∉ 𝒜}, #x := by
    rw [card_eq_sum_ones {A ∈ 𝒜 | A.erase a ∉ 𝒜}, ← sum_add_distrib]
    exact sum_congr rfl fun x hx ↦ card_erase_add_one (hmem x hx)
  rw [hmov, ← sum_union (disjoint_filter_filter_not 𝒜 𝒜 (fun s ↦ s.erase a ∈ 𝒜)),
    filter_union_filter_not_eq]

/-- Total member-size monotonicity under `a`-down-compression: `∑ B ∈ 𝓓 a 𝒜, #B ≤ ∑ A ∈ 𝒜, #A`. -/
theorem sum_card_compression_le (a : α) (𝒜 : Finset (Finset α)) :
    ∑ B ∈ 𝓓 a 𝒜, #B ≤ ∑ A ∈ 𝒜, #A :=
  Nat.le.intro (sum_card_compression_add_card_filter a 𝒜)

/-- Equality holds in `∑ B ∈ 𝓓 a 𝒜, #B ≤ ∑ A ∈ 𝒜, #A` iff `𝒜` is `a`-down-compressed. -/
theorem sum_card_compression_eq_iff :
    (∑ B ∈ 𝓓 a 𝒜, #B = ∑ A ∈ 𝒜, #A) ↔ IsCompressed a 𝒜 := by
  have hid := sum_card_compression_add_card_filter a 𝒜
  rw [isCompressed_iff_forall_erase_mem]
  refine ⟨fun heq A hA ↦ ?_, fun hall ↦ ?_⟩
  · have hzero : #{B ∈ 𝒜 | B.erase a ∉ 𝒜} = 0 := by omega
    rw [Finset.card_eq_zero, filter_eq_empty_iff] at hzero
    exact not_not.mp (hzero hA)
  · have hempty : {B ∈ 𝒜 | B.erase a ∉ 𝒜} = ∅ :=
      filter_eq_empty_iff.mpr fun B hB hnot ↦ hnot (hall hB)
    rwa [hempty, card_empty, add_zero] at hid

/-- Whenever `𝒜` is not `a`-down-compressed, `𝓓 a 𝒜` strictly decreases `∑ A ∈ 𝒜, #A`. -/
theorem sum_card_compression_lt_of_not_isCompressed (h : ¬ IsCompressed a 𝒜) :
    ∑ B ∈ 𝓓 a 𝒜, #B < ∑ A ∈ 𝒜, #A :=
  lt_of_le_of_ne (sum_card_compression_le a 𝒜) (mt sum_card_compression_eq_iff.mp h)

end DownCompression
end Down

namespace Finset

/-- Iterated down-compression terminates at a downward-closed family `ℬ` of the same cardinality as
`𝒜` with no larger shadow, shatterer, Vapnik–Chervonenkis dimension, or total member size. -/
theorem exists_isLowerSet_card_eq {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) :
    ∃ ℬ : Finset (Finset α), IsLowerSet (ℬ : Set (Finset α)) ∧ #ℬ = #𝒜 ∧ #(∂ ℬ) ≤ #(∂ 𝒜) ∧
      ℬ.shatterer ⊆ 𝒜.shatterer ∧ ℬ.vcDim ≤ 𝒜.vcDim ∧ ∑ B ∈ ℬ, #B ≤ ∑ A ∈ 𝒜, #A := by
  let w := ∑ A ∈ 𝒜, #A
  have hw : ∑ A ∈ 𝒜, #A = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing 𝒜 with
  | ind w ih =>
    by_cases hlow : IsLowerSet (𝒜 : Set (Finset α))
    · exact ⟨𝒜, hlow, rfl, le_rfl, Subset.rfl, le_rfl, le_rfl⟩
    · rw [Down.isLowerSet_iff_forall_isCompressed] at hlow; push Not at hlow
      obtain ⟨a, ha⟩ := hlow
      have hlt : ∑ B ∈ 𝓓 a 𝒜, #B < w := hw ▸ Down.sum_card_compression_lt_of_not_isCompressed ha
      obtain ⟨ℬ, hℬlow, hℬcard, hℬshad, hℬshat, hℬvc, hℬsum⟩ := ih _ hlt (𝓓 a 𝒜) rfl
      exact ⟨ℬ, hℬlow, hℬcard.trans (Down.card_compression a 𝒜),
        hℬshad.trans (Down.card_shadow_compression_le a 𝒜),
        hℬshat.trans (shatterer_compress_subset_shatterer a 𝒜),
        hℬvc.trans (vcDim_compress_le a 𝒜), hℬsum.trans (Down.sum_card_compression_le a 𝒜)⟩

end Finset

/-! ### 2. Cross-intersecting, `t`-intersecting, and star-contained families -/

namespace Set
section CrossIntersecting
variable {α : Type*} [SemilatticeInf α] [OrderBot α] {s s₁ s₂ t t₁ t₂ : Set α}

/-- Two subsets `s` and `t` of a meet-semilattice with bottom are *cross-intersecting* if no
`a ∈ s` and `b ∈ t` are disjoint. -/
def CrossIntersecting (s t : Set α) : Prop := ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ t → ¬ Disjoint a b

/-- Definitional unfolding of `Set.CrossIntersecting`. -/
theorem crossIntersecting_def (s t : Set α) :
    CrossIntersecting s t = (∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ t → ¬ Disjoint a b) := rfl

/-- Explicit pairwise characterization of `Set.CrossIntersecting`. -/
@[grind =] theorem crossIntersecting_iff :
    CrossIntersecting s t ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ t → ¬ Disjoint a b := Iff.rfl

/-- Symmetry of `Set.CrossIntersecting`. -/
theorem CrossIntersecting.symm (h : CrossIntersecting s t) : CrossIntersecting t s :=
  fun _b hb _a ha hba ↦ h ha hb hba.symm

/-- Commutativity equivalence for `Set.CrossIntersecting`. -/
theorem crossIntersecting_comm : CrossIntersecting s t ↔ CrossIntersecting t s :=
  ⟨CrossIntersecting.symm, CrossIntersecting.symm⟩

/-- Simultaneous downward monotonicity of `Set.CrossIntersecting` in both arguments. -/
theorem CrossIntersecting.mono (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) (h : CrossIntersecting s₂ t₂) :
    CrossIntersecting s₁ t₁ := fun _a ha _b hb ↦ h (hs ha) (ht hb)

/-- Left downward monotonicity of `Set.CrossIntersecting`. -/
theorem CrossIntersecting.mono_left (hs : s₁ ⊆ s₂) (h : CrossIntersecting s₂ t) :
    CrossIntersecting s₁ t := h.mono hs Subset.rfl

/-- Right downward monotonicity of `Set.CrossIntersecting`. -/
theorem CrossIntersecting.mono_right (ht : t₁ ⊆ t₂) (h : CrossIntersecting s t₂) :
    CrossIntersecting s t₁ := h.mono Subset.rfl ht

/-- A family is cross-intersecting with itself iff it is intersecting. -/
@[simp] theorem crossIntersecting_self_iff : CrossIntersecting s s ↔ s.Intersecting := Iff.rfl

/-- The empty family is vacuously cross-intersecting on the left with any family `t`. -/
@[simp] theorem crossIntersecting_empty_left (t : Set α) : CrossIntersecting ∅ t :=
  fun _ ↦ False.elim

/-- The empty family is vacuously cross-intersecting on the right with any family `s`. -/
@[simp] theorem crossIntersecting_empty_right (s : Set α) : CrossIntersecting s ∅ :=
  fun _ _ _ ↦ False.elim

end CrossIntersecting

section CrossIntersectingBooleanAlgebra
variable {α : Type*} [BooleanAlgebra α]

/-- In a Boolean algebra, if `𝒜` and `ℬ` are cross-intersecting finite families, then `𝒜` is
disjoint from the elementwise complement image of `ℬ`. -/
theorem CrossIntersecting.disjoint_map_compl {𝒜 ℬ : Finset α}
    (h : CrossIntersecting (𝒜 : Set α) (ℬ : Set α)) :
    Disjoint 𝒜 (ℬ.map ⟨compl, compl_injective⟩) := by
  rw [Finset.disjoint_left]; rintro a ha hbc
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hbc; exact h ha hb disjoint_compl_left

/-- In a finite Boolean algebra `α`, cross-intersecting families `𝒜, ℬ : Finset α` satisfy
`#𝒜 + #ℬ ≤ Fintype.card α`. -/
theorem CrossIntersecting.card_add_card_le [Fintype α] {𝒜 ℬ : Finset α}
    (h : CrossIntersecting (𝒜 : Set α) (ℬ : Set α)) : #𝒜 + #ℬ ≤ Fintype.card α := by
  refine (𝒜.disjUnion (ℬ.map ⟨compl, compl_injective⟩) h.disjoint_map_compl).card_le_univ.trans_eq'
    ?_
  rw [card_disjUnion, card_map]

/-- In a finite Boolean algebra `α`, cross-intersecting families `𝒜, ℬ : Finset α` satisfy
`4 * #𝒜 * #ℬ ≤ Fintype.card α ^ 2`. -/
theorem CrossIntersecting.four_mul_card_mul_card_le [Fintype α] {𝒜 ℬ : Finset α}
    (h : CrossIntersecting (𝒜 : Set α) (ℬ : Set α)) : 4 * #𝒜 * #ℬ ≤ Fintype.card α ^ 2 := by
  have hsum : #𝒜 + #ℬ ≤ Fintype.card α := h.card_add_card_le
  have hamgm : ∀ {x y : ℕ}, x ≤ y → 4 * x * y ≤ (x + y) ^ 2 := fun {x y} hxy ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    exact Nat.le.intro (by ring : 4 * x * (x + d) + d ^ 2 = (x + (x + d)) ^ 2)
  rcases le_total #𝒜 #ℬ with hab | hba
  · exact (hamgm hab).trans (Nat.pow_le_pow_left hsum 2)
  · rw [Nat.mul_right_comm]; rw [add_comm] at hsum
    exact (hamgm hba).trans (Nat.pow_le_pow_left hsum 2)

end CrossIntersectingBooleanAlgebra

section IsTIntersecting
variable {α : Type*} [DecidableEq α] {t t₁ t₂ : ℕ} {𝒜 ℬ : Set (Finset α)}

/-- A family `𝒜` of finite subsets of `α` is `t`-intersecting if `t ≤ #(A ∩ B)` for all
`A, B ∈ 𝒜`. -/
def IsTIntersecting (t : ℕ) (𝒜 : Set (Finset α)) : Prop :=
  ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ 𝒜 → t ≤ #(A ∩ B)

/-- Definitional unfolding of `Set.IsTIntersecting`. -/
theorem isTIntersecting_def (t : ℕ) (𝒜 : Set (Finset α)) :
    IsTIntersecting t 𝒜 = (∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ 𝒜 → t ≤ #(A ∩ B)) := rfl

/-- Explicit pairwise intersection-cardinality characterization of `Set.IsTIntersecting`. -/
@[grind =] theorem isTIntersecting_iff :
    IsTIntersecting t 𝒜 ↔ ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ 𝒜 → t ≤ #(A ∩ B) := Iff.rfl

/-- Every family of finite sets is `0`-intersecting. -/
@[simp] theorem isTIntersecting_zero (𝒜 : Set (Finset α)) : 𝒜.IsTIntersecting 0 :=
  fun _ _ _ _ ↦ Nat.zero_le _

/-- `1`-intersection coincides with `Set.Intersecting`. -/
@[simp] theorem isTIntersecting_one_iff : 𝒜.IsTIntersecting 1 ↔ 𝒜.Intersecting :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    Nat.one_le_iff_ne_zero.trans
      (Finset.card_ne_zero.trans Finset.not_disjoint_iff_nonempty_inter.symm)

/-- The empty family of finite sets is vacuously `t`-intersecting for every `t : ℕ`. -/
@[simp] theorem isTIntersecting_empty (t : ℕ) : (∅ : Set (Finset α)).IsTIntersecting t :=
  fun _ ↦ False.elim

/-- Antitonicity of `Set.IsTIntersecting` in the threshold `t`. -/
theorem IsTIntersecting.anti_left (ht : t₁ ≤ t₂) (h𝒜 : 𝒜.IsTIntersecting t₂) :
    𝒜.IsTIntersecting t₁ := fun _A hA _B hB ↦ ht.trans (h𝒜 hA hB)

/-- Downward monotonicity of `Set.IsTIntersecting` in the set family. -/
theorem IsTIntersecting.mono_right (hℬ𝒜 : ℬ ⊆ 𝒜) (h𝒜 : 𝒜.IsTIntersecting t) :
    ℬ.IsTIntersecting t := fun _A hA _B hB ↦ h𝒜 (hℬ𝒜 hA) (hℬ𝒜 hB)

/-- Every `t`-intersecting family with `1 ≤ t` is intersecting. -/
theorem IsTIntersecting.intersecting (ht : 1 ≤ t) (h𝒜 : 𝒜.IsTIntersecting t) : 𝒜.Intersecting :=
  isTIntersecting_one_iff.mp (h𝒜.anti_left ht)

/-- On a finite ground type `α`, every `t`-intersecting family `𝒜 : Finset (Finset α)` with `1 ≤ t`
satisfies `2 * #𝒜 ≤ 2 ^ Fintype.card α`. -/
theorem IsTIntersecting.two_mul_card_le_two_pow [Fintype α] {𝒜 : Finset (Finset α)} (ht : 1 ≤ t)
    (h𝒜 : (𝒜 : Set (Finset α)).IsTIntersecting t) : 2 * #𝒜 ≤ 2 ^ Fintype.card α :=
  ((h𝒜.intersecting ht).card_le).trans_eq Fintype.card_finset

end IsTIntersecting

section IsStarFamily

/-- A family `𝒜` of membership-equipped objects over `α` (such as `Set (Set α)` or
`Set (Finset α)`) is a *star-contained family* if some `x₀ : α` belongs to every `A ∈ 𝒜`. -/
def IsStarFamily {α γ : Type*} [Membership α γ] (𝒜 : Set γ) : Prop :=
  ∃ x₀ : α, ∀ ⦃A⦄, A ∈ 𝒜 → x₀ ∈ A

/-- Definitional unfolding of `Set.IsStarFamily`. -/
theorem isStarFamily_def {α γ : Type*} [Membership α γ] (𝒜 : Set γ) :
    IsStarFamily 𝒜 = (∃ x₀ : α, ∀ ⦃A⦄, A ∈ 𝒜 → x₀ ∈ A) := rfl

/-- Explicit existential characterization of `Set.IsStarFamily`. -/
@[grind =] theorem isStarFamily_iff {α γ : Type*} [Membership α γ] {𝒜 : Set γ} :
    IsStarFamily 𝒜 ↔ ∃ x₀ : α, ∀ ⦃A⦄, A ∈ 𝒜 → x₀ ∈ A := Iff.rfl

/-- The empty family is star-contained if and only if the ground type `α` is nonempty. -/
@[simp] theorem isStarFamily_empty {α γ : Type*} [Membership α γ] :
    (∅ : Set γ).IsStarFamily ↔ Nonempty α := by simp [IsStarFamily]

/-- A singleton family `{A}` is star-contained if and only if `A` has a member in `α`. -/
@[simp] theorem isStarFamily_singleton {α γ : Type*} [Membership α γ] {A : γ} :
    ({A} : Set γ).IsStarFamily ↔ ∃ x₀ : α, x₀ ∈ A := by simp [IsStarFamily]

/-- Downward monotonicity of `Set.IsStarFamily`. -/
theorem IsStarFamily.mono {α γ : Type*} [Membership α γ] {𝒜 ℬ : Set γ} (h : 𝒜 ⊆ ℬ)
    (hℬ : ℬ.IsStarFamily) : 𝒜.IsStarFamily :=
  let ⟨x₀, hx₀⟩ := hℬ; ⟨x₀, fun _A hA ↦ hx₀ (h hA)⟩

/-- Every star-contained family in `Set (Set α)` is intersecting. -/
theorem IsStarFamily.intersecting {α : Type*} {𝒜 : Set (Set α)} (h𝒜 : 𝒜.IsStarFamily) :
    𝒜.Intersecting :=
  let ⟨x₀, hx₀⟩ := h𝒜; fun _A hA _B hB ↦ Set.not_disjoint_iff.mpr ⟨x₀, hx₀ hA, hx₀ hB⟩

/-- Every star-contained family in `Set (Finset α)` is intersecting. -/
theorem IsStarFamily.intersecting_finset {α : Type*} [DecidableEq α] {𝒜 : Set (Finset α)}
    (h𝒜 : 𝒜.IsStarFamily) : 𝒜.Intersecting :=
  let ⟨x₀, hx₀⟩ := h𝒜; fun _A hA _B hB ↦ Finset.not_disjoint_iff.mpr ⟨x₀, hx₀ hA, hx₀ hB⟩

end IsStarFamily
end Set

namespace Finset
section BooleanCubeSharpness
variable {X : Type*} [DecidableEq X] [Fintype X]

/-- On `Finset X`, the principal star `{A : Finset X | x₀ ∈ A}` is self-cross-intersecting. -/
theorem crossIntersecting_filter_mem (x₀ : X) :
    Set.CrossIntersecting (({A : Finset X | x₀ ∈ A} : Finset (Finset X)) : Set (Finset X))
      (({A : Finset X | x₀ ∈ A} : Finset (Finset X)) : Set (Finset X)) := by
  intro A hA B hB; rw [mem_coe, mem_filter] at hA hB; exact not_disjoint_iff.mpr ⟨x₀, hA.2, hB.2⟩

/-- Sharpness of `Set.CrossIntersecting.card_add_card_le` on `Finset X`: for any `x₀ : X`, taking
`𝒜 = ℬ = {A : Finset X | x₀ ∈ A}` achieves `#𝒜 + #𝒜 = 2 ^ Fintype.card X`. -/
theorem card_filter_mem_add_self (x₀ : X) :
    #({A : Finset X | x₀ ∈ A} : Finset (Finset X)) +
      #({A : Finset X | x₀ ∈ A} : Finset (Finset X)) = 2 ^ Fintype.card X := by
  have hcompl : #({A : Finset X | x₀ ∈ A} : Finset (Finset X)) =
      #({A : Finset X | x₀ ∉ A} : Finset (Finset X)) := by
    refine card_nbij' compl compl ?_ ?_ (fun A _ ↦ compl_compl A) (fun A _ ↦ compl_compl A)
    · intro A hA; rw [mem_coe, mem_filter] at hA ⊢
      exact ⟨mem_univ _, mem_compl.not.mpr (not_not.mpr hA.2)⟩
    · intro A hA; rw [mem_coe, mem_filter] at hA ⊢
      exact ⟨mem_univ _, mem_compl.mpr hA.2⟩
  calc
    #({A : Finset X | x₀ ∈ A} : Finset (Finset X)) + #({A : Finset X | x₀ ∈ A} : Finset (Finset X))
        = #({A : Finset X | x₀ ∈ A} : Finset (Finset X)) +
            #({A : Finset X | x₀ ∉ A} : Finset (Finset X)) := by rw [← hcompl]
    _ = #(univ : Finset (Finset X)) :=
          card_filter_add_card_filter_not (s := univ) (fun A : Finset X ↦ x₀ ∈ A)
    _ = 2 ^ Fintype.card X := by rw [card_univ, Fintype.card_finset]

/-- Sharpness of `Set.CrossIntersecting.four_mul_card_mul_card_le` on `Finset X`: for any `x₀ : X`,
`4 * #{A : Finset X | x₀ ∈ A} * #{A : Finset X | x₀ ∈ A} = (2 ^ Fintype.card X) ^ 2`. -/
theorem four_mul_card_filter_mem_sq (x₀ : X) :
    4 * #({A : Finset X | x₀ ∈ A} : Finset (Finset X)) *
      #({A : Finset X | x₀ ∈ A} : Finset (Finset X)) = (2 ^ Fintype.card X) ^ 2 := by
  have hsum := card_filter_mem_add_self x₀
  set c := #({A : Finset X | x₀ ∈ A} : Finset (Finset X))
  calc 4 * c * c = (c + c) ^ 2 := by ring
    _ = (2 ^ Fintype.card X) ^ 2 := by rw [hsum]

end BooleanCubeSharpness

/-! ### 3. Coordinate shifting and left-compression termination -/

section CoordShift
variable {α : Type*} [DecidableEq α]

/-- The elementary `(i, j)`-coordinate shift `UV.compression {i} {j} 𝒜` of a finite set family. -/
def coordShift (i j : α) (𝒜 : Finset (Finset α)) : Finset (Finset α) := UV.compression {i} {j} 𝒜

/-- Definitional unfolding of `Finset.coordShift`. -/
theorem coordShift_def (i j : α) (𝒜 : Finset (Finset α)) :
    coordShift i j 𝒜 = UV.compression {i} {j} 𝒜 := rfl

private lemma uvCompress_singleton_singleton (i j : α) (A : Finset α) :
    UV.compress {i} {j} A = if i ∉ A ∧ j ∈ A then insert i (A.erase j) else A := by
  rw [UV.compress]
  have hcond : (Disjoint {i} A ∧ ({j} : Finset α) ≤ A) ↔ (i ∉ A ∧ j ∈ A) := by simp
  by_cases h : i ∉ A ∧ j ∈ A
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
    have hij : i ≠ j := fun heq ↦ h.1 (heq ▸ h.2)
    ext x; simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    exact ⟨fun ⟨hx, hxj⟩ ↦ hx.elim (fun hxA ↦ Or.inr ⟨hxj, hxA⟩) Or.inl,
      fun hx ↦ hx.elim (fun hxi ↦ ⟨Or.inr hxi, hxi ▸ hij⟩) fun ⟨hxj, hxA⟩ ↦ ⟨Or.inl hxA, hxj⟩⟩
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

/-- Membership characterization for `coordShift i j 𝒜` in terms of `insert` and `erase`. -/
theorem mem_coordShift {i j : α} {𝒜 : Finset (Finset α)} {A : Finset α} :
    A ∈ coordShift i j 𝒜 ↔ (A ∈ 𝒜 ∧ (i ∉ A → j ∈ A → insert i (A.erase j) ∈ 𝒜)) ∨
      (A ∉ 𝒜 ∧ i ∈ A ∧ j ∉ A ∧ insert j (A.erase i) ∈ 𝒜) := by
  rw [coordShift_def, UV.mem_compression, uvCompress_singleton_singleton]
  refine or_congr (and_congr_right fun hA ↦ ?_) (and_congr_right fun hA ↦ ⟨?_, ?_⟩)
  · split_ifs with h
    · exact ⟨fun hmem _ _ ↦ hmem, fun himp ↦ himp h.1 h.2⟩
    · simp only [not_and] at h; exact ⟨fun _ hi hj ↦ (h hi hj).elim, fun _ ↦ hA⟩
  · rintro ⟨B, hB, hcomp⟩
    rw [uvCompress_singleton_singleton] at hcomp
    split_ifs at hcomp with h
    · subst hcomp
      have hij : i ≠ j := fun heq ↦ h.1 (heq ▸ h.2)
      refine ⟨mem_insert_self _ _, by simp [hij.symm], ?_⟩
      rwa [erase_insert (mt mem_of_mem_erase h.1), insert_erase h.2]
    · subst hcomp; exact (hA hB).elim
  · rintro ⟨hi, hj, hins⟩
    have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
    refine ⟨insert j (A.erase i), hins, ?_⟩
    rw [uvCompress_singleton_singleton, ite_eq_left ⟨by simp [hij], mem_insert_self _ _⟩,
      erase_insert (mt mem_of_mem_erase hj), insert_erase hi]

/-- Elementary `(i, j)`-coordinate shifting maps the empty family to the empty family. -/
@[simp] theorem coordShift_empty (i j : α) : coordShift i j (∅ : Finset (Finset α)) = ∅ := by
  ext A; simp [mem_coordShift]

/-- Elementary `(i, i)`-coordinate shifting leaves every set family unchanged. -/
@[simp] theorem coordShift_self (i : α) (𝒜 : Finset (Finset α)) : coordShift i i 𝒜 = 𝒜 := by
  rw [coordShift_def, UV.compression_self]

/-- Elementary `(i, j)`-coordinate shifting is idempotent. -/
@[simp] theorem coordShift_idem (i j : α) (𝒜 : Finset (Finset α)) :
    coordShift i j (coordShift i j 𝒜) = coordShift i j 𝒜 := by
  rw [coordShift_def, coordShift_def, UV.compression_idem]

/-- Elementary `(i, j)`-coordinate shifting preserves family cardinality. -/
@[simp] theorem card_coordShift (i j : α) (𝒜 : Finset (Finset α)) : #(coordShift i j 𝒜) = #𝒜 := by
  rw [coordShift_def, UV.card_compression]

/-- Elementary `(i, j)`-coordinate shifting preserves `Set.Sized r` for all `i, j : α`. -/
theorem _root_.Set.Sized.coordShift {r : ℕ} {i j : α} {𝒜 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) : (Finset.coordShift i j 𝒜 : Set (Finset α)).Sized r := by
  rw [coordShift_def]; exact h𝒜.uvCompression (by simp)

private lemma insert_erase_mem_of_mem_coordShift {i j : α} {ℬ : Finset (Finset α)} {B' : Finset α}
    (hB' : B' ∈ coordShift i j ℬ) (hi : i ∉ B') (hj : j ∈ B') : insert i (B'.erase j) ∈ ℬ := by
  rcases mem_coordShift.mp hB' with ⟨_, hfix⟩ | ⟨_, hi', _⟩
  · exact hfix hi hj
  · exact (hi hi').elim

private lemma le_card_inter_coordShift_of_notMem_left {i j : α} (hij : i ≠ j) {t : ℕ}
    {𝒜 ℬ : Finset (Finset α)} (h : ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → t ≤ #(A ∩ B))
    {A' B' : Finset α} (hA' : A' ∈ coordShift i j 𝒜) (hA'not : A' ∉ 𝒜)
    (hB' : B' ∈ coordShift i j ℬ) (hB'mem : B' ∈ ℬ) : t ≤ #(A' ∩ B') := by
  rcases mem_coordShift.mp hA' with ⟨hA'in, _⟩ | ⟨_, hiA', hjA', hA⟩
  · exact (hA'not hA'in).elim
  by_cases hjB' : j ∈ B'
  · by_cases hiB' : i ∈ B'
    · have hj_not : j ∉ A'.erase i ∩ B' := fun hm ↦ hjA' (mem_of_mem_erase (mem_inter.mp hm).1)
      have hi_not : i ∉ A'.erase i ∩ B' := fun hm ↦ notMem_erase i A' (mem_inter.mp hm).1
      have hcardA : #(insert j (A'.erase i) ∩ B') = #(A'.erase i ∩ B') + 1 := by
        rw [insert_inter_of_mem hjB', card_insert_of_notMem hj_not]
      have hcardA' : #(A' ∩ B') = #(A'.erase i ∩ B') + 1 := by
        conv_lhs => rw [← insert_erase hiA']
        rw [insert_inter_of_mem hiB', card_insert_of_notMem hi_not]
      exact (h hA hB'mem).trans_eq (hcardA.trans hcardA'.symm)
    · have hB'' : insert i (B'.erase j) ∈ ℬ := insert_erase_mem_of_mem_coordShift hB' hiB' hjB'
      refine (h hA hB'').trans (card_le_card fun x hx ↦ ?_)
      obtain ⟨hxA, hxB''⟩ := mem_inter.mp hx
      have hxj : x ≠ j := by
        intro hxj; subst x
        exact (mem_insert.mp hxB'').elim (fun hji ↦ hij hji.symm) (notMem_erase j B')
      have hxA'er : x ∈ A'.erase i := (mem_insert.mp hxA).resolve_left hxj
      have hxB'er : x ∈ B'.erase j := (mem_insert.mp hxB'').resolve_left (ne_of_mem_erase hxA'er)
      exact mem_inter.mpr ⟨mem_of_mem_erase hxA'er, mem_of_mem_erase hxB'er⟩
  · refine (h hA hB'mem).trans (card_le_card fun x hx ↦ ?_)
    obtain ⟨hxA, hxB'⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_of_mem_erase
      ((mem_insert.mp hxA).resolve_left fun hxj ↦ hjB' (hxj ▸ hxB')), hxB'⟩

/-- Unified pairwise intersection preservation under `(i, j)`-coordinate shifting (`i ≠ j`): if
`t ≤ #(A ∩ B)` for all `A ∈ 𝒜` and `B ∈ ℬ`, then `t ≤ #(A' ∩ B')` for all `A' ∈ coordShift i j 𝒜`
and `B' ∈ coordShift i j ℬ`. -/
theorem le_card_inter_of_mem_coordShift {i j : α} (hij : i ≠ j) {t : ℕ}
    {𝒜 ℬ : Finset (Finset α)} (h : ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → t ≤ #(A ∩ B))
    {A' B' : Finset α} (hA' : A' ∈ coordShift i j 𝒜) (hB' : B' ∈ coordShift i j ℬ) :
    t ≤ #(A' ∩ B') := by
  by_cases hA'mem : A' ∈ 𝒜
  · by_cases hB'mem : B' ∈ ℬ
    · exact h hA'mem hB'mem
    · rw [inter_comm]
      exact le_card_inter_coordShift_of_notMem_left hij
        (fun B hB A hA ↦ inter_comm A B ▸ h hA hB) hB' hB'mem hA' hA'mem
  · by_cases hB'mem : B' ∈ ℬ
    · exact le_card_inter_coordShift_of_notMem_left hij h hA' hA'mem hB' hB'mem
    · rcases mem_coordShift.mp hA' with ⟨hA'in, _⟩ | ⟨_, hiA', hjA', hA⟩
      · exact (hA'mem hA'in).elim
      rcases mem_coordShift.mp hB' with ⟨hB'in, _⟩ | ⟨_, hiB', _, hB⟩
      · exact (hB'mem hB'in).elim
      have hj_not : j ∉ A'.erase i ∩ B'.erase i := fun hm ↦
        hjA' (mem_of_mem_erase (mem_inter.mp hm).1)
      have hi_not : i ∉ A'.erase i ∩ B'.erase i := fun hm ↦
        notMem_erase i A' (mem_inter.mp hm).1
      have hcardAB :
          #(insert j (A'.erase i) ∩ insert j (B'.erase i)) = #(A'.erase i ∩ B'.erase i) + 1 := by
        rw [← insert_inter_distrib, card_insert_of_notMem hj_not]
      have hcardA'B' : #(A' ∩ B') = #(A'.erase i ∩ B'.erase i) + 1 := by
        conv_lhs => rw [← insert_erase hiA', ← insert_erase hiB']
        rw [← insert_inter_distrib, card_insert_of_notMem hi_not]
      exact (h hA hB).trans_eq (hcardAB.trans hcardA'B'.symm)

/-- Elementary `(i, j)`-coordinate shifting (`i ≠ j`) preserves `Set.IsTIntersecting t`. -/
theorem _root_.Set.IsTIntersecting.coordShift {i j : α} (hij : i ≠ j) {t : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).IsTIntersecting t) :
    (Finset.coordShift i j 𝒜 : Set (Finset α)).IsTIntersecting t :=
  fun _A' hA' _B' hB' ↦ le_card_inter_of_mem_coordShift hij h𝒜 hA' hB'

/-- Elementary `(i, j)`-coordinate shifting (`i ≠ j`) preserves `Set.Intersecting`. -/
theorem _root_.Set.Intersecting.coordShift {i j : α} (hij : i ≠ j) {𝒜 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Intersecting) :
    (Finset.coordShift i j 𝒜 : Set (Finset α)).Intersecting :=
  Set.isTIntersecting_one_iff.mp ((Set.isTIntersecting_one_iff.mpr h𝒜).coordShift hij)

/-- Simultaneous `(i, j)`-coordinate shifting (`i ≠ j`) preserves `Set.CrossIntersecting`. -/
theorem _root_.Set.CrossIntersecting.coordShift {i j : α} (hij : i ≠ j) {𝒜 ℬ : Finset (Finset α)}
    (h : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α))) :
    Set.CrossIntersecting (Finset.coordShift i j 𝒜 : Set (Finset α))
      (Finset.coordShift i j ℬ : Set (Finset α)) := by
  have h1 : ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → 1 ≤ #(A ∩ B) := fun A hA B hB ↦
    Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (not_disjoint_iff_nonempty_inter.mp (h hA hB)))
  exact fun _A' hA' _B' hB' ↦ not_disjoint_iff_nonempty_inter.mpr
    (card_pos.mp (le_card_inter_of_mem_coordShift hij h1 hA' hB'))

private def coordWeight {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ := ∑ A ∈ ℱ, ∑ x ∈ A, x.val

private lemma coordWeight_coordShift_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} (hne : coordShift i j ℱ ≠ ℱ) :
    coordWeight (coordShift i j ℱ) < coordWeight ℱ := by
  rw [coordShift_def, UV.compression] at hne ⊢
  have huℱ : {A ∈ ℱ | UV.compress {i} {j} A ∈ ℱ} ∪ {A ∈ ℱ | UV.compress {i} {j} A ∉ ℱ} = ℱ :=
    filter_union_filter_not_eq _ _
  have hmov_ne : {A ∈ ℱ | UV.compress {i} {j} A ∉ ℱ}.Nonempty := by
    contrapose! hne
    rw [filter_image, hne, image_empty, union_empty]; rwa [hne, union_empty] at huℱ
  rw [coordWeight, coordWeight, sum_union UV.compress_disjoint]
  conv_rhs => rw [← huℱ]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  refine sum_lt_sum_of_nonempty hmov_ne fun A hA ↦ ?_
  rw [mem_filter] at hA
  have hcond : i ∉ A ∧ j ∈ A := by
    by_contra hnot
    have heq : UV.compress {i} {j} A = A := by
      rw [uvCompress_singleton_singleton, ite_eq_right hnot]
    exact hA.2 (by rw [heq]; exact hA.1)
  rw [uvCompress_singleton_singleton, ite_eq_left hcond,
    sum_insert (mt mem_of_mem_erase hcond.1), ← add_sum_erase A (fun x : Fin n ↦ x.val) hcond.2]
  exact Nat.add_lt_add_right hij _

/-- Left-compression termination on `Fin n`: every finite family `𝒜 : Finset (Finset (Fin n))` can
be transformed into a left-compressed family `ℒ` (`coordShift i j ℒ = ℒ` for all `i < j`) of the
same cardinality that preserves `Set.Sized r`, `Set.IsTIntersecting t`, and `Set.Intersecting`. -/
theorem exists_leftCompressed {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    ∃ ℒ : Finset (Finset (Fin n)), (∀ i j : Fin n, i < j → coordShift i j ℒ = ℒ) ∧ #ℒ = #𝒜 ∧
      (∀ r, (𝒜 : Set (Finset (Fin n))).Sized r → (ℒ : Set (Finset (Fin n))).Sized r) ∧
      (∀ t, (𝒜 : Set (Finset (Fin n))).IsTIntersecting t →
        (ℒ : Set (Finset (Fin n))).IsTIntersecting t) ∧
      ((𝒜 : Set (Finset (Fin n))).Intersecting → (ℒ : Set (Finset (Fin n))).Intersecting) := by
  let w := coordWeight 𝒜
  have hw : coordWeight 𝒜 = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing 𝒜 with
  | ind w ih =>
    by_cases hcomp : ∀ i j : Fin n, i < j → coordShift i j 𝒜 = 𝒜
    · exact ⟨𝒜, hcomp, rfl, fun _ h ↦ h, fun _ h ↦ h, fun h ↦ h⟩
    · push Not at hcomp
      obtain ⟨i, j, hij, hne⟩ := hcomp
      have hlt : coordWeight (coordShift i j 𝒜) < w := hw ▸ coordWeight_coordShift_lt hij hne
      obtain ⟨ℒ, hℒcomp, hℒcard, hℒsz, hℒtint, hℒint⟩ := ih _ hlt (coordShift i j 𝒜) rfl
      exact ⟨ℒ, hℒcomp, hℒcard.trans (card_coordShift i j 𝒜), fun r hr ↦ hℒsz r hr.coordShift,
        fun t ht ↦ hℒtint t (ht.coordShift hij.ne), fun hint ↦ hℒint (hint.coordShift hij.ne)⟩

end CoordShift
end Finset

/-! ### 4. Kruskal–Katona cross-intersecting bounds, cross-EKR, and Hilton–Milner families -/

namespace Set

/-- For any cross-intersecting finite families `𝒜, ℬ : Finset (Finset α)` on a finite ground type
`α` and any depth `i : ℕ`, `ℬ` is disjoint from `∂^[i] 𝒜ᶜˢ`. -/
theorem CrossIntersecting.disjoint_shadow_iterate_compls {α : Type*} [DecidableEq α] [Fintype α]
    {𝒜 ℬ : Finset (Finset α)} (hcross : CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)))
    (i : ℕ) : Disjoint ℬ (∂^[i] 𝒜ᶜˢ) := by
  rw [Finset.disjoint_right]; intro B hBshad hB
  obtain ⟨S, hS, hBS, -⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hBshad
  exact hcross (mem_compls.mp hS) hB (disjoint_compl_left.mono_right hBS)

end Set

namespace Finset
section CrossKruskalKatonaAndEKR

/-- Specialization of `Set.CrossIntersecting.disjoint_shadow_iterate_compls` to `Fin n` at depth
`n - a - b`. -/
theorem disjoint_shadow_iterate_compls_of_crossIntersecting {n : ℕ} (a b : ℕ)
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    Disjoint ℬ (∂^[n - a - b] 𝒜ᶜˢ) :=
  hcross.disjoint_shadow_iterate_compls (n - a - b)

/-- On any finite type `α`, if `a + b ≤ Fintype.card α` and `𝒜, ℬ : Finset (Finset α)` are
cross-intersecting with `𝒜` `a`-sized and `ℬ` `b`-sized, then
`#ℬ + #(∂^[Fintype.card α - a - b] 𝒜ᶜˢ) ≤ (Fintype.card α).choose b`. -/
theorem card_add_card_shadow_iterate_compls_le_choose {α : Type*} [DecidableEq α] [Fintype α]
    {a b : ℕ} (hab : a + b ≤ Fintype.card α) {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized a) (hℬ : (ℬ : Set (Finset α)).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α))) :
    #ℬ + #(∂^[Fintype.card α - a - b] 𝒜ᶜˢ) ≤ (Fintype.card α).choose b := by
  set n := Fintype.card α
  have hshad_sz : (∂^[n - a - b] 𝒜ᶜˢ : Set (Finset α)).Sized b := by
    have hiter := h𝒜.compls.shadow_iterate (k := n - a - b)
    rwa [show n - a - (n - a - b) = b by omega] at hiter
  have hunion_sz : ((ℬ ∪ ∂^[n - a - b] 𝒜ᶜˢ : Finset (Finset α)) : Set (Finset α)).Sized b := by
    rw [coe_union, Set.sized_union]; exact ⟨hℬ, hshad_sz⟩
  rw [← card_union_of_disjoint (hcross.disjoint_shadow_iterate_compls (n - a - b))]
  exact hunion_sz.card_le

/-- On `Fin n`, if `a + b ≤ n` and `𝒜, ℬ : Finset (Finset (Fin n))` are cross-intersecting with
`𝒜` `a`-sized and `ℬ` `b`-sized, then `#ℬ + #(∂^[n - a - b] 𝒜ᶜˢ) ≤ n.choose b`. -/
theorem card_add_card_shadow_iterate_compls_le_choose_fin {n a b : ℕ} (hab : a + b ≤ n)
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized a) (hℬ : (ℬ : Set (Finset (Fin n))).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    #ℬ + #(∂^[n - a - b] 𝒜ᶜˢ) ≤ n.choose b := by
  simpa [Fintype.card_fin] using
    card_add_card_shadow_iterate_compls_le_choose (by simpa using hab) h𝒜 hℬ hcross

/-- Additive Lovász Kruskal–Katona cross-intersecting bound on `Fin n`: if `a + b ≤ n`, `𝒜` is
`a`-sized, `ℬ` is `b`-sized, `𝒜` and `ℬ` are cross-intersecting, `n - a ≤ k ≤ n`, and
`k.choose (n - a) ≤ #𝒜`, then `#ℬ + k.choose b ≤ n.choose b`. -/
theorem card_add_choose_le_choose_of_crossIntersecting {n a b k : ℕ} (hab : a + b ≤ n)
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized a) (hℬ : (ℬ : Set (Finset (Fin n))).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n))))
    (hk₁ : n - a ≤ k) (hk₂ : k ≤ n) (hcard : k.choose (n - a) ≤ #𝒜) :
    #ℬ + k.choose b ≤ n.choose b := by
  have h𝒜bar : (𝒜ᶜˢ : Set (Finset (Fin n))).Sized (n - a) := by
    simpa [Fintype.card_fin] using h𝒜.compls
  have hkk := kruskal_katona_lovasz_form (i := n - a - b) (by omega) hk₁ hk₂ h𝒜bar
    (by rwa [card_compls])
  rw [show n - a - (n - a - b) = b by omega] at hkk
  have htot := card_add_card_shadow_iterate_compls_le_choose_fin hab h𝒜 hℬ hcross
  omega

/-- Lovász Kruskal–Katona cross-intersecting bound on `Fin n`: if `a + b ≤ n`, `𝒜` is `a`-sized,
`ℬ` is `b`-sized, `𝒜` and `ℬ` are cross-intersecting, `n - a ≤ k ≤ n`, and
`k.choose (n - a) ≤ #𝒜`, then `#ℬ ≤ n.choose b - k.choose b`. -/
theorem card_le_choose_sub_choose_of_crossIntersecting {n a b k : ℕ} (hab : a + b ≤ n)
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized a) (hℬ : (ℬ : Set (Finset (Fin n))).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n))))
    (hk₁ : n - a ≤ k) (hk₂ : k ≤ n) (hcard : k.choose (n - a) ≤ #𝒜) :
    #ℬ ≤ n.choose b - k.choose b :=
  Nat.le_sub_of_add_le (card_add_choose_le_choose_of_crossIntersecting hab h𝒜 hℬ hcross hk₁ hk₂
    hcard)

/-- Coercing finite-set families `𝒜, ℬ : Set (Finset α)` to `Set (Set α)` preserves and reflects
`Set.CrossIntersecting`. -/
@[simp, grind =] theorem crossIntersecting_image_coe {α : Type*} [DecidableEq α]
    {𝒜 ℬ : Set (Finset α)} :
    Set.CrossIntersecting (((↑) : Finset α → Set α) '' 𝒜) (((↑) : Finset α → Set α) '' ℬ) ↔
      Set.CrossIntersecting 𝒜 ℬ :=
  ⟨fun h _A hA _B hB hdisj ↦ h ⟨_, hA, rfl⟩ ⟨_, hB, rfl⟩ (Finset.disjoint_coe.mpr hdisj),
    by rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hdisj; exact h hA hB (Finset.disjoint_coe.mp hdisj)⟩

/-- **Uniform Cross-Intersecting Erdős–Ko–Rado Theorem**: on any finite ground type `α`, if
`1 ≤ r`, `2 * r ≤ Fintype.card α`, and `𝒜, ℬ : Finset (Finset α)` are cross-intersecting `r`-sized
families, then `min #𝒜 #ℬ ≤ (Fintype.card α - 1).choose (r - 1)`. -/
theorem min_card_le_choose_pred_of_sized_crossIntersecting {α : Type*} [DecidableEq α] [Fintype α]
    {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (hℬ : (ℬ : Set (Finset α)).Sized r)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α))) :
    min #𝒜 #ℬ ≤ (Fintype.card α - 1).choose (r - 1) := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  set 𝒜' : Finset (Finset (Fin n)) := 𝒜.map e.finsetCongr.toEmbedding
  set ℬ' : Finset (Finset (Fin n)) := ℬ.map e.finsetCongr.toEmbedding
  have h𝒜' : (𝒜' : Set (Finset (Fin n))).Sized r := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'; simpa [Equiv.finsetCongr_apply] using h𝒜 hA
  have hℬ' : (ℬ' : Set (Finset (Fin n))).Sized r := fun B' hB' ↦ by
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'; simpa [Equiv.finsetCongr_apply] using hℬ hB
  have hcross' : Set.CrossIntersecting (𝒜' : Set (Finset (Fin n))) (ℬ' : Set (Finset (Fin n))) := by
    intro A' hA' B' hB' hdisj
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'; obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
    exact hcross hA hB hdisj
  have hcard𝒜 : #𝒜' = #𝒜 := card_map _
  have hcardℬ : #ℬ' = #ℬ := card_map _
  rw [← hcard𝒜, ← hcardℬ]
  by_contra! hgt
  obtain ⟨hgt𝒜, hgtℬ⟩ := lt_min_iff.mp hgt
  have hsymm : (n - 1).choose (n - r) = (n - 1).choose (r - 1) := by
    rw [← Nat.choose_symm (by omega : n - r ≤ n - 1)]; congr 1; omega
  have hleℬ' := card_le_choose_sub_choose_of_crossIntersecting (by omega : r + r ≤ n) h𝒜' hℬ'
    hcross' (by omega : n - r ≤ n - 1) (by omega : n - 1 ≤ n) (hsymm.trans_le hgt𝒜.le)
  have hpascal := Nat.choose_succ_succ (n - 1) (r - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n),
    Nat.sub_add_cancel hr] at hpascal
  omega

/-- `[DecidableEq α]`-free uniform cross-intersecting Erdős–Ko–Rado bound on any `[Fintype α]`. -/
theorem min_card_le_choose_pred_of_sized_of_crossIntersecting_coe {α : Type*} [Fintype α]
    {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (hℬ : (ℬ : Set (Finset α)).Sized r)
    (hcross : Set.CrossIntersecting (((↑) : Finset α → Set α) '' (𝒜 : Set (Finset α)))
      (((↑) : Finset α → Set α) '' (ℬ : Set (Finset α)))) :
    min #𝒜 #ℬ ≤ (Fintype.card α - 1).choose (r - 1) := by
  classical
  exact min_card_le_choose_pred_of_sized_crossIntersecting hr h2r h𝒜 hℬ
    (crossIntersecting_image_coe.mp hcross)

private lemma card_filter_mem_powersetCard {α : Type*} [DecidableEq α] {S : Finset α} {x₀ : α}
    (hx₀ : x₀ ∈ S) {r : ℕ} (hr : 1 ≤ r) :
    #{A ∈ powersetCard r S | x₀ ∈ A} = (#S - 1).choose (r - 1) := by
  have hbij : #{A ∈ powersetCard r S | x₀ ∈ A} = #(powersetCard (r - 1) (S.erase x₀)) := by
    refine card_nbij' (fun A ↦ A.erase x₀) (fun B ↦ insert x₀ B) ?_ ?_ ?_ ?_
    · intro A hA; rw [mem_coe, mem_filter, mem_powersetCard] at hA
      rw [mem_coe, mem_powersetCard, card_erase_of_mem hA.2, hA.1.2]
      exact ⟨erase_subset_erase x₀ hA.1.1, rfl⟩
    · intro B hB; rw [mem_coe, mem_powersetCard] at hB
      have hx₀B : x₀ ∉ B := fun hx ↦ notMem_erase x₀ S (hB.1 hx)
      rw [mem_coe, mem_filter, mem_powersetCard, card_insert_of_notMem hx₀B, hB.2,
        Nat.sub_add_cancel hr]
      exact ⟨⟨insert_subset hx₀ (hB.1.trans (erase_subset x₀ S)), rfl⟩, mem_insert_self x₀ B⟩
    · intro A hA; rw [mem_coe, mem_filter] at hA; exact insert_erase hA.2
    · intro B hB; rw [mem_coe, mem_powersetCard] at hB
      exact erase_insert fun hx ↦ notMem_erase x₀ S (hB.1 hx)
  rw [hbij, card_powersetCard, card_erase_of_mem hx₀]

/-- Star sharpness for the uniform cross-intersecting Erdős–Ko–Rado bound: for `1 ≤ r` and `x₀ : α`,
`𝒮 = {A ∈ powersetCard r univ | x₀ ∈ A}` is `r`-sized, self-cross-intersecting, and attains
`min #𝒮 #𝒮 = (Fintype.card α - 1).choose (r - 1)`. -/
theorem min_card_filter_powersetCard_eq_choose_pred {α : Type*} [DecidableEq α] [Fintype α]
    (x₀ : α) {r : ℕ} (hr : 1 ≤ r) :
    let 𝒮 : Finset (Finset α) := {A ∈ powersetCard r univ | x₀ ∈ A}
    (𝒮 : Set (Finset α)).Sized r ∧ Set.CrossIntersecting (𝒮 : Set (Finset α)) (𝒮 : Set (Finset α)) ∧
      min #𝒮 #𝒮 = (Fintype.card α - 1).choose (r - 1) := by
  dsimp only
  refine ⟨fun A hA ↦ (mem_powersetCard.mp (mem_filter.mp hA).1).2,
    fun A hA B hB ↦ not_disjoint_iff.mpr ⟨x₀, (mem_filter.mp hA).2, (mem_filter.mp hB).2⟩, ?_⟩
  rw [min_self, card_filter_mem_powersetCard (mem_univ x₀) hr, card_univ]

end CrossKruskalKatonaAndEKR

section HiltonMilner
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- For `x₀ : α` and `E : Finset α` in a finite ground type `α`, the *Hilton–Milner family*
`hiltonMilnerFamily x₀ E` consists of `E` together with all `#E`-element subsets `A` of `α` that
contain `x₀` and are non-disjoint from `E`. -/
def hiltonMilnerFamily (x₀ : α) (E : Finset α) : Finset (Finset α) :=
  insert E {A ∈ powersetCard #E (univ : Finset α) | x₀ ∈ A ∧ ¬ Disjoint A E}

/-- Definitional unfolding of `Finset.hiltonMilnerFamily`. -/
theorem hiltonMilnerFamily_def (x₀ : α) (E : Finset α) :
    hiltonMilnerFamily x₀ E =
      insert E {A ∈ powersetCard #E (univ : Finset α) | x₀ ∈ A ∧ ¬ Disjoint A E} := rfl

/-- Membership formula for `Finset.hiltonMilnerFamily`. -/
@[simp, grind =] theorem mem_hiltonMilnerFamily {x₀ : α} {E A : Finset α} :
    A ∈ hiltonMilnerFamily x₀ E ↔ A = E ∨ #A = #E ∧ x₀ ∈ A ∧ ¬ Disjoint A E := by
  simp [hiltonMilnerFamily_def]

/-- The distinguished set `E` always belongs to `hiltonMilnerFamily x₀ E`. -/
theorem self_mem_hiltonMilnerFamily (x₀ : α) (E : Finset α) : E ∈ hiltonMilnerFamily x₀ E := by
  rw [hiltonMilnerFamily_def]; exact mem_insert_self _ _

/-- The Hilton–Milner family for the empty distinguished set `∅` consists solely of `∅`. -/
@[simp] theorem hiltonMilnerFamily_empty (x₀ : α) : hiltonMilnerFamily x₀ (∅ : Finset α) = {∅} := by
  ext A; simp [mem_hiltonMilnerFamily]

/-- Every Hilton–Milner family `hiltonMilnerFamily x₀ E` is `#E`-uniform (`Set.Sized #E`). -/
theorem sized_hiltonMilnerFamily (x₀ : α) (E : Finset α) :
    (hiltonMilnerFamily x₀ E : Set (Finset α)).Sized #E :=
  fun _A hA ↦ (mem_hiltonMilnerFamily.mp hA).elim (congrArg card) And.left

/-- Whenever `1 ≤ #E`, the Hilton–Milner family `hiltonMilnerFamily x₀ E` is intersecting. -/
theorem intersecting_hiltonMilnerFamily {x₀ : α} {E : Finset α} (hE : 1 ≤ #E) :
    (hiltonMilnerFamily x₀ E : Set (Finset α)).Intersecting := by
  intro A hA B hB
  rcases mem_hiltonMilnerFamily.mp hA with rfl | ⟨-, hxA, hAE⟩ <;>
    rcases mem_hiltonMilnerFamily.mp hB with rfl | ⟨-, hxB, hBE⟩
  · rw [disjoint_self_iff_empty]; exact (card_pos.mp hE).ne_empty
  · exact fun hdisj ↦ hBE hdisj.symm
  · exact hAE
  · exact not_disjoint_iff.mpr ⟨x₀, hxA, hxB⟩

/-- Exact cardinality of the Hilton–Milner family when `1 ≤ #E` and `x₀ ∉ E`:
`#(hiltonMilnerFamily x₀ E) = (Fintype.card α - 1).choose (#E - 1) -
(Fintype.card α - #E - 1).choose (#E - 1) + 1`. -/
theorem card_hiltonMilnerFamily {x₀ : α} {E : Finset α} (hE : 1 ≤ #E) (hx₀ : x₀ ∉ E) :
    #(hiltonMilnerFamily x₀ E) =
      (Fintype.card α - 1).choose (#E - 1) - (Fintype.card α - #E - 1).choose (#E - 1) + 1 := by
  set S : Finset (Finset α) := {A ∈ powersetCard #E (univ : Finset α) | x₀ ∈ A}
  have hsplit : {A ∈ powersetCard #E (univ : Finset α) | x₀ ∈ A ∧ ¬ Disjoint A E} =
      {A ∈ S | ¬ Disjoint A E} := by ext A; simp [S, and_assoc]
  have hnotMem : E ∉ {A ∈ S | ¬ Disjoint A E} := fun hmem ↦
    hx₀ (mem_filter.mp (mem_filter.mp hmem).1).2
  rw [hiltonMilnerFamily_def, hsplit, card_insert_of_notMem hnotMem]
  have hpart := card_filter_add_card_filter_not (s := S) (fun A : Finset α ↦ Disjoint A E)
  have hS_card : #S = (Fintype.card α - 1).choose (#E - 1) := by
    simpa [S, card_univ] using card_filter_mem_powersetCard (mem_univ x₀) hE
  have hdisj_eq :
      {A ∈ S | Disjoint A E} = {A ∈ powersetCard #E ((univ : Finset α) \ E) | x₀ ∈ A} := by
    ext A; simp only [S, mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and]; tauto
  have hS0_card : #{A ∈ S | Disjoint A E} = (Fintype.card α - #E - 1).choose (#E - 1) := by
    rw [hdisj_eq, card_filter_mem_powersetCard (mem_sdiff.mpr ⟨mem_univ x₀, hx₀⟩) hE,
      card_sdiff_of_subset (subset_univ E), card_univ]
  omega

/-- Whenever `2 ≤ #E` and `x₀ ∉ E`, `hiltonMilnerFamily x₀ E` is not a star-contained family. -/
theorem not_isStarFamily_hiltonMilnerFamily {x₀ : α} {E : Finset α} (hE : 2 ≤ #E)
    (hx₀ : x₀ ∉ E) : ¬ Set.IsStarFamily (hiltonMilnerFamily x₀ E : Set (Finset α)) := by
  rintro ⟨z, hz⟩
  have hzE : z ∈ E := hz (self_mem_hiltonMilnerFamily x₀ E)
  let A : Finset α := insert x₀ (E.erase z)
  have hcardA : #A = #E := by
    rw [card_insert_of_notMem (mt mem_of_mem_erase hx₀), card_erase_add_one hzE]
  obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hzE]; omega : 0 < #(E.erase z))
  have hzA : z ∈ A := hz (mem_hiltonMilnerFamily.mpr
    (Or.inr ⟨hcardA, mem_insert_self _ _,
      not_disjoint_iff.mpr ⟨w, mem_insert_of_mem hw, mem_of_mem_erase hw⟩⟩))
  exact notMem_erase z E ((mem_insert.mp hzA).resolve_left fun heq ↦ hx₀ (heq ▸ hzE))

end HiltonMilner
end Finset

/-! ### 5. Nontrivial witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Down.IsCompressed` on `ℤ`. -/
theorem Down.exists_isCompressed_and_not_isCompressed_int :
    Nontrivial ℤ ∧ Down.IsCompressed (0 : ℤ) ({{0}, ∅} : Finset (Finset ℤ)) ∧
      ¬ Down.IsCompressed (0 : ℤ) ({{0}} : Finset (Finset ℤ)) := by
  refine ⟨inferInstance, Down.isCompressed_iff_forall_erase_mem.mpr fun A hA ↦ ?_, fun h ↦ ?_⟩
  · rcases Finset.mem_insert.mp hA with rfl | hA
    · simp
    · rw [Finset.mem_singleton.mp hA]; simp
  · have hmem := Down.isCompressed_iff_forall_erase_mem.mp h (Finset.mem_singleton_self {0})
    simp at hmem
    exact absurd hmem (by decide) -- PORT: `simp` no longer closes `∅ = {0}` here

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Set.CrossIntersecting` on `ℤ`. -/
theorem Set.exists_crossIntersecting_and_not_crossIntersecting_int :
    Nontrivial ℤ ∧
      Set.CrossIntersecting (({{0, 1}} : Finset (Finset ℤ)) : Set (Finset ℤ))
        (({{0, 2}} : Finset (Finset ℤ)) : Set (Finset ℤ)) ∧
      ¬ Set.CrossIntersecting (({{0}} : Finset (Finset ℤ)) : Set (Finset ℤ))
        (({{1}} : Finset (Finset ℤ)) : Set (Finset ℤ)) := by
  refine ⟨inferInstance, fun A hA B hB ↦ ?_, fun h ↦
    h (Finset.mem_singleton_self {0}) (Finset.mem_singleton_self {1}) (by decide)⟩
  rw [Finset.mem_coe, Finset.mem_singleton] at hA hB; subst hA hB
  exact Finset.not_disjoint_iff.mpr ⟨0, by simp, by simp⟩

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Set.IsTIntersecting 2` on
`Fin 4`. -/
theorem Set.exists_isTIntersecting_and_not_isTIntersecting_fin_four :
    Nontrivial (Fin 4) ∧
      (({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))).IsTIntersecting 2 ∧
      ¬ (({{0, 1}, {0, 2}} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))).IsTIntersecting 2 := by
  refine ⟨inferInstance, fun A hA B hB ↦ by revert A B hA hB; decide, fun h ↦ ?_⟩
  have hle := h (Finset.mem_insert_self {0, 1} {{0, 2}})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self {0, 2}))
  revert hle; decide

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Set.IsStarFamily` on `Fin 4`. -/
theorem Set.exists_isStarFamily_and_not_isStarFamily_fin_four :
    Nontrivial (Fin 4) ∧
      (({{0, 1}, {0, 2}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))).IsStarFamily ∧
      ¬ (({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))).IsStarFamily := by
  refine ⟨inferInstance, ⟨0, fun A hA ↦ by revert A hA; decide⟩, ?_⟩
  rintro ⟨x₀, hx₀⟩
  have h01 : x₀ ∈ ({0, 1} : Finset (Fin 4)) := hx₀ (by simp)
  have h12 : x₀ ∈ ({1, 2} : Finset (Fin 4)) := hx₀ (by simp)
  have h02 : x₀ ∈ ({0, 2} : Finset (Fin 4)) := hx₀ (by simp)
  revert x₀ h01 h12 h02; decide

/-- Concrete `[Nontrivial]` witness for `Finset.hiltonMilnerFamily` on `Fin 5` (`r = 2`, `x₀ = 0`,
`E = {1, 2}`): `2`-uniform, intersecting, non-star, and of cardinality `3`. -/
theorem Finset.exists_hiltonMilnerFamily_fin_five :
    let ℋ := Finset.hiltonMilnerFamily (0 : Fin 5) ({1, 2} : Finset (Fin 5))
    Nontrivial (Fin 5) ∧ (ℋ : Set (Finset (Fin 5))).Sized 2 ∧
      (ℋ : Set (Finset (Fin 5))).Intersecting ∧ ¬ (ℋ : Set (Finset (Fin 5))).IsStarFamily ∧
      #ℋ = 3 := by
  dsimp only
  have hcardE : #({1, 2} : Finset (Fin 5)) = 2 := by decide
  have hx₀ : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5)) := by decide
  refine ⟨inferInstance, hcardE ▸ Finset.sized_hiltonMilnerFamily 0 {1, 2},
    Finset.intersecting_hiltonMilnerFamily (by omega),
    Finset.not_isStarFamily_hiltonMilnerFamily (by omega) hx₀, ?_⟩
  rw [Finset.card_hiltonMilnerFamily (by omega) hx₀, hcardE, Fintype.card_fin]
  decide

end Witnesses
end
