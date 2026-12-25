-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/SetFamily/UpwardShift.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
-- License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`; any other change is marked `-- PORT:`.
module

public import CompleteInstances.Ext.PaperLib.Combinatorics.SetFamily.Shifting
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order

/-!
# Coordinate Order, Shifted Families, Trace Splits, and Upward Shifting

This module develops coordinate-sum weight monotonicity for elementary `(i, j)`-coordinate shifts
`Finset.coordShift`, the coordinatewise partial order `Finset.IsCoordLe` on equal-sized finite
subsets of a linearly ordered type, the equivalence between coordinatewise shiftedness
(`Finset.IsCoordShifted`) and left-compression (`Finset.IsLeftCompressed`), finite coordinate-shift
reachability (`Finset.IsCoordShiftReachable`), initial-segment and last-element trace projections on
`Fin (n + 1)`, and single-step and iterated upward shifting (`Finset.upwardShift`,
`Finset.IsUpwardShiftStep`, `Finset.IsUpShifted`), culminating in simultaneous termination into an
upward-closed (`IsUpperSet`) and left-compressed family preserving arbitrary shift- and
upward-shift-invariant properties.

## Main declarations

- `Finset.coordSum`, `Finset.familyCoordSum`, `Finset.sum_card_coordShift`,
  `Finset.familyCoordSum_coordShift_le`, `Finset.familyCoordSum_coordShift_lt_iff`,
  `Finset.familyCoordSum_coordShift_eq_iff`: coordinate sums on `Fin n`, preservation of total
  member size under `Finset.coordShift`, and strict coordinate-sum decrease iff a left-shift moves
  the family.
- `Finset.IsCoordLe`, `Finset.isCoordLe_iff_orderEmbOfFin`, `Finset.isCoordLe_refl`,
  `Finset.isCoordLe_trans`, `Finset.isCoordLe_antisymm`, `Finset.isCoordLe_iff_card_filter_le`,
  `Finset.isCoordLe_insert_erase_of_lt`, `Finset.exists_insert_erase_of_isCoordLe_ne`,
  `Finset.exists_insert_erase_coordSum_lt_of_isCoordLe_ne`: coordinatewise partial order on sorted
  equal-sized finite sets, its prefix-count characterization, single-swap monotonicity, and
  decreasing swap-chain step.
- `Finset.IsLeftCompressed`, `Finset.isLeftCompressed_iff_forall_mem_insert_erase`,
  `Finset.IsCoordShifted`, `Finset.isCoordShifted_iff_isLeftCompressed`,
  `Finset.not_isLeftCompressed_iff_exists_coordShift_lt`,
  `Finset.not_isCoordShifted_iff_exists_coordShift_lt`: equivalence of coordinatewise shiftedness
  and invariance under all elementary left-shifts.
- `Finset.IsCoordShiftReachable`, `Finset.exists_isCoordShiftReachable_isLeftCompressed`,
  `Finset.exists_isCoordShiftReachable_isLeftCompressed_of_invariant`: finite-step reachability
  under elementary left-shifts and termination preserving cardinality, size sum, uniformity, and
  arbitrary shift-invariant predicates.
- `Finset.finInitialSegment`, `Finset.finTraceNotMemLast`, `Finset.finTraceMemLast`,
  `Finset.card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast`,
  `Finset.sized_finTraceNotMemLast`, `Finset.sized_finTraceMemLast`,
  `Finset.isLeftCompressed_finTraceNotMemLast`, `Finset.isLeftCompressed_finTraceMemLast`:
  initial segments on `Fin n` and trace projections on `Fin (n + 1)` with exact cardinality split
  and preservation of `Set.Sized` and `Finset.IsLeftCompressed`.
- `Finset.upwardShift`, `Finset.IsUpwardShiftStep`, `Finset.IsUpShifted`,
  `Finset.coe_isUpperSet_iff`, `Finset.coe_isUpperSet_iff_ssubset`,
  `Finset.exists_isUpShifted_isUpperSet`,
  `Finset.exists_isUpperSet_and_isLeftCompressed_of_invariant`: upward shifting, termination into
  `IsUpperSet`, and simultaneous termination into `IsUpperSet ∧ IsLeftCompressed`.
-/

@[expose] public section

namespace Finset

/-! ### 1. Coordinate sums and weight monotonicity under `coordShift` -/

section CoordShiftSum

variable {α : Type*} [DecidableEq α]

private lemma card_insert_erase_eq {i j : α} {A : Finset α} (hi : i ∉ A) (hj : j ∈ A) :
    #(insert i (A.erase j)) = #A := by
  rw [card_insert_of_notMem (mt mem_of_mem_erase hi), card_erase_of_mem hj,
    Nat.sub_add_cancel (card_pos.mpr ⟨j, hj⟩)]

private lemma insert_erase_inv {i j : α} {A : Finset α} (hi : i ∉ A) (hj : j ∈ A) :
    insert j ((insert i (A.erase j)).erase i) = A := by
  rw [erase_insert (mt mem_of_mem_erase hi), insert_erase hj]

private lemma coordShift_eq_union_movable (i j : α) (ℱ : Finset (Finset α)) :
    coordShift i j ℱ =
      ({A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ}).image (fun A ↦ insert i (A.erase j)) ∪
        {A ∈ ℱ | ¬ (i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)} := by
  ext B; simp only [mem_coordShift, mem_union, mem_filter, mem_image]
  rw [or_comm]
  refine or_congr ⟨?_, ?_⟩ (and_congr_right fun _ ↦ by tauto)
  · rintro ⟨hBnot, hiB, hjB, hAℱ⟩
    have hij : i ≠ j := fun h ↦ hjB (h ▸ hiB)
    have hinv := insert_erase_inv hjB hiB
    exact ⟨insert j (B.erase i), ⟨hAℱ, by simp [hij], mem_insert_self _ _, hinv.symm ▸ hBnot⟩,
      hinv⟩
  · rintro ⟨A, ⟨hAℱ, hiA, hjA, hBnot⟩, rfl⟩
    have hij : i ≠ j := fun h ↦ hiA (h ▸ hjA)
    exact ⟨hBnot, mem_insert_self _ _, by simp [hij.symm], (insert_erase_inv hiA hjA).symm ▸ hAℱ⟩

private lemma sum_coordShift_eq (i j : α) (ℱ : Finset (Finset α)) (f : Finset α → ℕ) :
    (∑ A ∈ coordShift i j ℱ, f A) =
      (∑ A ∈ {A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ}, f (insert i (A.erase j))) +
        ∑ A ∈ {A ∈ ℱ | ¬ (i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)}, f A := by
  have hdisj : Disjoint
      (({A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ}).image fun A ↦ insert i (A.erase j))
      {A ∈ ℱ | ¬ (i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)} := by
    rw [disjoint_left]; intro B himg hB
    rcases mem_image.mp himg with ⟨A, hA, rfl⟩
    exact (mem_filter.mp hA).2.2.2 (mem_filter.mp hB).1
  have hinj : Set.InjOn (fun A : Finset α ↦ insert i (A.erase j))
      ({A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ} : Finset (Finset α)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    rcases (mem_filter.mp hA₁).2 with ⟨hi₁, hj₁, _⟩
    rcases (mem_filter.mp hA₂).2 with ⟨hi₂, hj₂, _⟩
    change insert i (A₁.erase j) = insert i (A₂.erase j) at heq
    rw [← insert_erase_inv hi₁ hj₁, ← insert_erase_inv hi₂ hj₂, heq]
  rw [coordShift_eq_union_movable, sum_union hdisj, sum_image hinj]

private lemma movable_eq_empty_iff_coordShift_eq (i j : α) (ℱ : Finset (Finset α)) :
    {A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ} = ∅ ↔ coordShift i j ℱ = ℱ := by
  constructor
  · intro hempty
    rw [coordShift_eq_union_movable, hempty, image_empty, empty_union]
    have hu := filter_union_filter_not_eq (fun A ↦ i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ) ℱ
    rwa [hempty, empty_union] at hu
  · intro heq
    rw [eq_empty_iff_forall_notMem]; intro A hA
    rcases mem_filter.mp hA with ⟨hAℱ, hiA, hjA, hnot⟩
    rcases mem_coordShift.mp (heq.symm ▸ hAℱ) with ⟨_, hfix⟩ | ⟨hnot', _⟩
    · exact hnot (hfix hiA hjA)
    · exact hnot' hAℱ

private lemma sum_weight_coordShift_le {w : α → ℕ} {i j : α} (hw : w i ≤ w j)
    (ℱ : Finset (Finset α)) :
    (∑ A ∈ coordShift i j ℱ, ∑ x ∈ A, w x) ≤ ∑ A ∈ ℱ, ∑ x ∈ A, w x := by
  rw [sum_coordShift_eq, ← sum_filter_add_sum_filter_not ℱ
    (fun A ↦ i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun A hA ↦ ?_) _
  rcases (mem_filter.mp hA).2 with ⟨hiA, hjA, _⟩
  rw [sum_insert (mt mem_of_mem_erase hiA)]
  have := sum_erase_add A w hjA; omega

private lemma sum_weight_coordShift_lt_of_ne {w : α → ℕ} {i j : α} (hw : w i < w j)
    {ℱ : Finset (Finset α)} (hne : coordShift i j ℱ ≠ ℱ) :
    (∑ A ∈ coordShift i j ℱ, ∑ x ∈ A, w x) < ∑ A ∈ ℱ, ∑ x ∈ A, w x := by
  have hne_mov : {A ∈ ℱ | i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ}.Nonempty :=
    nonempty_iff_ne_empty.mpr (mt (movable_eq_empty_iff_coordShift_eq i j ℱ).mp hne)
  rw [sum_coordShift_eq, ← sum_filter_add_sum_filter_not ℱ
    (fun A ↦ i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)]
  refine Nat.add_lt_add_right (Finset.sum_lt_sum_of_nonempty hne_mov fun A hA ↦ ?_) _
  rcases (mem_filter.mp hA).2 with ⟨hiA, hjA, _⟩
  rw [sum_insert (mt mem_of_mem_erase hiA)]
  have := sum_erase_add A w hjA; omega

/-- Elementary `(i, j)`-coordinate shifting preserves the total sum of member cardinalities
`∑ A ∈ ℱ, #A`. -/
@[simp] theorem sum_card_coordShift (i j : α) (ℱ : Finset (Finset α)) :
    ∑ A ∈ coordShift i j ℱ, #A = ∑ A ∈ ℱ, #A := by
  rw [sum_coordShift_eq, ← sum_filter_add_sum_filter_not ℱ
    (fun A ↦ i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ)]
  congr 1; refine sum_congr rfl fun A hA ↦ ?_
  rcases (mem_filter.mp hA).2 with ⟨hiA, hjA, _⟩; exact card_insert_erase_eq hiA hjA

end CoordShiftSum

section CoordSum

/-- Coordinate sum `∑ x ∈ A, x.val` of a finite subset `A ⊆ Fin n`. -/
def coordSum {n : ℕ} (A : Finset (Fin n)) : ℕ := ∑ x ∈ A, x.val

/-- Definitional unfolding of `Finset.coordSum`. -/
theorem coordSum_def {n : ℕ} (A : Finset (Fin n)) : coordSum A = ∑ x ∈ A, x.val := rfl

@[simp] theorem coordSum_empty (n : ℕ) : coordSum (∅ : Finset (Fin n)) = 0 := by
  simp [coordSum_def]

@[simp] theorem coordSum_singleton {n : ℕ} (x : Fin n) :
    coordSum ({x} : Finset (Fin n)) = x.val := by simp [coordSum_def]

@[simp] theorem coordSum_insert {n : ℕ} {x : Fin n} {A : Finset (Fin n)} (hx : x ∉ A) :
    coordSum (insert x A) = x.val + coordSum A := by simp [coordSum_def, sum_insert hx]

/-- Adding `x.val` to `coordSum (A.erase x)` recovers `coordSum A` when `x ∈ A`. -/
theorem coordSum_erase_add {n : ℕ} {x : Fin n} {A : Finset (Fin n)} (hx : x ∈ A) :
    coordSum (A.erase x) + x.val = coordSum A := by
  rw [coordSum_def, coordSum_def, sum_erase_add _ _ hx]

@[simp] theorem coordSum_erase {n : ℕ} {x : Fin n} {A : Finset (Fin n)} (hx : x ∈ A) :
    coordSum (A.erase x) = coordSum A - x.val := by have := coordSum_erase_add hx; omega

/-- Replacing `j ∈ A` by a strictly smaller element `i ∉ A` strictly decreases `coordSum`. -/
theorem coordSum_insert_erase_lt {n : ℕ} {i j : Fin n} (hij : i < j) {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) : coordSum (insert i (A.erase j)) < coordSum A := by
  have := coordSum_erase_add hj
  rw [coordSum_insert (mt mem_of_mem_erase hi)]
  have hlt : i.val < j.val := hij; omega

/-- Total coordinate sum `∑ A ∈ ℱ, coordSum A` of a finite set family on `Fin n`. -/
def familyCoordSum {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ := ∑ A ∈ ℱ, coordSum A

/-- Definitional unfolding of `Finset.familyCoordSum`. -/
theorem familyCoordSum_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    familyCoordSum ℱ = ∑ A ∈ ℱ, coordSum A := rfl

@[simp] theorem familyCoordSum_empty (n : ℕ) :
    familyCoordSum (∅ : Finset (Finset (Fin n))) = 0 := by simp [familyCoordSum_def]

@[simp] theorem familyCoordSum_singleton {n : ℕ} (A : Finset (Fin n)) :
    familyCoordSum ({A} : Finset (Finset (Fin n))) = coordSum A := by simp [familyCoordSum_def]

@[simp] theorem familyCoordSum_insert {n : ℕ} {A : Finset (Fin n)}
    {ℱ : Finset (Finset (Fin n))} (hA : A ∉ ℱ) :
    familyCoordSum (insert A ℱ) = coordSum A + familyCoordSum ℱ := by
  simp [familyCoordSum_def, sum_insert hA]

/-- Elementary left-shifting (`i < j`) does not increase `familyCoordSum`. -/
theorem familyCoordSum_coordShift_le {n : ℕ} {i j : Fin n} (hij : i < j)
    (ℱ : Finset (Finset (Fin n))) : familyCoordSum (coordShift i j ℱ) ≤ familyCoordSum ℱ :=
  sum_weight_coordShift_le (w := Fin.val) hij.le ℱ

/-- For `i < j` in `Fin n`, `familyCoordSum (coordShift i j ℱ) < familyCoordSum ℱ` holds if and
only if the shift changes the family (`coordShift i j ℱ ≠ ℱ`). -/
theorem familyCoordSum_coordShift_lt_iff {n : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} :
    familyCoordSum (coordShift i j ℱ) < familyCoordSum ℱ ↔ coordShift i j ℱ ≠ ℱ :=
  ⟨fun hlt heq ↦ hlt.ne (congrArg familyCoordSum heq),
    sum_weight_coordShift_lt_of_ne (w := Fin.val) hij⟩

/-- For `i < j` in `Fin n`, equality `familyCoordSum (coordShift i j ℱ) = familyCoordSum ℱ` holds
if and only if `coordShift i j ℱ = ℱ`. -/
theorem familyCoordSum_coordShift_eq_iff {n : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} :
    familyCoordSum (coordShift i j ℱ) = familyCoordSum ℱ ↔ coordShift i j ℱ = ℱ := by
  have hlt := familyCoordSum_coordShift_lt_iff hij (ℱ := ℱ)
  exact ⟨fun heq ↦ by_contra fun hne ↦ (hlt.mpr hne).ne heq, fun heq ↦ by rw [heq]⟩

end CoordSum

/-! ### 2. Coordinatewise partial order on sorted finite sets -/

section CoordOrder

variable {α : Type*} [LinearOrder α]

/-- Coordinatewise partial order `I ≤ H` on equal-sized finite subsets of a linearly ordered type:
`#I = #H` and the `r`-th sorted element of `I` is at most the `r`-th sorted element of `H` for
every `r < #I`. -/
def IsCoordLe (I H : Finset α) : Prop :=
  #I = #H ∧ ∀ (r : ℕ) (hI : r < #I) (hH : r < #H),
    I.orderEmbOfFin rfl ⟨r, hI⟩ ≤ H.orderEmbOfFin rfl ⟨r, hH⟩

/-- Definitional unfolding of `Finset.IsCoordLe`. -/
theorem isCoordLe_def (I H : Finset α) :
    IsCoordLe I H =
      (#I = #H ∧ ∀ (r : ℕ) (hI : r < #I) (hH : r < #H),
        I.orderEmbOfFin rfl ⟨r, hI⟩ ≤ H.orderEmbOfFin rfl ⟨r, hH⟩) := rfl

/-- Unfolding equivalence for `Finset.IsCoordLe`. -/
@[grind =] theorem isCoordLe_iff {I H : Finset α} :
    IsCoordLe I H ↔
      #I = #H ∧ ∀ (r : ℕ) (hI : r < #I) (hH : r < #H),
        I.orderEmbOfFin rfl ⟨r, hI⟩ ≤ H.orderEmbOfFin rfl ⟨r, hH⟩ := Iff.rfl

/-- Coordinatewise comparable finite sets have equal cardinality. -/
theorem IsCoordLe.card_eq {I H : Finset α} (h : IsCoordLe I H) : #I = #H := h.1

/-- Explicit `orderEmbOfFin` characterization of `IsCoordLe I H` given `#I = k` and `#H = k`. -/
theorem isCoordLe_iff_orderEmbOfFin {I H : Finset α} {k : ℕ} (hI : #I = k) (hH : #H = k) :
    IsCoordLe I H ↔ ∀ r : Fin k, I.orderEmbOfFin hI r ≤ H.orderEmbOfFin hH r := by
  rw [isCoordLe_iff]
  refine ⟨fun ⟨_, hle⟩ r ↦ ?_, fun hle ↦ ⟨hI.trans hH.symm, fun r hrI hrH ↦ ?_⟩⟩
  · have h1 : I.orderEmbOfFin hI r = I.orderEmbOfFin rfl ⟨r.val, hI ▸ r.isLt⟩ :=
      orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    have h2 : H.orderEmbOfFin hH r = H.orderEmbOfFin rfl ⟨r.val, hH ▸ r.isLt⟩ :=
      orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [h1, h2]; exact hle r.val (hI ▸ r.isLt) (hH ▸ r.isLt)
  · have h1 : I.orderEmbOfFin rfl ⟨r, hrI⟩ = I.orderEmbOfFin hI ⟨r, hI ▸ hrI⟩ :=
      orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    have h2 : H.orderEmbOfFin rfl ⟨r, hrH⟩ = H.orderEmbOfFin hH ⟨r, hI ▸ hrI⟩ :=
      orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [h1, h2]; exact hle ⟨r, hI ▸ hrI⟩

/-- Reflexivity of `Finset.IsCoordLe`. -/
@[simp] theorem isCoordLe_refl (H : Finset α) : IsCoordLe H H :=
  (isCoordLe_iff_orderEmbOfFin rfl rfl).mpr fun _ ↦ le_rfl

/-- Transitivity of `Finset.IsCoordLe`. -/
theorem isCoordLe_trans {I J H : Finset α} (hIJ : IsCoordLe I J) (hJH : IsCoordLe J H) :
    IsCoordLe I H := by
  have hI : #I = #H := hIJ.card_eq.trans hJH.card_eq
  rw [isCoordLe_iff_orderEmbOfFin hI rfl]
  rw [isCoordLe_iff_orderEmbOfFin hI hJH.card_eq] at hIJ
  rw [isCoordLe_iff_orderEmbOfFin hJH.card_eq rfl] at hJH
  exact fun r ↦ (hIJ r).trans (hJH r)

/-- Antisymmetry of `Finset.IsCoordLe`. -/
theorem isCoordLe_antisymm {I H : Finset α} (hIH : IsCoordLe I H) (hHI : IsCoordLe H I) :
    I = H := by
  have hcard : #I = #H := hIH.card_eq
  have hpt : ⇑(I.orderEmbOfFin hcard) = ⇑(H.orderEmbOfFin rfl) := by
    ext r; exact le_antisymm ((isCoordLe_iff_orderEmbOfFin hcard rfl).mp hIH r)
      ((isCoordLe_iff_orderEmbOfFin rfl hcard).mp hHI r)
  calc I = univ.image (I.orderEmbOfFin hcard) := (image_orderEmbOfFin_univ I hcard).symm
    _ = univ.image (H.orderEmbOfFin rfl) := by rw [hpt]
    _ = H := image_orderEmbOfFin_univ H rfl

private lemma card_filter_le_eq_card_orderEmbOfFin (S : Finset α) {k : ℕ} (hS : #S = k) (m : α) :
    #{x ∈ S | x ≤ m} = #{r : Fin k | S.orderEmbOfFin hS r ≤ m} := by
  conv_lhs => rw [← map_orderEmbOfFin_univ S hS]
  rw [filter_map, card_map]; rfl

private lemma card_filter_le_of_isCoordLe {I H : Finset α} (hIH : IsCoordLe I H) (m : α) :
    #{x ∈ H | x ≤ m} ≤ #{x ∈ I | x ≤ m} := by
  have hI : #I = #H := hIH.card_eq
  have hord := (isCoordLe_iff_orderEmbOfFin hI rfl).mp hIH
  rw [card_filter_le_eq_card_orderEmbOfFin H rfl m, card_filter_le_eq_card_orderEmbOfFin I hI m]
  exact card_le_card fun r hr ↦ mem_filter.mpr ⟨mem_univ r, (hord r).trans (mem_filter.mp hr).2⟩

/-- Prefix-count characterization of `Finset.IsCoordLe` restricted to thresholds in `H`. -/
theorem isCoordLe_iff_forall_mem_card_filter_le {I H : Finset α} :
    IsCoordLe I H ↔ #I = #H ∧ ∀ m ∈ H, #{x ∈ H | x ≤ m} ≤ #{x ∈ I | x ≤ m} := by
  refine ⟨fun hIH ↦ ⟨hIH.card_eq, fun m _ ↦ card_filter_le_of_isCoordLe hIH m⟩, ?_⟩
  rintro ⟨hI, hcnt⟩; rw [isCoordLe_iff_orderEmbOfFin hI rfl]; intro r₀; by_contra! hlt
  set m := H.orderEmbOfFin rfl r₀
  have hle := hcnt m (orderEmbOfFin_mem H rfl r₀)
  rw [card_filter_le_eq_card_orderEmbOfFin H rfl m,
    card_filter_le_eq_card_orderEmbOfFin I hI m] at hle
  let SH : Finset (Fin #H) := {r : Fin #H | H.orderEmbOfFin rfl r ≤ m}
  let SI : Finset (Fin #H) := {r : Fin #H | I.orderEmbOfFin hI r ≤ m}
  have hsub : SI ⊆ SH.erase r₀ := fun r hr ↦ by
    have hrr₀ : r < r₀ := (I.orderEmbOfFin hI).lt_iff_lt.mp ((mem_filter.mp hr).2.trans_lt hlt)
    exact mem_erase.mpr
      ⟨hrr₀.ne, mem_filter.mpr ⟨mem_univ r, (H.orderEmbOfFin rfl).monotone hrr₀.le⟩⟩
  exact ((card_le_card hsub).trans_lt
    (card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ r₀, le_rfl⟩))).not_ge hle

/-- Prefix-count characterization of `Finset.IsCoordLe`: `IsCoordLe I H` holds iff `#I = #H` and
for every `m : α`, `#{x ∈ H | x ≤ m} ≤ #{x ∈ I | x ≤ m}`. -/
theorem isCoordLe_iff_card_filter_le {I H : Finset α} :
    IsCoordLe I H ↔ #I = #H ∧ ∀ m : α, #{x ∈ H | x ≤ m} ≤ #{x ∈ I | x ≤ m} :=
  ⟨fun hIH ↦ ⟨hIH.card_eq, card_filter_le_of_isCoordLe hIH⟩,
    fun ⟨hI, hcnt⟩ ↦ isCoordLe_iff_forall_mem_card_filter_le.mpr ⟨hI, fun m _ ↦ hcnt m⟩⟩

/-- Single-swap monotonicity: replacing `j ∈ H` by `i ∉ H` with `i < j` produces a subset strictly
below `H` in the coordinatewise partial order `IsCoordLe`. -/
theorem isCoordLe_insert_erase_of_lt {i j : α} (hij : i < j) {H : Finset α}
    (hj : j ∈ H) (hi : i ∉ H) : IsCoordLe (insert i (H.erase j)) H := by
  rw [isCoordLe_iff_card_filter_le]
  refine ⟨card_insert_erase_eq hi hj, fun m ↦ ?_⟩
  by_cases hjm : j ≤ m
  · have him : i ≤ m := hij.le.trans hjm
    have hj_mem : j ∈ {x ∈ H | x ≤ m} := mem_filter.mpr ⟨hj, hjm⟩
    have hi_not : i ∉ ({x ∈ H | x ≤ m}).erase j :=
      fun h ↦ hi (mem_filter.mp (mem_of_mem_erase h)).1
    have heq : {x ∈ insert i (H.erase j) | x ≤ m} = insert i (({x ∈ H | x ≤ m}).erase j) := by
      ext w; simp only [mem_filter, mem_insert, mem_erase]
      exact ⟨fun ⟨hw, hwm⟩ ↦ hw.elim Or.inl fun ⟨hwj, hwH⟩ ↦ Or.inr ⟨hwj, hwH, hwm⟩,
        fun hw ↦ hw.elim (fun hwi ↦ ⟨Or.inl hwi, hwi ▸ him⟩)
          fun ⟨hwj, hwH, hwm⟩ ↦ ⟨Or.inr ⟨hwj, hwH⟩, hwm⟩⟩
    rw [heq, card_insert_of_notMem hi_not, card_erase_of_mem hj_mem,
      Nat.sub_add_cancel (card_pos.mpr ⟨j, hj_mem⟩)]
  · refine card_le_card fun w hw ↦ ?_
    rcases mem_filter.mp hw with ⟨hwH, hwm⟩
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hjm (h ▸ hwm), hwH⟩), hwm⟩

private lemma exists_swap_step_mismatch {k : ℕ} {I H : Finset α} (hI : #I = k) (hH : #H = k)
    (hIH : IsCoordLe I H) (hne : I ≠ H) :
    ∃ i j : α, i < j ∧ j ∈ H ∧ i ∉ H ∧
      ∃ (hH' : #(insert i (H.erase j)) = k), IsCoordLe I (insert i (H.erase j)) ∧
        #{r : Fin k | I.orderEmbOfFin hI r ≠ (insert i (H.erase j)).orderEmbOfFin hH' r} <
          #{r : Fin k | I.orderEmbOfFin hI r ≠ H.orderEmbOfFin hH r} := by
  have hord := (isCoordLe_iff_orderEmbOfFin hI hH).mp hIH
  let D : Finset (Fin k) := {r : Fin k | I.orderEmbOfFin hI r ≠ H.orderEmbOfFin hH r}
  have hDne : D.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
    have hpt : I.orderEmbOfFin hI = H.orderEmbOfFin hH := by
      ext r; exact not_not.mp (hemp (mem_univ r))
    exact hne (by rw [← image_orderEmbOfFin_univ I hI, ← image_orderEmbOfFin_univ H hH, hpt])
  set m := D.min' hDne
  have hmD : m ∈ D := min'_mem D hDne
  have hm_ne : I.orderEmbOfFin hI m ≠ H.orderEmbOfFin hH m := (mem_filter.mp hmD).2
  have hm_lt : I.orderEmbOfFin hI m < H.orderEmbOfFin hH m := lt_of_le_of_ne (hord m) hm_ne
  have hlt_eq : ∀ r : Fin k, r < m → I.orderEmbOfFin hI r = H.orderEmbOfFin hH r := fun r hrm ↦
    by_contra fun hne' ↦ (min'_le D r (mem_filter.mpr ⟨mem_univ r, hne'⟩)).not_gt hrm
  set i := I.orderEmbOfFin hI m
  set j := H.orderEmbOfFin hH m
  have hjH : j ∈ H := orderEmbOfFin_mem H hH m
  have hiH : i ∉ H := by
    intro hi
    have hi_ran : i ∈ Set.range (H.orderEmbOfFin hH) := by rwa [range_orderEmbOfFin]
    rcases hi_ran with ⟨r, hr⟩
    rcases lt_trichotomy r m with hrm | rfl | hmr
    · exact ((I.orderEmbOfFin hI).lt_iff_lt.mpr hrm).ne ((hlt_eq r hrm).trans hr)
    · exact hm_ne hr.symm
    · exact (hm_lt.trans ((H.orderEmbOfFin hH).lt_iff_lt.mpr hmr)).ne hr.symm
  set H' := insert i (H.erase j)
  have hH'_card : #H' = k := (card_insert_erase_eq hiH hjH).trans hH
  let f' : Fin k → α := Function.update (H.orderEmbOfFin hH) m i
  have hf'_mem : ∀ r : Fin k, f' r ∈ H' := fun r ↦ by
    by_cases hrm : r = m
    · subst hrm; simp [f', H']
    · simp only [f', Function.update_of_ne hrm, H', mem_insert, mem_erase]
      exact Or.inr ⟨(H.orderEmbOfFin hH).injective.ne hrm, orderEmbOfFin_mem H hH r⟩
  have hf'_mono : StrictMono f' := fun a b hab ↦ by
    by_cases ham : a = m
    · subst ham; simp only [f', Function.update_self, Function.update_of_ne hab.ne']
      exact hm_lt.trans ((H.orderEmbOfFin hH).lt_iff_lt.mpr hab)
    · by_cases hbm : b = m
      · subst hbm; simp only [f', Function.update_of_ne ham, Function.update_self]
        rw [← hlt_eq a hab]; exact (I.orderEmbOfFin hI).lt_iff_lt.mpr hab
      · simp only [f', Function.update_of_ne ham, Function.update_of_ne hbm]
        exact (H.orderEmbOfFin hH).lt_iff_lt.mpr hab
  have hf'_eq : H'.orderEmbOfFin hH'_card = f' :=
    (orderEmbOfFin_unique hH'_card hf'_mem hf'_mono).symm
  refine ⟨i, j, hm_lt, hjH, hiH, hH'_card, ?_, ?_⟩
  · rw [isCoordLe_iff_orderEmbOfFin hI hH'_card]
    intro r; rw [congrFun hf'_eq r]
    by_cases hrm : r = m
    · subst hrm; simp [f', i]
    · simp only [f', Function.update_of_ne hrm]; exact hord r
  · have hD_er :
        ({r : Fin k | I.orderEmbOfFin hI r ≠
          (insert i (H.erase j)).orderEmbOfFin hH'_card r} : Finset (Fin k)) = D.erase m := by
      ext r; simp only [D, mem_filter, mem_univ, true_and, mem_erase]
      change I.orderEmbOfFin hI r ≠ H'.orderEmbOfFin hH'_card r ↔ r ≠ m ∧ _
      rw [congrFun hf'_eq r]
      by_cases hrm : r = m
      · subst hrm; simp [f', i]
      · simp [f', hrm]
    rw [hD_er]; exact card_erase_lt_of_mem hmD

/-- Decreasing swap-chain step: whenever `IsCoordLe I H` and `I ≠ H`, there exist `i < j` with
`j ∈ H` and `i ∉ H` such that `IsCoordLe I (insert i (H.erase j))`. -/
theorem exists_insert_erase_of_isCoordLe_ne {I H : Finset α} (hIH : IsCoordLe I H) (hne : I ≠ H) :
    ∃ i j : α, i < j ∧ j ∈ H ∧ i ∉ H ∧ IsCoordLe I (insert i (H.erase j)) := by
  obtain ⟨i, j, hij, hj, hi, _, hle, _⟩ := exists_swap_step_mismatch hIH.card_eq rfl hIH hne
  exact ⟨i, j, hij, hj, hi, hle⟩

/-- Decreasing swap-chain step on `Fin n` with strict decrease of `coordSum`: whenever
`IsCoordLe I H` and `I ≠ H`, there exist `i < j` with `j ∈ H` and `i ∉ H` such that
`IsCoordLe I (insert i (H.erase j))` and `coordSum (insert i (H.erase j)) < coordSum H`. -/
theorem exists_insert_erase_coordSum_lt_of_isCoordLe_ne {n : ℕ} {I H : Finset (Fin n)}
    (hIH : IsCoordLe I H) (hne : I ≠ H) :
    ∃ i j : Fin n, i < j ∧ j ∈ H ∧ i ∉ H ∧ IsCoordLe I (insert i (H.erase j)) ∧
      coordSum (insert i (H.erase j)) < coordSum H := by
  obtain ⟨i, j, hij, hj, hi, hle⟩ := exists_insert_erase_of_isCoordLe_ne hIH hne
  exact ⟨i, j, hij, hj, hi, hle, coordSum_insert_erase_lt hij hj hi⟩

end CoordOrder

/-! ### 3. Left-compressed and coordinatewise shifted families -/

section LeftCompressedAndShifted

variable {α : Type*} [LinearOrder α]

/-- A finite set family `ℱ` over a linearly ordered type `α` is *left-compressed* if every
elementary left-shift `coordShift i j` (`i < j`) leaves `ℱ` invariant. -/
def IsLeftCompressed (ℱ : Finset (Finset α)) : Prop :=
  ∀ i j : α, i < j → coordShift i j ℱ = ℱ

/-- Definitional unfolding of `Finset.IsLeftCompressed`. -/
theorem isLeftCompressed_def (ℱ : Finset (Finset α)) :
    IsLeftCompressed ℱ = (∀ i j : α, i < j → coordShift i j ℱ = ℱ) := rfl

/-- Unfolding equivalence for `Finset.IsLeftCompressed`. -/
@[grind =] theorem isLeftCompressed_iff {ℱ : Finset (Finset α)} :
    IsLeftCompressed ℱ ↔ ∀ i j : α, i < j → coordShift i j ℱ = ℱ := Iff.rfl

/-- The empty family is left-compressed. -/
@[simp] theorem isLeftCompressed_empty :
    IsLeftCompressed (∅ : Finset (Finset α)) := fun i j _ ↦ coordShift_empty i j

/-- Elementwise characterization of `IsLeftCompressed`: `ℱ` is invariant under all `coordShift i j`
(`i < j`) iff replacing `j ∈ A` by `i ∉ A` (`i < j`) keeps every member `A ∈ ℱ` inside `ℱ`. -/
theorem isLeftCompressed_iff_forall_mem_insert_erase {ℱ : Finset (Finset α)} :
    IsLeftCompressed ℱ ↔
      ∀ i j : α, i < j → ∀ A ∈ ℱ, j ∈ A → i ∉ A → insert i (A.erase j) ∈ ℱ := by
  rw [isLeftCompressed_iff]
  refine forall₃_congr fun i j _ ↦ ?_
  rw [← movable_eq_empty_iff_coordShift_eq, eq_empty_iff_forall_notMem]
  refine forall_congr' fun A ↦ ?_; simp only [mem_filter, not_and, not_not]
  exact ⟨fun h hA hj hi ↦ h hA hi hj, fun h hA hi hj ↦ h hA hj hi⟩

/-- Applying an elementary left-shift to a member of a left-compressed family stays in the
family. -/
theorem IsLeftCompressed.insert_erase_mem {ℱ : Finset (Finset α)} (hlc : IsLeftCompressed ℱ)
    {i j : α} (hij : i < j) {A : Finset α} (hA : A ∈ ℱ) (hj : j ∈ A) (hi : i ∉ A) :
    insert i (A.erase j) ∈ ℱ :=
  isLeftCompressed_iff_forall_mem_insert_erase.mp hlc i j hij A hA hj hi

/-- A finite set family `ℱ` over a linearly ordered type `α` is *coordinatewise shifted* if it is
downward closed under the coordinatewise partial order `IsCoordLe`. -/
def IsCoordShifted (ℱ : Finset (Finset α)) : Prop :=
  ∀ ⦃H I : Finset α⦄, H ∈ ℱ → IsCoordLe I H → I ∈ ℱ

/-- Definitional unfolding of `Finset.IsCoordShifted`. -/
theorem isCoordShifted_def (ℱ : Finset (Finset α)) :
    IsCoordShifted ℱ = (∀ ⦃H I : Finset α⦄, H ∈ ℱ → IsCoordLe I H → I ∈ ℱ) := rfl

/-- Unfolding equivalence for `Finset.IsCoordShifted`. -/
@[grind =] theorem isCoordShifted_iff {ℱ : Finset (Finset α)} :
    IsCoordShifted ℱ ↔ ∀ ⦃H I : Finset α⦄, H ∈ ℱ → IsCoordLe I H → I ∈ ℱ := Iff.rfl

/-- The empty family is coordinatewise shifted. -/
@[simp] theorem isCoordShifted_empty :
    IsCoordShifted (∅ : Finset (Finset α)) := fun _ _ h ↦ (notMem_empty _ h).elim

/-- **Fundamental equivalence of shifting**: a finite set family over a linearly ordered type is
coordinatewise shifted (`IsCoordShifted`) if and only if it is left-compressed
(`IsLeftCompressed`). -/
theorem isCoordShifted_iff_isLeftCompressed {ℱ : Finset (Finset α)} :
    IsCoordShifted ℱ ↔ IsLeftCompressed ℱ := by
  constructor
  · intro hsh; rw [isLeftCompressed_iff_forall_mem_insert_erase]
    exact fun i j hij A hA hj hi ↦ hsh hA (isCoordLe_insert_erase_of_lt hij hj hi)
  · intro hlc H I hH hIH
    suffices haux : ∀ (d : ℕ) (H' : Finset α) (hI : #I = #H) (hH' : #H' = #H),
        #{r : Fin #H | I.orderEmbOfFin hI r ≠ H'.orderEmbOfFin hH' r} = d →
        H' ∈ ℱ → IsCoordLe I H' → I ∈ ℱ from haux _ H hIH.card_eq rfl rfl hH hIH
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro H' hI hH' hd hH'ℱ hIH'
      by_cases heq : I = H'
      · exact heq ▸ hH'ℱ
      · obtain ⟨i, j, hij, hj, hi, hH'', hIH'', hlt⟩ :=
          exists_swap_step_mismatch hI hH' hIH' heq
        exact ih _ (hd ▸ hlt) (insert i (H'.erase j)) hI hH'' rfl
          (hlc.insert_erase_mem hij hH'ℱ hj hi) hIH''

/-- A family on `Fin n` fails to be left-compressed iff some elementary left-shift (`i < j`)
strictly decreases its total coordinate sum `familyCoordSum`. -/
theorem not_isLeftCompressed_iff_exists_coordShift_lt {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ¬ IsLeftCompressed ℱ ↔
      ∃ i j : Fin n, i < j ∧ familyCoordSum (coordShift i j ℱ) < familyCoordSum ℱ := by
  rw [isLeftCompressed_iff]; push Not
  exact exists_congr fun i ↦ exists_congr fun j ↦
    and_congr_right fun hij ↦ (familyCoordSum_coordShift_lt_iff hij).symm

/-- A family on `Fin n` fails to be coordinatewise shifted iff some elementary left-shift (`i < j`)
strictly decreases its total coordinate sum `familyCoordSum`. -/
theorem not_isCoordShifted_iff_exists_coordShift_lt {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ¬ IsCoordShifted ℱ ↔
      ∃ i j : Fin n, i < j ∧ familyCoordSum (coordShift i j ℱ) < familyCoordSum ℱ := by
  rw [isCoordShifted_iff_isLeftCompressed, not_isLeftCompressed_iff_exists_coordShift_lt]

/-- Reflexive-transitive reachability via elementary left-shifts `coordShift i j` (`i < j`). -/
def IsCoordShiftReachable (ℱ ℱ' : Finset (Finset α)) : Prop :=
  Relation.ReflTransGen (fun 𝒜 ℬ ↦ ∃ i j : α, i < j ∧ ℬ = coordShift i j 𝒜) ℱ ℱ'

/-- Definitional unfolding of `Finset.IsCoordShiftReachable`. -/
theorem isCoordShiftReachable_def (ℱ ℱ' : Finset (Finset α)) :
    IsCoordShiftReachable ℱ ℱ' =
      Relation.ReflTransGen (fun 𝒜 ℬ ↦ ∃ i j : α, i < j ∧ ℬ = coordShift i j 𝒜) ℱ ℱ' := rfl

/-- Unfolding equivalence for `Finset.IsCoordShiftReachable`. -/
@[grind =] theorem isCoordShiftReachable_iff {ℱ ℱ' : Finset (Finset α)} :
    IsCoordShiftReachable ℱ ℱ' ↔
      Relation.ReflTransGen (fun 𝒜 ℬ ↦ ∃ i j : α, i < j ∧ ℬ = coordShift i j 𝒜) ℱ ℱ' := Iff.rfl

@[simp] theorem isCoordShiftReachable_refl (ℱ : Finset (Finset α)) :
    IsCoordShiftReachable ℱ ℱ := Relation.ReflTransGen.refl

/-- A single elementary left-shift `coordShift i j` (`i < j`) is reachable in one step. -/
theorem isCoordShiftReachable_step {i j : α} (hij : i < j) (ℱ : Finset (Finset α)) :
    IsCoordShiftReachable ℱ (coordShift i j ℱ) :=
  Relation.ReflTransGen.single ⟨i, j, hij, rfl⟩

/-- Transitivity of `Finset.IsCoordShiftReachable`. -/
theorem IsCoordShiftReachable.trans {ℱ₁ ℱ₂ ℱ₃ : Finset (Finset α)}
    (h₁₂ : IsCoordShiftReachable ℱ₁ ℱ₂) (h₂₃ : IsCoordShiftReachable ℱ₂ ℱ₃) :
    IsCoordShiftReachable ℱ₁ ℱ₃ := Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Preservation of an arbitrary shift-invariant predicate along `IsCoordShiftReachable`. -/
theorem IsCoordShiftReachable.preserve {P : Finset (Finset α) → Prop}
    {ℱ ℱ' : Finset (Finset α)} (hreach : IsCoordShiftReachable ℱ ℱ') (hP : P ℱ)
    (hshift : ∀ ⦃𝒜 : Finset (Finset α)⦄, P 𝒜 → ∀ i j : α, i < j → P (coordShift i j 𝒜)) :
    P ℱ' := by
  induction hreach with
  | refl => exact hP
  | tail _ hstep ih => rcases hstep with ⟨i, j, hij, rfl⟩; exact hshift ih i j hij

/-- Any family reachable by elementary left-shifts has the same cardinality. -/
theorem IsCoordShiftReachable.card_eq {ℱ ℱ' : Finset (Finset α)}
    (hreach : IsCoordShiftReachable ℱ ℱ') : #ℱ' = #ℱ :=
  hreach.preserve (P := fun 𝒜 ↦ #𝒜 = #ℱ) rfl fun _ ih i j _ ↦ (card_coordShift i j _).trans ih

/-- Any family reachable by elementary left-shifts has the same total member-size sum. -/
theorem IsCoordShiftReachable.sum_card_eq {ℱ ℱ' : Finset (Finset α)}
    (hreach : IsCoordShiftReachable ℱ ℱ') : ∑ A ∈ ℱ', #A = ∑ A ∈ ℱ, #A :=
  hreach.preserve (P := fun 𝒜 ↦ ∑ A ∈ 𝒜, #A = ∑ A ∈ ℱ, #A) rfl
    fun _ ih i j _ ↦ (sum_card_coordShift i j _).trans ih

/-- Any family reachable by elementary left-shifts preserves `Set.Sized r`. -/
theorem IsCoordShiftReachable.sized {r : ℕ} {ℱ ℱ' : Finset (Finset α)}
    (hreach : IsCoordShiftReachable ℱ ℱ') (hsz : (ℱ : Set (Finset α)).Sized r) :
    (ℱ' : Set (Finset α)).Sized r :=
  hreach.preserve (P := fun 𝒜 ↦ (𝒜 : Set (Finset α)).Sized r) hsz
    fun _ ih _ _ _ ↦ Set.Sized.coordShift ih

/-- Finite termination of elementary left-shifts on any finite linearly ordered type: every
family `ℱ` reaches a left-compressed family `ℱ'` via finitely many `coordShift i j` (`i < j`),
preserving cardinality, total member-size sum, and `Set.Sized r`. -/
theorem exists_isCoordShiftReachable_isLeftCompressed [Finite α] (ℱ : Finset (Finset α)) :
    ∃ ℱ' : Finset (Finset α),
      IsCoordShiftReachable ℱ ℱ' ∧ IsLeftCompressed ℱ' ∧ #ℱ' = #ℱ ∧
        ∑ A ∈ ℱ', #A = ∑ A ∈ ℱ, #A ∧
        ∀ r, (ℱ : Set (Finset α)).Sized r → (ℱ' : Set (Finset α)).Sized r := by
  cases nonempty_fintype α
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq (α := α) rfl).symm
  let w : Finset (Finset α) → ℕ := fun 𝒜 ↦ ∑ A ∈ 𝒜, ∑ x ∈ A, (e x).val
  suffices hmain : ∀ (m : ℕ) (𝒜 : Finset (Finset α)), w 𝒜 = m →
      ∃ ℱ' : Finset (Finset α), IsCoordShiftReachable 𝒜 ℱ' ∧ IsLeftCompressed ℱ' by
    obtain ⟨ℱ', hreach, hlc⟩ := hmain (w ℱ) ℱ rfl
    exact ⟨ℱ', hreach, hlc, hreach.card_eq, hreach.sum_card_eq, fun _ hr ↦ hreach.sized hr⟩
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro 𝒜 hm
    by_cases hlc : IsLeftCompressed 𝒜
    · exact ⟨𝒜, isCoordShiftReachable_refl 𝒜, hlc⟩
    · rw [isLeftCompressed_iff] at hlc; push Not at hlc
      obtain ⟨i, j, hij, hne⟩ := hlc
      have hlt : w (coordShift i j 𝒜) < w 𝒜 :=
        sum_weight_coordShift_lt_of_ne (w := fun x ↦ (e x).val) (e.lt_iff_lt.mpr hij) hne
      obtain ⟨ℱ', hreach, hlc'⟩ := ih _ (hm ▸ hlt) (coordShift i j 𝒜) rfl
      exact ⟨ℱ', (isCoordShiftReachable_step hij 𝒜).trans hreach, hlc'⟩

/-- Invariant-preserving coordinate-shift termination: given any predicate `P` preserved by every
elementary left-shift `coordShift i j` (`i < j`), if `P ℱ` then `ℱ` reaches a left-compressed
family `ℱ'` satisfying `P ℱ'`, `#ℱ' = #ℱ`, and `∑ A ∈ ℱ', #A = ∑ A ∈ ℱ, #A`. -/
theorem exists_isCoordShiftReachable_isLeftCompressed_of_invariant [Finite α]
    {P : Finset (Finset α) → Prop} {ℱ : Finset (Finset α)} (hP : P ℱ)
    (hshift : ∀ ⦃𝒜 : Finset (Finset α)⦄, P 𝒜 → ∀ i j : α, i < j → P (coordShift i j 𝒜)) :
    ∃ ℱ' : Finset (Finset α),
      IsCoordShiftReachable ℱ ℱ' ∧ IsLeftCompressed ℱ' ∧ P ℱ' ∧ #ℱ' = #ℱ ∧
        ∑ A ∈ ℱ', #A = ∑ A ∈ ℱ, #A := by
  obtain ⟨ℱ', hreach, hlc, hcard, hsum, _⟩ := exists_isCoordShiftReachable_isLeftCompressed ℱ
  exact ⟨ℱ', hreach, hlc, hreach.preserve hP hshift, hcard, hsum⟩

end LeftCompressedAndShifted

/-! ### 4. Initial segments and last-element trace projections on `Fin (n + 1)` -/

section InitialSegmentAndTraces

/-- The initial segment `{x : Fin n | x.val < m}` of `Fin n`. -/
def finInitialSegment (n m : ℕ) : Finset (Fin n) := univ.filter fun x : Fin n ↦ x.val < m

/-- Definitional unfolding of `Finset.finInitialSegment`. -/
theorem finInitialSegment_def (n m : ℕ) :
    finInitialSegment n m = univ.filter fun x : Fin n ↦ x.val < m := rfl

@[simp, grind =] theorem mem_finInitialSegment {n m : ℕ} {x : Fin n} :
    x ∈ finInitialSegment n m ↔ x.val < m := by simp [finInitialSegment_def]

@[simp] theorem finInitialSegment_zero (n : ℕ) : finInitialSegment n 0 = ∅ := by ext x; simp

/-- When `n ≤ m`, the initial segment `finInitialSegment n m` equals `univ`. -/
theorem finInitialSegment_eq_univ {n m : ℕ} (h : n ≤ m) : finInitialSegment n m = univ := by
  ext x; simp only [mem_finInitialSegment, mem_univ, iff_true]; exact lt_of_lt_of_le x.isLt h

/-- Monotonicity of `finInitialSegment` in the upper bound `m`. -/
theorem finInitialSegment_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    finInitialSegment n m₁ ⊆ finInitialSegment n m₂ := fun _ hx ↦
  mem_finInitialSegment.mpr (lt_of_lt_of_le (mem_finInitialSegment.mp hx) h)

/-- Exact cardinality of `finInitialSegment n m`: `#(finInitialSegment n m) = min n m`. -/
@[simp] theorem card_finInitialSegment (n m : ℕ) : #(finInitialSegment n m) = min n m := by
  have heq : finInitialSegment n m =
      (Finset.range (min n m)).attach.image fun x ↦ ⟨x.val, lt_of_lt_of_le (mem_range.mp x.2)
        (min_le_left n m)⟩ := by
    ext y
    simp only [mem_finInitialSegment, mem_image, mem_attach, true_and, Subtype.exists, mem_range]
    exact ⟨fun hy ↦ ⟨y.val, lt_min y.isLt hy, rfl⟩,
      fun ⟨k, hk, hky⟩ ↦ by have : y.val = k := congrArg Fin.val hky.symm; omega⟩
  rw [heq, card_image_of_injective _ fun a b hab ↦ Subtype.ext (congrArg Fin.val hab),
    card_attach, card_range]

/-- When `m ≤ n`, `#(finInitialSegment n m) = m`. -/
theorem card_finInitialSegment_of_le {n m : ℕ} (h : m ≤ n) : #(finInitialSegment n m) = m := by
  rw [card_finInitialSegment, min_eq_right h]

/-- Trace projection on `Fin (n + 1)` casting down sets avoiding `Fin.last n` to `Finset (Fin n)`
via `Fin.castSucc`. -/
noncomputable def finTraceNotMemLast {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1)))) :
    Finset (Finset (Fin n)) :=
  ({A ∈ ℱ | Fin.last n ∉ A}).image fun A ↦ A.preimage Fin.castSucc (Fin.castSucc_injective n).injOn

/-- Definitional unfolding of `Finset.finTraceNotMemLast`. -/
theorem finTraceNotMemLast_def {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1)))) :
    finTraceNotMemLast ℱ =
      ({A ∈ ℱ | Fin.last n ∉ A}).image
        fun A ↦ A.preimage Fin.castSucc (Fin.castSucc_injective n).injOn := rfl

/-- Trace projection on `Fin (n + 1)` casting down `A.erase (Fin.last n)` for sets containing
`Fin.last n` to `Finset (Fin n)` via `Fin.castSucc`. -/
noncomputable def finTraceMemLast {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1)))) :
    Finset (Finset (Fin n)) :=
  ({A ∈ ℱ | Fin.last n ∈ A}).image
    fun A ↦ (A.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn

/-- Definitional unfolding of `Finset.finTraceMemLast`. -/
theorem finTraceMemLast_def {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1)))) :
    finTraceMemLast ℱ =
      ({A ∈ ℱ | Fin.last n ∈ A}).image
        fun A ↦ (A.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn := rfl

private lemma preimage_castSucc_map {n : ℕ} (B : Finset (Fin n)) :
    (B.map Fin.castSuccEmb).preimage Fin.castSucc (Fin.castSucc_injective n).injOn = B := by
  ext x; simp

private lemma map_castSuccEmb_preimage {n : ℕ} {A : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∉ A) :
    (A.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).map Fin.castSuccEmb = A := by
  ext z; simp only [mem_map, mem_preimage, Fin.castSuccEmb_apply]
  refine ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ?_⟩
  have hne : z ≠ Fin.last n := fun h ↦ hlast (h ▸ hz)
  exact ⟨z.castPred hne, by simpa [Fin.castSucc_castPred z hne] using hz,
    Fin.castSucc_castPred z hne⟩

private lemma last_notMem_map_castSuccEmb {n : ℕ} (B : Finset (Fin n)) :
    Fin.last n ∉ B.map Fin.castSuccEmb := by
  simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  exact fun x _ ↦ Fin.castSucc_ne_last x

@[simp, grind =] theorem mem_finTraceNotMemLast {n : ℕ} {ℱ : Finset (Finset (Fin (n + 1)))}
    {B : Finset (Fin n)} : B ∈ finTraceNotMemLast ℱ ↔ B.map Fin.castSuccEmb ∈ ℱ := by
  rw [finTraceNotMemLast_def, mem_image]
  refine ⟨fun ⟨A, hA, hAB⟩ ↦ ?_, fun hB ↦ ⟨B.map Fin.castSuccEmb,
    mem_filter.mpr ⟨hB, last_notMem_map_castSuccEmb B⟩, preimage_castSucc_map B⟩⟩
  rw [← hAB, map_castSuccEmb_preimage (mem_filter.mp hA).2]; exact (mem_filter.mp hA).1

@[simp, grind =] theorem mem_finTraceMemLast {n : ℕ} {ℱ : Finset (Finset (Fin (n + 1)))}
    {B : Finset (Fin n)} :
    B ∈ finTraceMemLast ℱ ↔ insert (Fin.last n) (B.map Fin.castSuccEmb) ∈ ℱ := by
  rw [finTraceMemLast_def, mem_image]
  refine ⟨fun ⟨A, hA, hAB⟩ ↦ ?_, fun hB ↦ ⟨insert (Fin.last n) (B.map Fin.castSuccEmb),
    mem_filter.mpr ⟨hB, mem_insert_self _ _⟩,
    by rw [erase_insert (last_notMem_map_castSuccEmb B), preimage_castSucc_map]⟩⟩
  rw [← hAB, map_castSuccEmb_preimage (notMem_erase _ _), insert_erase (mem_filter.mp hA).2]
  exact (mem_filter.mp hA).1

@[simp] theorem finTraceNotMemLast_empty (n : ℕ) :
    finTraceNotMemLast (∅ : Finset (Finset (Fin (n + 1)))) = ∅ := by ext B; simp

@[simp] theorem finTraceMemLast_empty (n : ℕ) :
    finTraceMemLast (∅ : Finset (Finset (Fin (n + 1)))) = ∅ := by ext B; simp

/-- Cardinality of `finTraceNotMemLast ℱ` equals the number of members avoiding `Fin.last n`. -/
theorem card_finTraceNotMemLast {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1)))) :
    #(finTraceNotMemLast ℱ) = #{A ∈ ℱ | Fin.last n ∉ A} := by
  rw [finTraceNotMemLast_def, card_image_of_injOn]
  intro A₁ hA₁ A₂ hA₂ heq
  have h1 := map_castSuccEmb_preimage (mem_filter.mp hA₁).2
  have h2 := map_castSuccEmb_preimage (mem_filter.mp hA₂).2
  dsimp only at heq; rw [← h1, ← h2, heq]

/-- Cardinality of `finTraceMemLast ℱ` equals the number of members containing `Fin.last n`. -/
theorem card_finTraceMemLast {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1)))) :
    #(finTraceMemLast ℱ) = #{A ∈ ℱ | Fin.last n ∈ A} := by
  rw [finTraceMemLast_def, card_image_of_injOn]
  intro A₁ hA₁ A₂ hA₂ heq
  have h1 := map_castSuccEmb_preimage (notMem_erase (Fin.last n) A₁)
  have h2 := map_castSuccEmb_preimage (notMem_erase (Fin.last n) A₂)
  dsimp only at heq
  have her : A₁.erase (Fin.last n) = A₂.erase (Fin.last n) := by rw [← h1, ← h2, heq]
  rw [← insert_erase (mem_filter.mp hA₁).2, ← insert_erase (mem_filter.mp hA₂).2, her]

/-- Exact trace partition identity on `Fin (n + 1)`: `#ℱ = #(finTraceNotMemLast ℱ) +
#(finTraceMemLast ℱ)`. -/
theorem card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast {n : ℕ}
    (ℱ : Finset (Finset (Fin (n + 1)))) :
    #ℱ = #(finTraceNotMemLast ℱ) + #(finTraceMemLast ℱ) := by
  rw [card_finTraceNotMemLast ℱ, card_finTraceMemLast ℱ]
  exact (Finset.card_filter_add_card_filter_not (s := ℱ) (fun A ↦ Fin.last n ∈ A)).symm.trans
    (Nat.add_comm _ _)

/-- `finTraceNotMemLast` preserves `Set.Sized k`. -/
theorem sized_finTraceNotMemLast {n k : ℕ} {ℱ : Finset (Finset (Fin (n + 1)))}
    (hsz : (ℱ : Set (Finset (Fin (n + 1)))).Sized k) :
    (finTraceNotMemLast ℱ : Set (Finset (Fin n))).Sized k := fun B hB ↦ by
  simpa only [card_map] using hsz (mem_finTraceNotMemLast.mp hB)

/-- `finTraceMemLast` maps a `k`-uniform family to a `(k - 1)`-uniform family. -/
theorem sized_finTraceMemLast {n k : ℕ} {ℱ : Finset (Finset (Fin (n + 1)))}
    (hsz : (ℱ : Set (Finset (Fin (n + 1)))).Sized k) :
    (finTraceMemLast ℱ : Set (Finset (Fin n))).Sized (k - 1) := fun B hB ↦ by
  have hcard := hsz (mem_finTraceMemLast.mp hB)
  rw [card_insert_of_notMem (last_notMem_map_castSuccEmb B), card_map] at hcard; omega

/-- `finTraceNotMemLast` preserves `IsLeftCompressed`. -/
theorem isLeftCompressed_finTraceNotMemLast {n : ℕ} {ℱ : Finset (Finset (Fin (n + 1)))}
    (hlc : IsLeftCompressed ℱ) : IsLeftCompressed (finTraceNotMemLast ℱ) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij B hB hj hi; rw [mem_finTraceNotMemLast] at hB ⊢; rw [map_insert, map_erase]
  exact hlc.insert_erase_mem (Fin.castSucc_lt_castSucc_iff.mpr hij) hB
    (mem_map_of_mem Fin.castSuccEmb hj) (by simpa using hi)

/-- `finTraceMemLast` preserves `IsLeftCompressed`. -/
theorem isLeftCompressed_finTraceMemLast {n : ℕ} {ℱ : Finset (Finset (Fin (n + 1)))}
    (hlc : IsLeftCompressed ℱ) : IsLeftCompressed (finTraceMemLast ℱ) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij B hB hj hi; rw [mem_finTraceMemLast] at hB ⊢; rw [map_insert, map_erase]
  have hsh := hlc.insert_erase_mem (Fin.castSucc_lt_castSucc_iff.mpr hij) hB
    (mem_insert_of_mem (mem_map_of_mem Fin.castSuccEmb hj)) (by simp [hi])
  have hcomm :
      insert (Fin.last n) (insert (Fin.castSuccEmb i)
        ((B.map Fin.castSuccEmb).erase (Fin.castSuccEmb j))) =
      insert (Fin.castSuccEmb i)
        ((insert (Fin.last n) (B.map Fin.castSuccEmb)).erase (Fin.castSuccEmb j)) := by
    ext z; simp only [mem_insert, mem_erase, Fin.castSuccEmb_apply]
    constructor
    · rintro (rfl | rfl | ⟨hzj, hzB⟩)
      · exact Or.inr ⟨(Fin.castSucc_ne_last j).symm, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hzj, Or.inr hzB⟩
    · rintro (rfl | ⟨hzj, rfl | hzB⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hzj, hzB⟩)
  rwa [hcomm]

end InitialSegmentAndTraces

/-! ### 5. Upward shifting and simultaneous termination -/

section UpwardShifting

variable {α : Type*} [DecidableEq α]

/-- Single-step upward replacement `insert G (ℱ.erase F)` of a member `F` by `G` in `ℱ`. -/
def upwardShift (ℱ : Finset (Finset α)) (F G : Finset α) : Finset (Finset α) :=
  insert G (ℱ.erase F)

/-- Definitional unfolding of `Finset.upwardShift`. -/
theorem upwardShift_def (ℱ : Finset (Finset α)) (F G : Finset α) :
    upwardShift ℱ F G = insert G (ℱ.erase F) := rfl

@[simp, grind =] theorem mem_upwardShift {ℱ : Finset (Finset α)} {F G A : Finset α} :
    A ∈ upwardShift ℱ F G ↔ A = G ∨ (A ≠ F ∧ A ∈ ℱ) := by simp [upwardShift_def]

@[simp] theorem upwardShift_empty (F G : Finset α) :
    upwardShift (∅ : Finset (Finset α)) F G = {G} := by simp [upwardShift_def]

/-- Replacing `F ∈ ℱ` by `G ∉ ℱ` preserves family cardinality. -/
theorem card_upwardShift {ℱ : Finset (Finset α)} {F G : Finset α} (hF : F ∈ ℱ) (hG : G ∉ ℱ) :
    #(upwardShift ℱ F G) = #ℱ := by
  rw [upwardShift_def, card_insert_of_notMem (fun h ↦ hG (mem_of_mem_erase h)),
    card_erase_of_mem hF, Nat.sub_add_cancel (card_pos.mpr ⟨F, hF⟩)]

/-- Replacing `F ∈ ℱ` by a strict superset `G ∉ ℱ` strictly increases `∑ A ∈ ℱ, #A`. -/
theorem sum_card_lt_upwardShift {ℱ : Finset (Finset α)} {F G : Finset α}
    (hF : F ∈ ℱ) (hG : G ∉ ℱ) (hFG : F ⊂ G) :
    (∑ A ∈ ℱ, #A) < ∑ A ∈ upwardShift ℱ F G, #A := by
  have hlt : #F < #G := card_lt_card hFG
  have hsplit : (∑ A ∈ ℱ.erase F, #A) + #F = ∑ A ∈ ℱ, #A := sum_erase_add ℱ card hF
  rw [upwardShift_def, sum_insert (fun h ↦ hG (mem_of_mem_erase h))]; omega

/-- Single-step upward-shifting relation: `ℱ'` is obtained from `ℱ` by replacing some `F ∈ ℱ`
with a strict superset `G ∉ ℱ`. -/
def IsUpwardShiftStep (ℱ ℱ' : Finset (Finset α)) : Prop :=
  ∃ F G : Finset α, F ∈ ℱ ∧ G ∉ ℱ ∧ F ⊂ G ∧ ℱ' = upwardShift ℱ F G

/-- Definitional unfolding of `Finset.IsUpwardShiftStep`. -/
theorem isUpwardShiftStep_def (ℱ ℱ' : Finset (Finset α)) :
    IsUpwardShiftStep ℱ ℱ' =
      (∃ F G : Finset α, F ∈ ℱ ∧ G ∉ ℱ ∧ F ⊂ G ∧ ℱ' = upwardShift ℱ F G) := rfl

/-- Unfolding equivalence for `Finset.IsUpwardShiftStep`. -/
@[grind =] theorem isUpwardShiftStep_iff {ℱ ℱ' : Finset (Finset α)} :
    IsUpwardShiftStep ℱ ℱ' ↔
      ∃ F G : Finset α, F ∈ ℱ ∧ G ∉ ℱ ∧ F ⊂ G ∧ ℱ' = upwardShift ℱ F G := Iff.rfl

/-- Non-strict subset characterization of `Finset.IsUpwardShiftStep`: `F ∈ ℱ` and `G ∉ ℱ` force
`F ≠ G`, so `F ⊂ G` and `F ⊆ G` are equivalent. -/
theorem isUpwardShiftStep_iff_subset {ℱ ℱ' : Finset (Finset α)} :
    IsUpwardShiftStep ℱ ℱ' ↔
      ∃ F G : Finset α, F ∈ ℱ ∧ G ∉ ℱ ∧ F ⊆ G ∧ ℱ' = upwardShift ℱ F G := by
  rw [isUpwardShiftStep_iff]; refine exists_congr fun F ↦ exists_congr fun G ↦ ?_
  exact ⟨fun ⟨hF, hG, hFG, hup⟩ ↦ ⟨hF, hG, hFG.subset, hup⟩,
    fun ⟨hF, hG, hFG, hup⟩ ↦ ⟨hF, hG, ssubset_iff_subset_ne.mpr ⟨hFG, fun h ↦ hG (h ▸ hF)⟩, hup⟩⟩

/-- A single upward-shift step preserves family cardinality. -/
theorem card_eq_of_isUpwardShiftStep {ℱ ℱ' : Finset (Finset α)}
    (h : IsUpwardShiftStep ℱ ℱ') : #ℱ' = #ℱ := by
  rcases h with ⟨F, G, hF, hG, _, rfl⟩; exact card_upwardShift hF hG

/-- A single upward-shift step strictly increases the total member-size sum `∑ A ∈ ℱ, #A`. -/
theorem sum_card_lt_of_isUpwardShiftStep {ℱ ℱ' : Finset (Finset α)}
    (h : IsUpwardShiftStep ℱ ℱ') : (∑ A ∈ ℱ, #A) < ∑ A ∈ ℱ', #A := by
  rcases h with ⟨F, G, hF, hG, hFG, rfl⟩; exact sum_card_lt_upwardShift hF hG hFG

/-- Reflexive-transitive closure of `Finset.IsUpwardShiftStep`. -/
def IsUpShifted (ℱ ℱ' : Finset (Finset α)) : Prop :=
  Relation.ReflTransGen IsUpwardShiftStep ℱ ℱ'

/-- Definitional unfolding of `Finset.IsUpShifted`. -/
theorem isUpShifted_def (ℱ ℱ' : Finset (Finset α)) :
    IsUpShifted ℱ ℱ' = Relation.ReflTransGen IsUpwardShiftStep ℱ ℱ' := rfl

/-- Unfolding equivalence for `Finset.IsUpShifted`. -/
@[grind =] theorem isUpShifted_iff {ℱ ℱ' : Finset (Finset α)} :
    IsUpShifted ℱ ℱ' ↔ Relation.ReflTransGen IsUpwardShiftStep ℱ ℱ' := Iff.rfl

/-- Reflexivity of `Finset.IsUpShifted`. -/
@[simp] theorem isUpShifted_refl (ℱ : Finset (Finset α)) : IsUpShifted ℱ ℱ :=
  Relation.ReflTransGen.refl

/-- A single upward-shift step witnesses `IsUpShifted`. -/
theorem IsUpwardShiftStep.isUpShifted {ℱ ℱ' : Finset (Finset α)}
    (h : IsUpwardShiftStep ℱ ℱ') : IsUpShifted ℱ ℱ' := Relation.ReflTransGen.single h

/-- Transitivity of `Finset.IsUpShifted`. -/
theorem IsUpShifted.trans {ℱ₁ ℱ₂ ℱ₃ : Finset (Finset α)}
    (h₁₂ : IsUpShifted ℱ₁ ℱ₂) (h₂₃ : IsUpShifted ℱ₂ ℱ₃) : IsUpShifted ℱ₁ ℱ₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Preservation of any upward-shift-invariant predicate along `IsUpShifted`. -/
theorem IsUpShifted.preserve {P : Finset (Finset α) → Prop} {ℱ ℱ' : Finset (Finset α)}
    (h : IsUpShifted ℱ ℱ') (hP : P ℱ)
    (hstep : ∀ ⦃𝒜 ℬ : Finset (Finset α)⦄, P 𝒜 → IsUpwardShiftStep 𝒜 ℬ → P ℬ) : P ℱ' := by
  induction h with
  | refl => exact hP
  | tail _ hs ih => exact hstep ih hs

/-- Iterated upward shifting preserves family cardinality. -/
theorem card_eq_of_isUpShifted {ℱ ℱ' : Finset (Finset α)} (h : IsUpShifted ℱ ℱ') :
    #ℱ' = #ℱ :=
  h.preserve (P := fun 𝒜 ↦ #𝒜 = #ℱ) rfl fun _ _ ih hs ↦
    (card_eq_of_isUpwardShiftStep hs).trans ih

/-- Iterated upward shifting does not decrease `∑ A ∈ ℱ, #A`. -/
theorem sum_card_le_of_isUpShifted {ℱ ℱ' : Finset (Finset α)} (h : IsUpShifted ℱ ℱ') :
    (∑ A ∈ ℱ, #A) ≤ ∑ A ∈ ℱ', #A := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (sum_card_lt_of_isUpwardShiftStep hs).le

end UpwardShifting

section UpwardTermination

/-- Subset characterization of upward-closed finite set families (`IsUpperSet`). -/
theorem coe_isUpperSet_iff {α : Type*} {ℱ : Finset (Finset α)} :
    IsUpperSet (ℱ : Set (Finset α)) ↔ ∀ ⦃F G : Finset α⦄, F ∈ ℱ → F ⊆ G → G ∈ ℱ :=
  ⟨fun h _ _ hF hFG ↦ h hFG hF, fun h _ _ hFG hF ↦ h hF hFG⟩

/-- Strict-subset characterization of upward-closed finite set families (`IsUpperSet`). -/
theorem coe_isUpperSet_iff_ssubset {α : Type*} {ℱ : Finset (Finset α)} :
    IsUpperSet (ℱ : Set (Finset α)) ↔ ∀ ⦃F G : Finset α⦄, F ∈ ℱ → F ⊂ G → G ∈ ℱ := by
  rw [coe_isUpperSet_iff]
  refine ⟨fun h F G hF hFG ↦ h hF hFG.subset, fun h F G hF hFG ↦ ?_⟩
  rcases eq_or_ssubset_of_subset hFG with rfl | hss
  · exact hF
  · exact h hF hss

private lemma sum_card_le_card_mul_fintype_card {α : Type*} [Fintype α]
    (ℱ : Finset (Finset α)) : (∑ A ∈ ℱ, #A) ≤ #ℱ * Fintype.card α := by
  calc ∑ A ∈ ℱ, #A
    _ ≤ ∑ _A ∈ ℱ, Fintype.card α := Finset.sum_le_sum fun A _ ↦ A.card_le_univ
    _ = #ℱ * Fintype.card α := by rw [sum_const, Nat.nsmul_eq_mul]

private lemma exists_isUpwardShiftStep_of_not_isUpperSet {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hnot : ¬ IsUpperSet (ℱ : Set (Finset α))) :
    ∃ ℱ' : Finset (Finset α), IsUpwardShiftStep ℱ ℱ' := by
  rw [coe_isUpperSet_iff_ssubset] at hnot; push Not at hnot
  rcases hnot with ⟨F, G, hF, hFG, hG⟩; exact ⟨upwardShift ℱ F G, F, G, hF, hG, hFG, rfl⟩

/-- Finite termination of upward shifting: on any finite type `α`, every family `ℱ` admits an
up-shifted version `ℱ'` that is upward-closed (`IsUpperSet`) and satisfies `#ℱ' = #ℱ`. -/
theorem exists_isUpShifted_isUpperSet {α : Type*} [Finite α] [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    ∃ ℱ' : Finset (Finset α),
      IsUpShifted ℱ ℱ' ∧ IsUpperSet (ℱ' : Set (Finset α)) ∧ #ℱ' = #ℱ := by
  cases nonempty_fintype α
  suffices h : ∀ (w : ℕ) (𝒜 : Finset (Finset α)),
      #𝒜 * Fintype.card α - ∑ A ∈ 𝒜, #A = w →
      ∃ ℱ' : Finset (Finset α), IsUpShifted 𝒜 ℱ' ∧ IsUpperSet (ℱ' : Set (Finset α)) by
    obtain ⟨ℱ', hup, hus⟩ := h _ ℱ rfl
    exact ⟨ℱ', hup, hus, card_eq_of_isUpShifted hup⟩
  intro w; induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro 𝒜 hw
    by_cases hus : IsUpperSet (𝒜 : Set (Finset α))
    · exact ⟨𝒜, isUpShifted_refl 𝒜, hus⟩
    · obtain ⟨ℬ, hstep⟩ := exists_isUpwardShiftStep_of_not_isUpperSet hus
      have hlt := sum_card_lt_of_isUpwardShiftStep hstep
      have hcard := card_eq_of_isUpwardShiftStep hstep
      have hub := sum_card_le_card_mul_fintype_card ℬ; rw [hcard] at hub
      have hwlt : #ℬ * Fintype.card α - ∑ A ∈ ℬ, #A < w := by rw [← hw, hcard]; omega
      obtain ⟨ℱ', hup, hus'⟩ := ih _ hwlt ℬ rfl
      exact ⟨ℱ', hstep.isUpShifted.trans hup, hus'⟩

/-- **Simultaneous termination into `IsUpperSet ∧ IsLeftCompressed`**: on any finite linearly
ordered type `α`, given any predicate `P : Finset (Finset α) → Prop` invariant under elementary
left-shifts `coordShift i j` (`i < j`) and under single upward-shift steps `IsUpwardShiftStep`, if
`P ℱ`, then there exists `ℱ'` satisfying `P ℱ'`, `#ℱ' = #ℱ`, `IsUpperSet (ℱ' : Set (Finset α))`,
and `IsLeftCompressed ℱ'`. -/
theorem exists_isUpperSet_and_isLeftCompressed_of_invariant {α : Type*} [LinearOrder α] [Finite α]
    {P : Finset (Finset α) → Prop} {ℱ : Finset (Finset α)} (hP : P ℱ)
    (hshift : ∀ ⦃𝒜 : Finset (Finset α)⦄, P 𝒜 → ∀ i j : α, i < j → P (coordShift i j 𝒜))
    (hup : ∀ ⦃𝒜 ℬ : Finset (Finset α)⦄, P 𝒜 → IsUpwardShiftStep 𝒜 ℬ → P ℬ) :
    ∃ ℱ' : Finset (Finset α),
      P ℱ' ∧ #ℱ' = #ℱ ∧ IsUpperSet (ℱ' : Set (Finset α)) ∧ IsLeftCompressed ℱ' := by
  cases nonempty_fintype α
  let w := #ℱ * Fintype.card α - ∑ A ∈ ℱ, #A
  have hw : #ℱ * Fintype.card α - ∑ A ∈ ℱ, #A = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ with
  | ind w ih =>
    obtain ⟨ℬ, hreach, hlc, hcardℬ, hsumℬ, _⟩ := exists_isCoordShiftReachable_isLeftCompressed ℱ
    have hPℬ : P ℬ := hreach.preserve hP hshift
    by_cases hus : IsUpperSet (ℬ : Set (Finset α))
    · exact ⟨ℬ, hPℬ, hcardℬ, hus, hlc⟩
    · obtain ⟨𝒞, hstep⟩ := exists_isUpwardShiftStep_of_not_isUpperSet hus
      have hcard𝒞 : #𝒞 = #ℱ := (card_eq_of_isUpwardShiftStep hstep).trans hcardℬ
      have hlt : (∑ A ∈ ℱ, #A) < ∑ A ∈ 𝒞, #A := hsumℬ ▸ sum_card_lt_of_isUpwardShiftStep hstep
      have hub := sum_card_le_card_mul_fintype_card 𝒞; rw [hcard𝒞] at hub
      have hwlt : #𝒞 * Fintype.card α - ∑ A ∈ 𝒞, #A < w := by rw [← hw, hcard𝒞]; omega
      obtain ⟨ℱ', hP', hcard', hus', hlc'⟩ := ih _ hwlt (hup hPℬ hstep) rfl
      exact ⟨ℱ', hP', hcard'.trans hcard𝒞, hus', hlc'⟩

end UpwardTermination

/-! ### 6. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Finset.IsCoordLe` on `Fin 3`. -/
theorem exists_isCoordLe_and_not_isCoordLe_fin_three :
    Nontrivial (Fin 3) ∧
      IsCoordLe ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) ∧
      ¬ IsCoordLe ({1, 2} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) := by
  refine ⟨inferInstance, ?_, ?_⟩ <;> rw [isCoordLe_iff_card_filter_le] <;> decide

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Finset.IsCoordShifted` on
`Fin 3`. -/
theorem exists_isCoordShifted_and_not_isCoordShifted_fin_three :
    Nontrivial (Fin 3) ∧
      IsCoordShifted ({{0, 1}, {0, 2}} : Finset (Finset (Fin 3))) ∧
      ¬ IsCoordShifted ({{1, 2}} : Finset (Finset (Fin 3))) := by
  refine ⟨inferInstance, ?_, ?_⟩ <;>
    rw [isCoordShifted_iff_isLeftCompressed, isLeftCompressed_iff_forall_mem_insert_erase] <;>
    decide

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Finset.IsLeftCompressed` on
`Fin 3`. -/
theorem exists_isLeftCompressed_and_not_isLeftCompressed_fin_three :
    Nontrivial (Fin 3) ∧
      IsLeftCompressed ({{0, 1}, {0, 2}} : Finset (Finset (Fin 3))) ∧
      ¬ IsLeftCompressed ({{1, 2}} : Finset (Finset (Fin 3))) := by
  refine ⟨inferInstance, ?_, ?_⟩ <;>
    rw [isLeftCompressed_iff_forall_mem_insert_erase] <;> decide

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Finset.IsUpwardShiftStep` on
`Fin 3`. -/
theorem exists_isUpwardShiftStep_and_not_isUpwardShiftStep_fin_three :
    Nontrivial (Fin 3) ∧
      IsUpwardShiftStep ({{0}} : Finset (Finset (Fin 3))) {{0, 1}} ∧
      ¬ IsUpwardShiftStep ({{0, 1}} : Finset (Finset (Fin 3))) {{0}} := by
  refine ⟨inferInstance, ⟨{0}, {0, 1}, by decide, by decide, by decide, by decide⟩, fun h ↦ ?_⟩
  have hlt := sum_card_lt_of_isUpwardShiftStep h; revert hlt; decide

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Finset.IsUpShifted` on `Fin 3`. -/
theorem exists_isUpShifted_and_not_isUpShifted_fin_three :
    Nontrivial (Fin 3) ∧
      IsUpShifted ({{0}} : Finset (Finset (Fin 3))) {{0, 1, 2}} ∧
      ¬ IsUpShifted ({{0, 1, 2}} : Finset (Finset (Fin 3))) {{0}} := by
  refine ⟨inferInstance, ?_, fun h ↦ ?_⟩
  · exact IsUpwardShiftStep.isUpShifted ⟨{0}, {0, 1, 2}, by decide, by decide, by decide, by decide⟩
  · have hle := sum_card_le_of_isUpShifted h; revert hle; decide

end Witnesses

end Finset
