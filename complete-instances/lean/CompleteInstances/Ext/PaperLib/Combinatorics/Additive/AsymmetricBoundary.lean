-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/Additive/AsymmetricBoundary.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`
-- (11 Dec 2026). License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt).
-- Modifications for Lean 4.37.0 / Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`;
-- any other change is marked `-- PORT:` on the line. Original declarations (namespace `PaperLib`) unchanged.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Group.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Abel

/-!
# Shifted Intersections, Asymmetric Boundaries, and Zero-Sum Triples

This module develops reusable finite-set additive combinatorics infrastructure for shifted
intersections, asymmetric boundaries, difference-pair counts, zero-sum triples, positive parts of
symmetric zero-free finsets in linearly ordered abelian groups, and symmetrization of positive
natural finsets into `ℤ`.

1. **Shifted intersections, asymmetric boundaries, difference pairs, and zero-sum triples**: for a
   finite subset `A` of an additive abelian group `G` and a shift `t : G`, `Finset.shiftInter A t`
   filters `A` by `a - t ∈ A` (agreeing with `A ∩ (A + {t})`), and `Finset.asymmetricBoundary A t`
   is the asymmetric part `shiftInter A t \ (-shiftInter A t)`. When `-A = A`, negation swaps
   `shiftInter A t` with `shiftInter A (-t)` and induces an explicit bijection `a ↦ -a` between
   `asymmetricBoundary A (-t)` and `asymmetricBoundary A t`. Fibering `Finset.diffPairs A A` over
   the second coordinate expresses `Finset.diffPairCount A A` as
   `∑ t ∈ A, (shiftInter A t).card`, and when `-A = A`, an explicit equivalence identifies
   `diffPairs A A` with `Finset.zeroSumTriples A`.
2. **Positive part of symmetric zero-free finsets**: in a linearly ordered abelian group,
   `Finset.posPart A` extracts the strictly positive elements of `A`. Whenever `-A = A` and
   `0 ∉ A`, `A` splits disjointly as `posPart A ∪ (-posPart A)`, giving
   `A.card = 2 * (posPart A).card` and pairing sums over `A` into sums over `posPart A`.
3. **Symmetrization of positive natural finsets and integer witnesses**: `Finset.symmetrizePos S`
   maps `S : Finset ℕ` to the symmetric integer finset
   `S.image Nat.cast ∪ S.image (fun s : ℕ ↦ -(s : ℤ))`, yielding cardinality, positive-part, and
   summation formulas whenever `0 ∉ S`, accompanied by concrete witnesses on `ℤ`.

## Main declarations

* `Finset.shiftInter`, `Finset.shiftInter_def`, `Finset.mem_shiftInter`,
  `Finset.shiftInter_eq_inter_add_singleton`, `Finset.shiftInter_subset`,
  `Finset.card_shiftInter_le`, `Finset.shiftInter_zero`, `Finset.shiftInter_empty`,
  `Finset.neg_shiftInter_eq_shiftInter_neg`: shifted intersection API.
* `Finset.asymmetricBoundary`, `Finset.asymmetricBoundary_def`, `Finset.mem_asymmetricBoundary`,
  `Finset.asymmetricBoundary_empty`, `Finset.asymmetricBoundary_subset_shiftInter`,
  `Finset.asymmetricBoundary_subset`, `Finset.card_asymmetricBoundary_le_card_shiftInter`,
  `Finset.card_asymmetricBoundary_le`,
  `Finset.asymmetricBoundary_eq_shiftInter_sdiff_shiftInter_neg`,
  `Finset.mem_asymmetricBoundary_iff_of_neg_eq`, `Finset.asymmetricBoundary_eq_filter_of_neg_eq`,
  `Finset.asymmetricBoundary_zero_of_neg_eq`, `Finset.neg_asymmetricBoundary_eq_of_neg_eq`,
  `Finset.card_asymmetricBoundary_neg_of_neg_eq`: asymmetric boundary API and negation symmetry.
* `Finset.diffPairs`, `Finset.diffPairs_def`, `Finset.mem_diffPairs`, `Finset.diffPairs_subset`,
  `Finset.diffPairCount`, `Finset.diffPairCount_def`, `Finset.diffPairCount_eq_card_filter`,
  `Finset.diffPairCount_self_eq_sum_card_shiftInter`: difference-pair counts and fibering.
* `Finset.zeroSumTriples`, `Finset.zeroSumTriples_def`, `Finset.mem_zeroSumTriples`,
  `Finset.zeroSumTriples_subset`, `Finset.diffPairsEquivZeroSumTriples`,
  `Finset.diffPairsEquivZeroSumTriples_apply`, `Finset.diffPairsEquivZeroSumTriples_symm_apply`,
  `Finset.diffPairCount_self_eq_card_zeroSumTriples`: zero-sum triples and explicit equivalence with
  self-difference pairs for symmetric finsets.
* `Finset.posPart`, `Finset.posPart_def`, `Finset.mem_posPart`, `Finset.posPart_empty`,
  `Finset.posPart_subset`, `Finset.disjoint_posPart_neg_posPart`,
  `Finset.union_posPart_neg_posPart_eq`, `Finset.card_eq_two_mul_card_posPart`,
  `Finset.sum_eq_sum_posPart_add_sum_neg`: positive part and symmetric zero-free decomposition.
* `Finset.symmetrizePos`, `Finset.symmetrizePos_def`, `Finset.mem_symmetrizePos`,
  `Finset.symmetrizePos_empty`, `Finset.neg_symmetrizePos`, `Finset.zero_notMem_symmetrizePos`,
  `Finset.symmetrizePos_nonempty_iff`, `Finset.disjoint_image_natCast_neg`,
  `Finset.card_symmetrizePos`, `Finset.posPart_symmetrizePos`, `Finset.sum_symmetrizePos`:
  symmetrization of positive natural finsets in `ℤ`.
* `Finset.card_asymmetricBoundary_pair_one`, `Finset.card_asymmetricBoundary_four_one`,
  `Finset.card_asymmetricBoundary_nonSymm_zero`: concrete `[Nontrivial]` witnesses on `ℤ`.
-/

@[expose] public section

namespace Finset

open scoped Pointwise

/-! ### 1. Shifted Intersections, Asymmetric Boundaries, Difference Pairs, and Zero-Sum Triples -/

section AsymmetricBoundary

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma neg_mem_iff_of_neg_eq {A : Finset G} (hA : -A = A) (a : G) :
    -a ∈ A ↔ a ∈ A := by
  rw [← mem_neg', hA]

/-- The shifted intersection `{a ∈ A | a - t ∈ A}` of a finset `A` by a translate `t`. -/
def shiftInter (A : Finset G) (t : G) : Finset G :=
  A.filter fun a ↦ a - t ∈ A

theorem shiftInter_def (A : Finset G) (t : G) :
    shiftInter A t = A.filter fun a ↦ a - t ∈ A :=
  rfl

@[simp, grind =]
theorem mem_shiftInter {A : Finset G} {t a : G} :
    a ∈ shiftInter A t ↔ a ∈ A ∧ a - t ∈ A := by
  simp [shiftInter]

/-- The shifted intersection `shiftInter A t` equals `A ∩ (A + {t})`. -/
theorem shiftInter_eq_inter_add_singleton (A : Finset G) (t : G) :
    shiftInter A t = A ∩ (A + {t}) := by
  ext a
  simp only [mem_shiftInter, mem_inter, mem_add, mem_singleton]
  constructor
  · rintro ⟨ha, hat⟩
    exact ⟨ha, a - t, hat, t, rfl, sub_add_cancel a t⟩
  · rintro ⟨ha, b, hb, _, rfl, rfl⟩
    exact ⟨ha, by simpa only [add_sub_cancel_right] using hb⟩

/-- Every element of `shiftInter A t` belongs to `A`. -/
theorem shiftInter_subset (A : Finset G) (t : G) : shiftInter A t ⊆ A :=
  filter_subset _ _

/-- The cardinality of `shiftInter A t` is at most the cardinality of `A`. -/
theorem card_shiftInter_le (A : Finset G) (t : G) : (shiftInter A t).card ≤ A.card :=
  card_le_card (shiftInter_subset A t)

@[simp]
theorem shiftInter_zero (A : Finset G) : shiftInter A 0 = A := by
  ext a
  simp

@[simp]
theorem shiftInter_empty (t : G) : shiftInter (∅ : Finset G) t = ∅ := by
  ext a
  simp

/-- For a symmetric finset `A` satisfying `-A = A`, negating `shiftInter A t` yields
`shiftInter A (-t)`. -/
theorem neg_shiftInter_eq_shiftInter_neg {A : Finset G} (hA : -A = A) (t : G) :
    -shiftInter A t = shiftInter A (-t) := by
  ext a
  simp only [mem_neg', mem_shiftInter, neg_mem_iff_of_neg_eq hA]
  constructor <;> rintro ⟨ha, h⟩
  · refine ⟨ha, ?_⟩
    have h' : -(-a - t) ∈ A := (neg_mem_iff_of_neg_eq hA _).mpr h
    simpa only [neg_sub, sub_neg_eq_add, add_comm] using h'
  · refine ⟨ha, ?_⟩
    have h' : -(a - -t) ∈ A := (neg_mem_iff_of_neg_eq hA _).mpr h
    have heq : -(a - -t) = -a - t := by abel
    rwa [heq] at h'

/-- The asymmetric boundary `shiftInter A t \ (-shiftInter A t)` of `A` at shift `t`. -/
def asymmetricBoundary (A : Finset G) (t : G) : Finset G :=
  shiftInter A t \ (-shiftInter A t)

theorem asymmetricBoundary_def (A : Finset G) (t : G) :
    asymmetricBoundary A t = shiftInter A t \ (-shiftInter A t) :=
  rfl

@[simp, grind =]
theorem mem_asymmetricBoundary {A : Finset G} {t a : G} :
    a ∈ asymmetricBoundary A t ↔ a ∈ shiftInter A t ∧ -a ∉ shiftInter A t := by
  simp [asymmetricBoundary]

@[simp]
theorem asymmetricBoundary_empty (t : G) : asymmetricBoundary (∅ : Finset G) t = ∅ := by
  ext a
  simp

/-- Every element of `asymmetricBoundary A t` belongs to `shiftInter A t`. -/
theorem asymmetricBoundary_subset_shiftInter (A : Finset G) (t : G) :
    asymmetricBoundary A t ⊆ shiftInter A t :=
  sdiff_subset

/-- Every element of `asymmetricBoundary A t` belongs to `A`. -/
theorem asymmetricBoundary_subset (A : Finset G) (t : G) :
    asymmetricBoundary A t ⊆ A :=
  (asymmetricBoundary_subset_shiftInter A t).trans (shiftInter_subset A t)

/-- The cardinality of `asymmetricBoundary A t` is at most `(shiftInter A t).card`. -/
theorem card_asymmetricBoundary_le_card_shiftInter (A : Finset G) (t : G) :
    (asymmetricBoundary A t).card ≤ (shiftInter A t).card :=
  card_le_card (asymmetricBoundary_subset_shiftInter A t)

/-- The cardinality of `asymmetricBoundary A t` is at most `A.card`. -/
theorem card_asymmetricBoundary_le (A : Finset G) (t : G) :
    (asymmetricBoundary A t).card ≤ A.card :=
  card_le_card (asymmetricBoundary_subset A t)

/-- For a symmetric finset `A` satisfying `-A = A`, the asymmetric boundary equals
`shiftInter A t \ shiftInter A (-t)`. -/
theorem asymmetricBoundary_eq_shiftInter_sdiff_shiftInter_neg {A : Finset G} (hA : -A = A)
    (t : G) :
    asymmetricBoundary A t = shiftInter A t \ shiftInter A (-t) := by
  rw [asymmetricBoundary_def, neg_shiftInter_eq_shiftInter_neg hA]

/-- Membership characterization of `asymmetricBoundary A t` for a symmetric finset `A` satisfying
`-A = A`: `a ∈ asymmetricBoundary A t` iff `a ∈ A`, `a - t ∈ A`, and `a + t ∉ A`. -/
theorem mem_asymmetricBoundary_iff_of_neg_eq {A : Finset G} (hA : -A = A) {t a : G} :
    a ∈ asymmetricBoundary A t ↔ a ∈ A ∧ a - t ∈ A ∧ a + t ∉ A := by
  rw [asymmetricBoundary_eq_shiftInter_sdiff_shiftInter_neg hA, mem_sdiff, mem_shiftInter,
    mem_shiftInter, sub_neg_eq_add]
  tauto

/-- Filter formula for `asymmetricBoundary A t` when `-A = A`. -/
theorem asymmetricBoundary_eq_filter_of_neg_eq {A : Finset G} (hA : -A = A) (t : G) :
    asymmetricBoundary A t = A.filter fun a ↦ a - t ∈ A ∧ a + t ∉ A := by
  ext a
  simp only [mem_asymmetricBoundary_iff_of_neg_eq hA, mem_filter]

/-- At shift `0`, the asymmetric boundary of any symmetric finset `A` satisfying `-A = A` is
empty. -/
theorem asymmetricBoundary_zero_of_neg_eq {A : Finset G} (hA : -A = A) :
    asymmetricBoundary A 0 = ∅ := by
  ext a
  simp [mem_asymmetricBoundary_iff_of_neg_eq hA]

/-- For a symmetric finset `A` satisfying `-A = A`, negating `asymmetricBoundary A (-t)` gives
`asymmetricBoundary A t`. -/
theorem neg_asymmetricBoundary_eq_of_neg_eq {A : Finset G} (hA : -A = A) (t : G) :
    -asymmetricBoundary A (-t) = asymmetricBoundary A t := by
  ext a
  rw [mem_neg', mem_asymmetricBoundary_iff_of_neg_eq hA, mem_asymmetricBoundary_iff_of_neg_eq hA,
    neg_mem_iff_of_neg_eq hA]
  have h1 : -a - -t ∈ A ↔ a - t ∈ A := by
    rw [← neg_mem_iff_of_neg_eq hA, show -(-a - -t) = a - t by abel]
  have h2 : -a + -t ∈ A ↔ a + t ∈ A := by
    rw [← neg_mem_iff_of_neg_eq hA, show -(-a + -t) = a + t by abel]
  rw [h1, h2]

/-- For a symmetric finset `A` satisfying `-A = A`, `asymmetricBoundary A (-t)` and
`asymmetricBoundary A t` have the same cardinality via the negation bijection `a ↦ -a`. -/
theorem card_asymmetricBoundary_neg_of_neg_eq {A : Finset G} (hA : -A = A) (t : G) :
    (asymmetricBoundary A (-t)).card = (asymmetricBoundary A t).card := by
  refine Finset.card_bij (fun a _ ↦ -a) ?_ (fun _ _ _ _ h ↦ neg_injective h) ?_
  · intro a ha
    rw [← neg_asymmetricBoundary_eq_of_neg_eq hA t, mem_neg', neg_neg]
    exact ha
  · intro b hb
    refine ⟨-b, ?_, neg_neg b⟩
    rwa [← mem_neg', neg_asymmetricBoundary_eq_of_neg_eq hA t]

/-- Ordered pairs `(a, b) ∈ E × E` whose difference `a - b` lies in `A`. -/
def diffPairs (E A : Finset G) : Finset (G × G) :=
  (E ×ˢ E).filter fun p ↦ p.1 - p.2 ∈ A

theorem diffPairs_def (E A : Finset G) :
    diffPairs E A = (E ×ˢ E).filter fun p ↦ p.1 - p.2 ∈ A :=
  rfl

@[simp, grind =]
theorem mem_diffPairs {E A : Finset G} {p : G × G} :
    p ∈ diffPairs E A ↔ p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 - p.2 ∈ A := by
  simp [diffPairs, and_assoc]

/-- Every difference pair in `diffPairs E A` lies in `E ×ˢ E`. -/
theorem diffPairs_subset (E A : Finset G) : diffPairs E A ⊆ E ×ˢ E :=
  filter_subset _ _

/-- Number of ordered pairs `(a, b) ∈ E × E` with `a - b ∈ A`. -/
def diffPairCount (E A : Finset G) : ℕ :=
  (diffPairs E A).card

theorem diffPairCount_def (E A : Finset G) : diffPairCount E A = (diffPairs E A).card :=
  rfl

/-- Cardinality of `diffPairs E A` written explicitly as a filtered product cardinality. -/
theorem diffPairCount_eq_card_filter (E A : Finset G) :
    diffPairCount E A = ((E ×ˢ E).filter fun p ↦ p.1 - p.2 ∈ A).card :=
  rfl

/-- Fibering self-difference pairs `(a, t) ∈ A × A` over `t ∈ A` expresses `diffPairCount A A`
as the sum of cardinalities of the shifted intersections `shiftInter A t`. -/
theorem diffPairCount_self_eq_sum_card_shiftInter (A : Finset G) :
    diffPairCount A A = ∑ t ∈ A, (shiftInter A t).card := by
  rw [diffPairCount_eq_card_filter, card_filter, sum_product_right]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [shiftInter_def, card_filter]

/-- Ordered triples `(z₁, z₂, z₃) ∈ A × A × A` satisfying `z₁ + z₂ + z₃ = 0`. -/
def zeroSumTriples (A : Finset G) : Finset (G × G × G) :=
  (A ×ˢ (A ×ˢ A)).filter fun z ↦ z.1 + z.2.1 + z.2.2 = 0

theorem zeroSumTriples_def (A : Finset G) :
    zeroSumTriples A = (A ×ˢ (A ×ˢ A)).filter fun z ↦ z.1 + z.2.1 + z.2.2 = 0 :=
  rfl

@[simp, grind =]
theorem mem_zeroSumTriples {A : Finset G} {z : G × G × G} :
    z ∈ zeroSumTriples A ↔ z.1 ∈ A ∧ z.2.1 ∈ A ∧ z.2.2 ∈ A ∧ z.1 + z.2.1 + z.2.2 = 0 := by
  simp [zeroSumTriples, and_assoc]

/-- Every zero-sum triple in `zeroSumTriples A` lies in `A ×ˢ (A ×ˢ A)`. -/
theorem zeroSumTriples_subset (A : Finset G) : zeroSumTriples A ⊆ A ×ˢ (A ×ˢ A) :=
  filter_subset _ _

/-- For a symmetric finset `A` satisfying `-A = A`, the explicit bijection
`(a, t) ↦ (t, a - t, -a)` with inverse `(z₁, z₂, z₃) ↦ (-z₃, z₁)` identifies
`diffPairs A A` with `zeroSumTriples A`. -/
def diffPairsEquivZeroSumTriples {A : Finset G} (hA : -A = A) :
    {p // p ∈ diffPairs A A} ≃ {z // z ∈ zeroSumTriples A} where
  toFun p :=
    ⟨(p.1.2, p.1.1 - p.1.2, -p.1.1), by
      have hp := (mem_diffPairs).mp p.2
      rw [mem_zeroSumTriples]
      exact ⟨hp.2.1, hp.2.2, (neg_mem_iff_of_neg_eq hA _).mpr hp.1,
        by rw [add_sub_cancel, add_neg_cancel]⟩⟩
  invFun z :=
    ⟨(-z.1.2.2, z.1.1), by
      have hz := (mem_zeroSumTriples).mp z.2
      rw [mem_diffPairs]
      refine ⟨(neg_mem_iff_of_neg_eq hA _).mpr hz.2.2.1, hz.1, ?_⟩
      have hsub : -z.1.2.2 - z.1.1 = z.1.2.1 := by
        rw [← sub_zero z.1.2.1, ← hz.2.2.2]; abel
      rw [hsub]
      exact hz.2.1⟩
  left_inv p := by
    ext <;> simp
  right_inv z := by
    have hz := (mem_zeroSumTriples).mp z.2
    ext
    · rfl
    · simp only
      rw [← sub_zero z.1.2.1, ← hz.2.2.2]; abel
    · simp

@[simp]
theorem diffPairsEquivZeroSumTriples_apply {A : Finset G} (hA : -A = A)
    (p : {p // p ∈ diffPairs A A}) :
    (diffPairsEquivZeroSumTriples hA p : G × G × G) = (p.1.2, p.1.1 - p.1.2, -p.1.1) :=
  rfl

@[simp]
theorem diffPairsEquivZeroSumTriples_symm_apply {A : Finset G} (hA : -A = A)
    (z : {z // z ∈ zeroSumTriples A}) :
    ((diffPairsEquivZeroSumTriples hA).symm z : G × G) = (-z.1.2.2, z.1.1) :=
  rfl

/-- For a symmetric finset `A` satisfying `-A = A`, the self-difference pair count
`diffPairCount A A` equals `(zeroSumTriples A).card`. -/
theorem diffPairCount_self_eq_card_zeroSumTriples {A : Finset G} (hA : -A = A) :
    diffPairCount A A = (zeroSumTriples A).card := by
  rw [diffPairCount_def, ← Fintype.card_coe (diffPairs A A), ← Fintype.card_coe (zeroSumTriples A)]
  exact Fintype.card_congr (diffPairsEquivZeroSumTriples hA)

end AsymmetricBoundary

/-! ### 2. Positive Part of Symmetric Zero-Free Finsets -/

section PosPartBasic

variable {G : Type*} [Zero G] [LinearOrder G]

/-- The strictly positive elements of a finset `A` in a linearly ordered type with zero. -/
def posPart (A : Finset G) : Finset G :=
  A.filter fun a ↦ 0 < a

theorem posPart_def (A : Finset G) : posPart A = A.filter fun a ↦ 0 < a :=
  rfl

@[simp, grind =]
theorem mem_posPart {A : Finset G} {a : G} : a ∈ posPart A ↔ a ∈ A ∧ 0 < a := by
  simp [posPart]

@[simp]
theorem posPart_empty : posPart (∅ : Finset G) = ∅ := by
  ext a
  simp

/-- Every element of `posPart A` belongs to `A`. -/
theorem posPart_subset (A : Finset G) : posPart A ⊆ A :=
  filter_subset _ _

end PosPartBasic

section PosPartGroup

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The positive part `posPart A` is disjoint from its negation `-posPart A`. -/
theorem disjoint_posPart_neg_posPart (A : Finset G) : Disjoint (posPart A) (-posPart A) := by
  rw [disjoint_left]
  intro a ha hna
  rw [mem_posPart] at ha
  rw [mem_neg', mem_posPart] at hna
  exact (lt_asymm ha.2) (neg_pos.mp hna.2)

/-- Every symmetric zero-free finset `A` in a linearly ordered abelian group is the union of
`posPart A` and `-posPart A`. -/
theorem union_posPart_neg_posPart_eq {A : Finset G} (hA : -A = A) (h0 : 0 ∉ A) :
    posPart A ∪ (-posPart A) = A := by
  ext a
  simp only [mem_union, mem_posPart, mem_neg']
  constructor
  · rintro (⟨ha, _⟩ | ⟨hna, _⟩)
    · exact ha
    · rwa [← mem_neg', hA] at hna
  · intro ha
    have hne : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      exact ⟨by rwa [← mem_neg', hA], neg_pos.mpr hlt⟩
    · left
      exact ⟨ha, hgt⟩

/-- A symmetric zero-free finset `A` in a linearly ordered abelian group has cardinality
`2 * (posPart A).card`. -/
theorem card_eq_two_mul_card_posPart {A : Finset G} (hA : -A = A) (h0 : 0 ∉ A) :
    A.card = 2 * (posPart A).card := by
  conv_lhs => rw [← union_posPart_neg_posPart_eq hA h0]
  rw [card_union_of_disjoint (disjoint_posPart_neg_posPart A), card_neg, two_mul]

/-- Summing a function `f` over a symmetric zero-free finset `A` in a linearly ordered abelian
group pairs each positive element `u ∈ posPart A` with its opposite `-u`. -/
theorem sum_eq_sum_posPart_add_sum_neg {M : Type*} [AddCommMonoid M] {A : Finset G}
    (hA : -A = A) (h0 : 0 ∉ A) (f : G → M) :
    ∑ a ∈ A, f a = ∑ u ∈ posPart A, (f u + f (-u)) := by
  conv_lhs => rw [← union_posPart_neg_posPart_eq hA h0]
  rw [sum_union (disjoint_posPart_neg_posPart A), sum_neg_index, sum_add_distrib]

end PosPartGroup

/-! ### 3. Symmetrization of Positive Natural Finsets and Concrete Witnesses on `ℤ` -/

section SymmetrizePos

/-- Symmetrization of a finset `S : Finset ℕ` into `ℤ`, formed as the union of `S` and `-S`. -/
def symmetrizePos (S : Finset ℕ) : Finset ℤ :=
  S.image Nat.cast ∪ S.image (fun s : ℕ ↦ -(s : ℤ))

theorem symmetrizePos_def (S : Finset ℕ) :
    symmetrizePos S = S.image Nat.cast ∪ S.image (fun s : ℕ ↦ -(s : ℤ)) :=
  rfl

@[simp, grind =]
theorem mem_symmetrizePos {S : Finset ℕ} {a : ℤ} :
    a ∈ symmetrizePos S ↔ (∃ s ∈ S, (s : ℤ) = a) ∨ (∃ s ∈ S, -(s : ℤ) = a) := by
  simp [symmetrizePos]

@[simp]
theorem symmetrizePos_empty : symmetrizePos ∅ = ∅ := by
  simp [symmetrizePos]

/-- The symmetrization `symmetrizePos S` is negation-invariant. -/
theorem neg_symmetrizePos (S : Finset ℕ) : -symmetrizePos S = symmetrizePos S := by
  ext a
  simp only [mem_neg', mem_symmetrizePos]
  constructor <;> rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
  · right
    exact ⟨s, hs, neg_eq_iff_eq_neg.mpr h⟩
  · left
    exact ⟨s, hs, by simpa only [neg_inj] using h⟩
  · right
    exact ⟨s, hs, by simp [h]⟩
  · left
    exact ⟨s, hs, by simp [← h]⟩

/-- If `0 ∉ S`, then `0 ∉ symmetrizePos S`. -/
theorem zero_notMem_symmetrizePos {S : Finset ℕ} (h0 : 0 ∉ S) : 0 ∉ symmetrizePos S := by
  simp only [mem_symmetrizePos, Nat.cast_eq_zero, neg_eq_zero, exists_eq_right, or_self]
  exact h0

@[simp]
theorem symmetrizePos_nonempty_iff (S : Finset ℕ) : (symmetrizePos S).Nonempty ↔ S.Nonempty := by
  simp [symmetrizePos]

/-- For a finset `S : Finset ℕ` not containing `0`, its positive and negative images in `ℤ` are
disjoint. -/
theorem disjoint_image_natCast_neg {S : Finset ℕ} (h0 : 0 ∉ S) :
    Disjoint (S.image Nat.cast) (S.image fun s : ℕ ↦ -(s : ℤ)) := by
  rw [disjoint_left]
  intro a ha hna
  rw [mem_image] at ha hna
  rcases ha with ⟨s, hs, rfl⟩
  rcases hna with ⟨t, ht, hst⟩
  have hs0 : s = 0 := by omega
  exact h0 (hs0 ▸ hs)

/-- For a finset `S : Finset ℕ` not containing `0`, `(symmetrizePos S).card = 2 * S.card`. -/
theorem card_symmetrizePos {S : Finset ℕ} (h0 : 0 ∉ S) : (symmetrizePos S).card = 2 * S.card := by
  rw [symmetrizePos_def, card_union_of_disjoint (disjoint_image_natCast_neg h0),
    card_image_of_injective S Nat.cast_injective,
    card_image_of_injective S (fun _ _ h ↦ Nat.cast_injective (neg_injective h)), two_mul]

/-- For a finset `S : Finset ℕ` not containing `0`, the positive part of `symmetrizePos S` is
`S.image Nat.cast`. -/
theorem posPart_symmetrizePos {S : Finset ℕ} (h0 : 0 ∉ S) :
    posPart (symmetrizePos S) = S.image Nat.cast := by
  ext a
  simp only [mem_posPart, mem_symmetrizePos, mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hpos⟩
    · exact ⟨s, hs, rfl⟩
    · exfalso
      omega
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Or.inl ⟨s, hs, rfl⟩, ?_⟩
    have hs0 : s ≠ 0 := fun h ↦ h0 (h ▸ hs)
    omega

/-- Summing a function `f : ℤ → M` over `symmetrizePos S` when `0 ∉ S` pairs `f s` and `f (-s)`
for each `s ∈ S`. -/
theorem sum_symmetrizePos {M : Type*} [AddCommMonoid M] {S : Finset ℕ} (h0 : 0 ∉ S) (f : ℤ → M) :
    ∑ a ∈ symmetrizePos S, f a = ∑ s ∈ S, (f s + f (-s)) := by
  rw [sum_eq_sum_posPart_add_sum_neg (neg_symmetrizePos S) (zero_notMem_symmetrizePos h0),
    posPart_symmetrizePos h0, sum_image]
  intro s _ t _ h
  exact Nat.cast_injective h

/-- Concrete witness on `ℤ`: the symmetric pair `{-1, 1}` has empty asymmetric boundary at shift
`1`. -/
theorem card_asymmetricBoundary_pair_one :
    (asymmetricBoundary ({-1, 1} : Finset ℤ) 1).card = 0 := by
  decide

/-- Concrete witness on `ℤ`: the symmetric four-element set `{-2, -1, 1, 2}` has asymmetric
boundary of cardinality `2` at shift `1`. -/
theorem card_asymmetricBoundary_four_one :
    (asymmetricBoundary ({-2, -1, 1, 2} : Finset ℤ) 1).card = 2 := by
  decide

/-- Sharpness witness on `ℤ`: dropping the symmetry assumption `-A = A` allows
`asymmetricBoundary A 0` to be nonempty. -/
theorem card_asymmetricBoundary_nonSymm_zero :
    (asymmetricBoundary ({0, 1} : Finset ℤ) 0).card = 1 := by
  decide

end SymmetrizePos

end Finset
