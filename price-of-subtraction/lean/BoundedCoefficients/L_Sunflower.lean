/-
# Part I — the Erdős–Rado sunflower lemma (used in `lem:pluck`)

Classical statement (cited by the article as "the Erdős–Rado sunflower lemma"): a family of more
than `k!(p-1)^k` distinct sets of size at most `k` contains `p` sets with pairwise equal intersections.
Proved here (no hypothesis).
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

variable {α : Type*} [DecidableEq α]

/-- `S` is a sunflower with core `W`. -/
def IsSunflower (S : Finset (Finset α)) (W : Finset α) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → X ∩ Y = W

/-- Pairwise disjoint family. -/
def PwDisj (D : Finset (Finset α)) : Prop := ∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → Disjoint X Y

instance (D : Finset (Finset α)) : Decidable (PwDisj D) := by unfold PwDisj; infer_instance

theorem sum_card_filter_mem_ge (F : Finset (Finset α)) (Y : Finset α)
    (h : ∀ X ∈ F, (X ∩ Y).Nonempty) : F.card ≤ ∑ y ∈ Y, (F.filter (y ∈ ·)).card := by
  calc F.card ≤ (Y.biUnion (fun y => F.filter (y ∈ ·))).card := by
        apply card_le_card
        intro X hX
        obtain ⟨y, hy⟩ := h X hX
        rw [mem_inter] at hy
        exact mem_biUnion.2 ⟨y, hy.2, mem_filter.2 ⟨hX, hy.1⟩⟩
    _ ≤ _ := card_biUnion_le

/-- **Erdős–Rado sunflower lemma.** -/
theorem erdos_rado (p : ℕ) (hp : 1 ≤ p) : ∀ (k : ℕ) (F : Finset (Finset α)),
    (∀ X ∈ F, X.card ≤ k) → k.factorial * (p - 1) ^ k < F.card →
    ∃ S ⊆ F, S.card = p ∧ ∃ W, IsSunflower S W := by
  intro k
  induction k with
  | zero =>
    intro F hF hcard
    exfalso
    have : F ⊆ {∅} := fun X hX => by simpa using hF X hX
    have := card_le_card this
    simp at hcard this; omega
  | succ k ih =>
    intro F hF hcard
    -- p = 1
    rcases Nat.lt_or_ge p 2 with hp1 | hp2
    · have hp1 : p = 1 := by omega
      obtain ⟨X, hX⟩ : F.Nonempty := card_pos.1 (by omega)
      exact ⟨{X}, by simpa using hX, by simp [hp1], ∅, fun A hA B hB hAB => by simp_all⟩
    -- maximal pairwise disjoint subfamily
    obtain ⟨D, hD, hDmax⟩ := exists_max_image (F.powerset.filter PwDisj) card
      ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [PwDisj]⟩⟩
    simp only [mem_filter, mem_powerset] at hD
    obtain ⟨hDF, hDd⟩ := hD
    by_cases hDp : p ≤ D.card
    · obtain ⟨S, hSD, hS⟩ := exists_subset_card_eq hDp
      refine ⟨S, hSD.trans hDF, hS, ∅, fun X hX Y hY hXY => ?_⟩
      exact disjoint_iff_inter_eq_empty.1 (hDd X (hSD hX) Y (hSD hY) hXY)
    push Not at hDp
    -- every set disjoint from `⋃ D` is in `D`
    set Y := D.biUnion id
    have hmeet : ∀ X ∈ F, X ∉ D → (X ∩ Y).Nonempty := by
      intro X hX hXD
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have hins : insert X D ∈ F.powerset.filter PwDisj := by
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hX hDF), ?_⟩
        intro A hA B hB hAB
        rw [mem_insert] at hA hB
        have hXdisj : ∀ Z ∈ D, Disjoint X Z := fun Z hZ => by
          rw [disjoint_iff_inter_eq_empty]
          apply eq_empty_of_forall_notMem
          intro x hx
          have : x ∈ X ∩ Y := mem_inter.2 ⟨(mem_inter.1 hx).1, mem_biUnion.2 ⟨Z, hZ, (mem_inter.1 hx).2⟩⟩
          rw [hne] at this; simp at this
        rcases hA with rfl | hA <;> rcases hB with rfl | hB
        · exact absurd rfl hAB
        · exact hXdisj B hB
        · exact (hXdisj A hA).symm
        · exact hDd A hA B hB hAB
      have := hDmax _ hins
      rw [card_insert_of_notMem hXD] at this; omega
    have hYcard : Y.card ≤ ∑ Z ∈ D, Z.card := card_biUnion_le
    -- the high-degree vertex
    have hexists : ∃ y ∈ Y, k.factorial * (p - 1) ^ k < (F.filter (y ∈ ·)).card := by
      by_contra hno
      push Not at hno
      have hpos : 0 < k.factorial * (p - 1) ^ k := Nat.mul_pos (Nat.factorial_pos k) (pow_pos (by omega) _)
      by_cases h0 : ∅ ∈ F
      · -- `∅ ∈ D` and the other members are nonempty
        have h0D : ∅ ∈ D := by
          by_contra h0D
          have := hmeet ∅ h0 h0D; simp at this
        have hD' : (D.erase ∅).card ≤ p - 2 := by
          rw [card_erase_of_mem h0D]; omega
        have hY' : Y.card ≤ (p - 2) * (k + 1) := by
          have : Y = (D.erase ∅).biUnion id := by
            ext x; simp only [Y, mem_biUnion, id, mem_erase]
            constructor
            · rintro ⟨Z, hZ, hx⟩; exact ⟨Z, ⟨by rintro rfl; simp at hx, hZ⟩, hx⟩
            · rintro ⟨Z, ⟨_, hZ⟩, hx⟩; exact ⟨Z, hZ, hx⟩
          rw [this]
          refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (k + 1) fun Z hZ => hF Z (hDF (mem_of_mem_erase hZ))).trans ?_)
          rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hD'
        have hF' : (F.erase ∅).card ≤ ∑ y ∈ Y, ((F.erase ∅).filter (y ∈ ·)).card := by
          apply sum_card_filter_mem_ge
          intro X hX
          rw [mem_erase] at hX
          by_cases hXD : X ∈ D
          · obtain ⟨x, hx⟩ := nonempty_of_ne_empty hX.1
            exact ⟨x, mem_inter.2 ⟨hx, mem_biUnion.2 ⟨X, hXD, hx⟩⟩⟩
          · exact hmeet X hX.2 hXD
        have hsum : ∑ y ∈ Y, ((F.erase ∅).filter (y ∈ ·)).card ≤ Y.card * (k.factorial * (p - 1) ^ k) := by
          refine (sum_le_card_nsmul _ _ _ fun y hy => ?_).trans (by rw [smul_eq_mul])
          exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hno y hy)
        have hc : (F.erase ∅).card = F.card - 1 := card_erase_of_mem h0
        have hfac : (k + 1).factorial * (p - 1) ^ (k + 1) = (p - 1) * ((k + 1) * (k.factorial * (p - 1) ^ k)) := by
          rw [Nat.factorial_succ, pow_succ]; ring
        have h3 : F.card - 1 ≤ (p - 2) * (k + 1) * (k.factorial * (p - 1) ^ k) :=
          hc ▸ hF'.trans (hsum.trans (Nat.mul_le_mul_right _ hY'))
        have : (p - 2) * (k + 1) * (k.factorial * (p - 1) ^ k) + (k + 1) * (k.factorial * (p - 1) ^ k)
            = (p - 1) * ((k + 1) * (k.factorial * (p - 1) ^ k)) := by
          have : p - 1 = (p - 2) + 1 := by omega
          rw [this]; ring
        have : 0 < (k + 1) * (k.factorial * (p - 1) ^ k) := Nat.mul_pos (by omega) hpos
        omega
      · have hY' : Y.card ≤ (p - 1) * (k + 1) := by
          refine hYcard.trans ((sum_le_card_nsmul _ _ (k + 1) fun Z hZ => hF Z (hDF hZ)).trans ?_)
          rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have hF' : F.card ≤ ∑ y ∈ Y, (F.filter (y ∈ ·)).card := by
          apply sum_card_filter_mem_ge
          intro X hX
          by_cases hXD : X ∈ D
          · obtain ⟨x, hx⟩ := nonempty_of_ne_empty (fun h => h0 (h ▸ hX))
            exact ⟨x, mem_inter.2 ⟨hx, mem_biUnion.2 ⟨X, hXD, hx⟩⟩⟩
          · exact hmeet X hX hXD
        have hsum : ∑ y ∈ Y, (F.filter (y ∈ ·)).card ≤ Y.card * (k.factorial * (p - 1) ^ k) := by
          refine (sum_le_card_nsmul _ _ _ fun y hy => hno y hy).trans (by rw [smul_eq_mul])
        have hfac : (k + 1).factorial * (p - 1) ^ (k + 1) = (p - 1) * (k + 1) * (k.factorial * (p - 1) ^ k) := by
          rw [Nat.factorial_succ, pow_succ]; ring
        have := hF'.trans (hsum.trans (Nat.mul_le_mul_right _ hY'))
        omega
    obtain ⟨y, -, hy⟩ := hexists
    set Fy := F.filter (y ∈ ·)
    have hinj : Set.InjOn (fun X => X.erase y) (Fy : Set (Finset α)) := by
      intro A hA B hB hAB
      have hA' := (mem_filter.1 hA).2
      have hB' := (mem_filter.1 hB).2
      rw [← insert_erase hA', ← insert_erase hB']
      exact congrArg (insert y) hAB
    obtain ⟨S', hS'G, hS'c, W', hW'⟩ := ih (Fy.image (fun X => X.erase y))
      (by
        intro X hX
        obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hX
        have := hF Z (mem_filter.1 hZ).1
        rw [card_erase_of_mem (mem_filter.1 hZ).2]; omega)
      (by rw [card_image_of_injOn hinj]; exact hy)
    have hnoty : ∀ X ∈ S', y ∉ X := by
      intro X hX
      obtain ⟨Z, -, rfl⟩ := mem_image.1 (hS'G hX)
      simp
    have hinj2 : Set.InjOn (insert y) (S' : Set (Finset α)) := by
      intro A hA B hB hAB
      rw [← erase_insert (hnoty A hA), hAB, erase_insert (hnoty B hB)]
    refine ⟨S'.image (insert y), ?_, ?_, insert y W', ?_⟩
    · intro X hX
      obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hX
      obtain ⟨Z', hZ', rfl⟩ := mem_image.1 (hS'G hZ)
      rw [insert_erase (mem_filter.1 hZ').2]
      exact (mem_filter.1 hZ').1
    · rw [card_image_of_injOn hinj2, hS'c]
    · intro A hA B hB hAB
      obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
      obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      have : A' ≠ B' := fun h => hAB (h ▸ rfl)
      rw [← insert_inter_distrib, hW' A' hA' B' hB' this]

end BoundedCoefficients

#print axioms BoundedCoefficients.erdos_rado
