import Mathlib

/-!
Counting lemmas of Theorem `thm:confined`.
`G` is an abelian group in which `x + x = 0` (e.g. `F_2^N`), `ρ : G →+ Q` plays the role of the
quotient map by `U`, and `K` is a finite set containing the kernel of `ρ` (so `K.card = 2^k`).
-/

namespace Confined

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

/-- Sidon sets in a group of exponent two (as in `def:sidon`). -/
def IsSidon [DecidableEq G] (T : Finset G) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≠ b → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

lemma add_eq_zero_iff_eq (h2 : ∀ x : G, x + x = 0) {a b : G} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have : a + b + b = b := by rw [h, zero_add]
    rwa [add_assoc, h2, add_zero] at this
  · rintro rfl; exact h2 a

/-- Fibres: `|T| ≤ |ρ(T)| + (|K| - 1)`. -/
theorem card_le_image_add [DecidableEq G] [DecidableEq Q] (h2 : ∀ x : G, x + x = 0) (ρ : G →+ Q) (T : Finset G) (hT : IsSidon T)
    (K : Finset G) (hK : ∀ x, ρ x = 0 → x ∈ K) :
    T.card ≤ (T.image ρ).card + (K.card - 1) := by
  classical
  -- simpler: define representatives on values
  let V := T.image ρ
  have hv : ∀ σ ∈ V, ∃ r ∈ T, ρ r = σ := by
    intro σ hσ; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hσ; exact ⟨t, ht, rfl⟩
  choose! r hrT hrρ using hv
  have hmemV : ∀ t ∈ T, ρ t ∈ V := fun t ht => Finset.mem_image_of_mem ρ ht
  let A := T.filter (fun t => t = r (ρ t))
  let B := T.filter (fun t => t ≠ r (ρ t))
  have hsplit : T.card = A.card + B.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hA : A.card ≤ V.card := by
    apply Finset.card_le_card_of_injOn ρ
    · intro t ht; exact hmemV t (Finset.mem_filter.mp ht).1
    · intro t ht u hu h
      have ht' := (Finset.mem_filter.mp ht).2; have hu' := (Finset.mem_filter.mp hu).2
      rw [ht', hu', h]
  have hB : B.card ≤ (K.erase 0).card := by
    apply Finset.card_le_card_of_injOn (fun t => t + r (ρ t))
    · intro t ht
      obtain ⟨htT, hne⟩ := Finset.mem_filter.mp ht
      apply Finset.mem_erase.mpr
      refine ⟨?_, hK _ ?_⟩
      · intro h; exact hne ((add_eq_zero_iff_eq h2).mp h)
      · rw [map_add, hrρ _ (hmemV t htT), ← map_add, h2, map_zero]
    · intro t ht u hu h
      obtain ⟨htT, hnt⟩ := Finset.mem_filter.mp ht
      obtain ⟨huT, hnu⟩ := Finset.mem_filter.mp hu
      simp only at h
      rcases hT t htT (r (ρ t)) (hrT _ (hmemV t htT)) u huT (r (ρ u)) (hrT _ (hmemV u huT)) hnt h with
        ⟨h1, _⟩ | ⟨h1, h3⟩
      · exact h1
      · exfalso
        -- t = r(ρ u) so ρ t = ρ u, hence r(ρ t) = r(ρ u) = t
        have hρ : ρ t = ρ u := by rw [h1, hrρ _ (hmemV u huT)]
        exact hnt (by rw [hρ]; exact h1)
  have hKc : (K.erase 0).card ≤ K.card - 1 := by
    by_cases h0 : (0:G) ∈ K
    · rw [Finset.card_erase_of_mem h0]
    · rw [Finset.erase_eq_of_notMem h0]; exact absurd (hK 0 (map_zero ρ)) h0
  have hV : V.card = (T.image ρ).card := rfl
  omega

/-- A set with two distinct translates inside `S` is small. -/
theorem card_le_of_two_translates [DecidableEq Q] (h2 : ∀ x : Q, x + x = 0) (S A : Finset Q) (R : ℕ)
    (hS : ∀ d : Q, d ≠ 0 → (S.filter (fun σ => σ + d ∈ S)).card ≤ R)
    (c c' : Q) (hcc : c ≠ c') (hA : ∀ a ∈ A, a + c ∈ S) (hA' : ∀ a ∈ A, a + c' ∈ S) :
    A.card ≤ R := by
  have hd : c + c' ≠ 0 := fun h => hcc ((add_eq_zero_iff_eq h2).mp h)
  refine le_trans ?_ (hS _ hd)
  apply Finset.card_le_card_of_injOn (fun a => a + c)
  · intro a ha
    refine Finset.mem_filter.mpr ⟨hA a ha, ?_⟩
    have : a + c + (c + c') = a + c' := by
      rw [← add_assoc, add_assoc a c c, h2, add_zero]
    simpa [this] using hA' a ha
  · intro a _ b _ h; simpa using h

/-- Intersections: for `d ≠ 0`, `|S ∩ (S + d)| ≤ 2 |K|` where `S = ρ(T)`. -/
theorem card_inter_translate_le [DecidableEq G] [DecidableEq Q] (h2 : ∀ x : G, x + x = 0)
    (ρ : G →+ Q) (T : Finset G) (hT : IsSidon T)
    (K : Finset G) (hK : ∀ x, ρ x = 0 → x ∈ K) (d : Q) (hd : d ≠ 0) :
    ((T.image ρ).filter (fun σ => σ + d ∈ T.image ρ)).card ≤ 2 * K.card := by
  classical
  set S := T.image ρ
  set F := S.filter (fun σ => σ + d ∈ S)
  have hv : ∀ σ ∈ S, ∃ r ∈ T, ρ r = σ := by
    intro σ hσ; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hσ; exact ⟨t, ht, rfl⟩
  choose! r hrT hrρ using hv
  by_cases hF : F = ∅
  · simp [hF]
  obtain ⟨σ0, hσ0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  let w : Q → G := fun σ => r σ + r (σ + d)
  have hmem : ∀ σ ∈ F, σ ∈ S ∧ σ + d ∈ S := fun σ h => Finset.mem_filter.mp h
  have hwρ : ∀ σ ∈ F, ρ (w σ) = d := by
    intro σ h; obtain ⟨h1, h2'⟩ := hmem σ h
    simp only [w, map_add, hrρ _ h1, hrρ _ h2']
    rw [← add_assoc, ← two_nsmul]
    have : (2:ℕ) • σ = 0 := by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h1
      rw [← map_nsmul, two_nsmul, h2, map_zero]
    rw [this, zero_add]
  -- all values `w σ` lie in the translate `w σ0 + K`
  have himg : F.image w ⊆ K.image (fun x => w σ0 + x) := by
    intro y hy
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨w σ0 + w σ, hK _ ?_, ?_⟩
    · rw [map_add, hwρ σ hσ, hwρ σ0 hσ0]
      have e := hwρ σ hσ
      calc d + d = ρ (w σ) + ρ (w σ) := by rw [e]
        _ = 0 := by rw [← map_add, h2, map_zero]
    · rw [← add_assoc, h2, zero_add]
  -- each value is taken at most twice
  have hfib : ∀ y ∈ F.image w, (F.filter (fun σ => w σ = y)).card ≤ 2 := by
    intro y hy
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
    apply le_trans (Finset.card_le_card (s := F.filter (fun σ => w σ = w τ)) (t := {τ, τ + d}) ?_)
      (Finset.card_le_two)
    intro σ hσ
    obtain ⟨hσF, hw⟩ := Finset.mem_filter.mp hσ
    obtain ⟨a1, a2⟩ := hmem σ hσF
    obtain ⟨b1, b2⟩ := hmem τ hτ
    have hne : r σ ≠ r (σ + d) := by
      intro h; apply hd
      have := congrArg ρ h; rw [hrρ _ a1, hrρ _ a2] at this
      have h' : σ + (σ + d) = σ + σ := by rw [← this]
      have hσσ : σ + σ = 0 := by
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp a1
        rw [← map_add, h2, map_zero]
      rw [← add_assoc, hσσ, zero_add] at h'; exact h'
    rcases hT _ (hrT _ a1) _ (hrT _ a2) _ (hrT _ b1) _ (hrT _ b2) hne hw with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := congrArg ρ h1; rw [hrρ _ a1, hrρ _ b1] at this; simp [this]
    · have := congrArg ρ h1; rw [hrρ _ a1, hrρ _ b2] at this; simp [this]
  calc F.card ≤ 2 * (F.image w).card := by
        exact Finset.card_le_mul_card_image F 2 hfib
    _ ≤ 2 * (K.image (fun x => w σ0 + x)).card := by
        exact Nat.mul_le_mul_left 2 (Finset.card_le_card himg)
    _ ≤ 2 * K.card := Nat.mul_le_mul_left 2 Finset.card_image_le

end Confined

#print axioms Confined.card_le_image_add
#print axioms Confined.card_le_of_two_translates
#print axioms Confined.card_inter_translate_le
