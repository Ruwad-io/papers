/-
# Part I — the approximation method of `app:gap`

Terms = matchings with at most `r` edges, approximators = families of at most `m` terms.
-/
import BoundedCoefficients.L_Pluck

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

variable {n : ℕ}

/-- `A` accepts `G`. -/
def Acc (A : Finset (Finset (Fin n × Fin n))) (G : Finset (Fin n × Fin n)) : Prop := ∃ E ∈ A, E ⊆ G

instance (A : Finset (Finset (Fin n × Fin n))) (G : Finset (Fin n × Fin n)) : Decidable (Acc A G) := by
  unfold Acc; infer_instance

/-- All members are terms. -/
def TermsOK (r : ℕ) (A : Finset (Finset (Fin n × Fin n))) : Prop := ∀ E ∈ A, IsMatching E ∧ E.card ≤ r

theorem Pr_or_le {V : Type} [Fintype V] [DecidableEq V] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P Q : (V → Bool) → Prop) [DecidablePred P] [DecidablePred Q] :
    Pr q (fun x => P x ∨ Q x) ≤ Pr q P + Pr q Q := by
  unfold Pr
  rw [← Ex_add]
  refine Ex_mono hq0 hq1 fun x => ?_
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

section Reduce

variable (q : ℝ) (r l : ℕ)

/-- The condition under which a plucking step is performed. -/
def PluckCond (F : Finset (Finset (Fin n × Fin n))) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ 2 ≤ l ∧ mpar r l < F.card ∧ TermsOK r F

open Classical in
/-- One plucking step (identity if the family is small). -/
noncomputable def pluckStep (F : Finset (Finset (Fin n × Fin n))) : Finset (Finset (Fin n × Fin n)) :=
  if h : PluckCond q r l F then
    insert (Classical.choose (Classical.choose_spec (lem_pluck q h.1 h.2.1 r l h.2.2.1 F h.2.2.2.2 h.2.2.2.1)).2.2)
      (F \ Classical.choose (lem_pluck q h.1 h.2.1 r l h.2.2.1 F h.2.2.2.2 h.2.2.2.1))
  else F

theorem pluckStep_spec (F : Finset (Finset (Fin n × Fin n))) (h : PluckCond q r l F) :
    ∃ Es ⊆ F, Es.card = l ∧ ∃ Z : Finset (Fin n × Fin n), (∀ E ∈ Es, Z ⊆ E) ∧
      Pr q (fun x => Z ⊆ negG x ∧ ∀ E ∈ Es, ¬ E ⊆ negG x) ≤ (1 - q ^ r) ^ l ∧
      pluckStep q r l F = insert Z (F \ Es) := by
  classical
  set hp := lem_pluck q h.1 h.2.1 r l h.2.2.1 F h.2.2.2.2 h.2.2.2.1
  obtain ⟨hEs, hc, hZ⟩ := Classical.choose_spec hp
  obtain ⟨hZE, hPr⟩ := Classical.choose_spec hZ
  refine ⟨_, hEs, hc, _, hZE, hPr, ?_⟩
  unfold pluckStep
  rw [dif_pos h]

theorem pluckStep_of_not (F : Finset (Finset (Fin n × Fin n))) (h : ¬ PluckCond q r l F) :
    pluckStep q r l F = F := by unfold pluckStep; rw [dif_neg h]

variable {q r l}

/-- The plucking step preserves terms, increases acceptance, and decreases the size. -/
theorem pluckStep_props (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hl : 2 ≤ l) (F : Finset (Finset (Fin n × Fin n)))
    (hF : TermsOK r F) :
    TermsOK r (pluckStep q r l F) ∧
    (∀ G, Acc F G → Acc (pluckStep q r l F) G) ∧
    (mpar r l < F.card → (pluckStep q r l F).card < F.card) ∧
    (F.card ≤ mpar r l → pluckStep q r l F = F) ∧
    Pr q (fun x => Acc (pluckStep q r l F) (negG x) ∧ ¬ Acc F (negG x)) ≤ (1 - q ^ r) ^ l := by
  classical
  by_cases hc : PluckCond q r l F
  · obtain ⟨Es, hEsF, hEsc, Z, hZE, hPr, heq⟩ := pluckStep_spec q r l F hc
    obtain ⟨E0, hE0⟩ : Es.Nonempty := card_pos.1 (by omega)
    rw [heq]
    refine ⟨?_, ?_, ?_, fun h => absurd hc.2.2.2.1 (by omega), ?_⟩
    · intro E hE
      rcases mem_insert.1 hE with rfl | hE
      · exact ⟨(hF E0 (hEsF hE0)).1.subset (hZE E0 hE0), (card_le_card (hZE E0 hE0)).trans (hF E0 (hEsF hE0)).2⟩
      · exact hF E (mem_sdiff.1 hE).1
    · rintro G ⟨E, hE, hEG⟩
      by_cases hEs : E ∈ Es
      · exact ⟨Z, mem_insert_self _ _, (hZE E hEs).trans hEG⟩
      · exact ⟨E, mem_insert_of_mem (mem_sdiff.2 ⟨hE, hEs⟩), hEG⟩
    · intro _
      calc (insert Z (F \ Es)).card ≤ (F \ Es).card + 1 := card_insert_le _ _
        _ = F.card - Es.card + 1 := by rw [card_sdiff_of_subset hEsF]
        _ < F.card := by have := card_le_card hEsF; omega
    · refine le_trans (Pr_mono hq0 hq1 ?_) hPr
      rintro x ⟨⟨E, hE, hEG⟩, hnot⟩
      rcases mem_insert.1 hE with rfl | hE
      · refine ⟨hEG, fun E' hE' hE'G => hnot ⟨E', hEsF hE', hE'G⟩⟩
      · exact absurd ⟨E, (mem_sdiff.1 hE).1, hEG⟩ hnot
  · rw [pluckStep_of_not q r l F hc]
    refine ⟨hF, fun G h => h, fun h => absurd ⟨hq0, hq1, hl, h, hF⟩ hc, fun _ => rfl, ?_⟩
    calc Pr q (fun x => Acc F (negG x) ∧ ¬ Acc F (negG x)) ≤ Pr q (fun _ => False) :=
          Pr_mono hq0 hq1 fun x h => h.2 h.1
      _ = 0 := by simp [Pr, Ex]
      _ ≤ _ := pow_nonneg (by linarith [pow_le_one₀ hq0 hq1 (n := r)]) _

variable (q r l)

/-- Iterated plucking. -/
noncomputable def reduceN : ℕ → Finset (Finset (Fin n × Fin n)) → Finset (Finset (Fin n × Fin n))
  | 0, F => F
  | k + 1, F => reduceN k (pluckStep q r l F)

variable {q r l}

theorem reduceN_props (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hl : 2 ≤ l) :
    ∀ (k : ℕ) (F : Finset (Finset (Fin n × Fin n))), TermsOK r F →
    TermsOK r (reduceN q r l k F) ∧
    (∀ G, Acc F G → Acc (reduceN q r l k F) G) ∧
    (reduceN q r l k F).card ≤ Max.max (mpar r l) (F.card - k) ∧
    Pr q (fun x => Acc (reduceN q r l k F) (negG x) ∧ ¬ Acc F (negG x)) ≤ k * (1 - q ^ r) ^ l := by
  intro k
  induction k with
  | zero => intro F hF; refine ⟨hF, fun G h => h, by simp [reduceN], ?_⟩
            simp only [Nat.cast_zero, zero_mul]
            refine le_of_eq ?_
            unfold Pr Ex
            exact sum_eq_zero fun x _ => by simp [reduceN]
  | succ k ih =>
    intro F hF
    obtain ⟨h1, h2, h3, h4, h5⟩ := pluckStep_props hq0 hq1 hl F hF
    obtain ⟨i1, i2, i3, i4⟩ := ih (pluckStep q r l F) h1
    refine ⟨i1, fun G h => i2 G (h2 G h), ?_, ?_⟩
    · show (reduceN q r l k (pluckStep q r l F)).card ≤ _
      refine i3.trans ?_
      by_cases hF' : mpar r l < F.card
      · have := h3 hF'; omega
      · rw [h4 (by omega)]; omega
    · show Pr q (fun x => Acc (reduceN q r l k (pluckStep q r l F)) (negG x) ∧ ¬ Acc F (negG x)) ≤ _
      calc _ ≤ Pr q (fun x => (Acc (reduceN q r l k (pluckStep q r l F)) (negG x) ∧ ¬ Acc (pluckStep q r l F) (negG x))
                ∨ (Acc (pluckStep q r l F) (negG x) ∧ ¬ Acc F (negG x))) := by
            apply Pr_mono hq0 hq1
            rintro x ⟨ha, hb⟩
            by_cases hc : Acc (pluckStep q r l F) (negG x)
            · exact Or.inr ⟨hc, hb⟩
            · exact Or.inl ⟨ha, hc⟩
        _ ≤ _ := Pr_or_le hq0 hq1 _ _
        _ ≤ k * (1 - q ^ r) ^ l + (1 - q ^ r) ^ l := add_le_add i4 h5
        _ = ((k + 1 : ℕ) : ℝ) * (1 - q ^ r) ^ l := by push_cast; ring

/-- Reduction to at most `m` terms: `reduce F = reduceN |F| F`. -/
noncomputable def reduce (q : ℝ) (r l : ℕ) (F : Finset (Finset (Fin n × Fin n))) :
    Finset (Finset (Fin n × Fin n)) := reduceN q r l F.card F

theorem reduce_props (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hl : 2 ≤ l) (F : Finset (Finset (Fin n × Fin n)))
    (hF : TermsOK r F) :
    TermsOK r (reduce q r l F) ∧
    (∀ G, Acc F G → Acc (reduce q r l F) G) ∧
    (reduce q r l F).card ≤ mpar r l ∧
    Pr q (fun x => Acc (reduce q r l F) (negG x) ∧ ¬ Acc F (negG x)) ≤ F.card * (1 - q ^ r) ^ l := by
  obtain ⟨h1, h2, h3, h4⟩ := reduceN_props hq0 hq1 hl F.card F hF
  exact ⟨h1, h2, h3.trans (by simp), h4⟩

end Reduce

end BoundedCoefficients

#print axioms BoundedCoefficients.reduce_props
