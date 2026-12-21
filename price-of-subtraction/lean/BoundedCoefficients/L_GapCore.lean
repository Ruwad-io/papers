/-
# Part I — the approximation argument of `app:gap` (combinatorial core of `thm:gap`)
-/
import BoundedCoefficients.L_Approx

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

variable {n : ℕ}

/-! ### Counting permutations through a matching -/

theorem card_perm_through_le (D : Finset (Fin n × Fin n)) (k : ℕ) (hk : k ≤ D.card) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => D ⊆ permGraph σ)).card ≤ (n - k).factorial := by
  classical
  obtain ⟨D', hD'D, hD'c⟩ := exists_subset_card_eq hk
  set Sset := univ.filter (fun σ : Equiv.Perm (Fin n) => D' ⊆ permGraph σ)
  have hsub : univ.filter (fun σ : Equiv.Perm (Fin n) => D ⊆ permGraph σ) ⊆ Sset := by
    intro σ hσ
    simp only [Sset, mem_filter, mem_univ, true_and] at hσ ⊢
    exact hD'D.trans hσ
  refine (card_le_card hsub).trans ?_
  rcases Sset.eq_empty_or_nonempty with h0 | ⟨σ0, hσ0⟩
  · rw [h0]; simp
  have hσ0' : D' ⊆ permGraph σ0 := (mem_filter.1 hσ0).2
  have hm : IsMatching D' := (permGraph_matching σ0).subset hσ0'
  set A := D'.image Prod.fst
  set B := D'.image Prod.snd
  have hAc : A.card = k := by
    rw [card_image_of_injOn (fun p hp q hq h => hm p hp q hq (Or.inl h)), hD'c]
  have hBc : B.card = k := by
    rw [card_image_of_injOn (fun p hp q hq h => hm p hp q hq (Or.inr h)), hD'c]
  have hval : ∀ σ ∈ Sset, ∀ p ∈ D', σ p.1 = p.2 := fun σ hσ p hp =>
    mem_permGraph.1 ((mem_filter.1 hσ).2 hp)
  have himgA : ∀ σ ∈ Sset, A.image σ = B := by
    intro σ hσ
    rw [image_image]
    exact image_congr (fun p hp => hval σ hσ p hp)
  have himgAc : ∀ σ ∈ Sset, Aᶜ.image σ = Bᶜ := by
    intro σ hσ
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
      rw [mem_compl] at hi ⊢
      intro hB
      rw [← himgA σ hσ] at hB
      obtain ⟨a, ha, hEq⟩ := mem_image.1 hB
      exact hi (σ.injective hEq ▸ ha)
    · rw [card_image_of_injective _ σ.injective, card_compl, card_compl, hAc, hBc]
  let f : Equiv.Perm (Fin n) → List (Fin n) := fun σ => (Aᶜ.toList).map σ
  have hmaps : Set.MapsTo f Sset ((Bᶜ.toList).permutations.toFinset) := by
    intro σ hσ
    rw [mem_coe, List.mem_toFinset, List.mem_permutations]
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (nodup_toList _).map σ.injective
    · exact nodup_toList _
    · rw [List.toFinset_map, toList_toFinset, toList_toFinset, himgAc σ hσ]
  have hinj : Set.InjOn f Sset := by
    intro σ hσ τ hτ h
    refine Equiv.ext fun i => ?_
    by_cases hi : i ∈ A
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
      rw [hval σ hσ p hp, hval τ hτ p hp]
    · exact List.map_inj_left.1 h i (by simpa using hi)
  calc Sset.card ≤ _ := card_le_card_of_injOn f hmaps hinj
    _ ≤ (Bᶜ.toList).permutations.length := List.toFinset_card_le _
    _ = (n - k).factorial := by rw [List.length_permutations, length_toList, card_compl, hBc, Fintype.card_fin]

/-! ### Negative tests: `ν(N(S,T)) ≤ #(vertices outside S ∪ T)` -/

/-- Number of vertices outside `S ∪ T`. -/
def falseCount (x : Fin n ⊕ Fin n → Bool) : ℕ := (univ.filter (fun v => x v = false)).card

theorem nu_negG_le (x : Fin n ⊕ Fin n → Bool) : nu (negG x) ≤ falseCount x := by
  classical
  obtain ⟨M, hMG, hm, hc⟩ := exists_nu (negG x)
  rw [← hc]
  let f : Fin n × Fin n → Fin n ⊕ Fin n := fun e => if x (Sum.inl e.1) = false then Sum.inl e.1 else Sum.inr e.2
  have hmaps : Set.MapsTo f M (univ.filter (fun v => x v = false)) := by
    intro e he
    have := subset_negG.1 hMG e he
    simp only [mem_coe, mem_filter, mem_univ, true_and, f]
    split_ifs with h
    · exact h
    · simp only [Bool.not_eq_false] at h; simpa [h] using this
  have hinj : Set.InjOn f M := by
    intro e he e' he' h
    simp only [f] at h
    split_ifs at h <;> first
      | exact hm e he e' he' (Or.inl (Sum.inl_injective h))
      | exact hm e he e' he' (Or.inr (Sum.inr_injective h))
      | exact absurd h Sum.inl_ne_inr
      | exact absurd h Sum.inr_ne_inl
  exact card_le_card_of_injOn f hmaps hinj

theorem Pr_term_accepts {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r : ℕ) (E : Finset (Fin n × Fin n))
    (hE : E.card ≤ r) : q ^ r ≤ Pr q (fun x => E ⊆ negG x) := by
  classical
  calc q ^ r ≤ q ^ (E.image (fun e => (Sum.inl e.1 : Fin n ⊕ Fin n))).card :=
        pow_le_pow_of_le_one hq0 hq1 (card_image_le.trans hE)
    _ = Pr q (fun x => ∀ v ∈ E.image (fun e => (Sum.inl e.1 : Fin n ⊕ Fin n)), x v = false) :=
        (Pr_allFalse q _).symm
    _ ≤ _ := by
        apply Pr_mono hq0 hq1
        intro x hx
        rw [subset_negG]
        intro e he h
        have := hx _ (mem_image_of_mem _ he)
        rw [h.1] at this; exact Bool.noConfusion this

/-! ### Approximators of the gates -/

section Approx

variable (q : ℝ) (r l : ℕ)

/-- Terms of the pairwise unions that are matchings with at most `r` edges. -/
def andU (A B : Finset (Finset (Fin n × Fin n))) : Finset (Finset (Fin n × Fin n)) :=
  ((A ×ˢ B).image (fun p => p.1 ∪ p.2)).filter (fun E => IsMatching E ∧ E.card ≤ r)

/-- The approximator of a gate. -/
noncomputable def approx : BCirc (Fin n × Fin n) → Finset (Finset (Fin n × Fin n))
  | BCirc.var e => {{e}}
  | BCirc.tt => {∅}
  | BCirc.ff => ∅
  | BCirc.or a b => reduce q r l (approx a ∪ approx b)
  | BCirc.and a b => reduce q r l (andU r (approx a) (approx b))

variable {q r l}

theorem acc_union (A B : Finset (Finset (Fin n × Fin n))) (G : Finset (Fin n × Fin n)) :
    Acc (A ∪ B) G ↔ Acc A G ∨ Acc B G := by
  simp only [Acc, mem_union]
  constructor
  · rintro ⟨E, hE | hE, h⟩
    · exact Or.inl ⟨E, hE, h⟩
    · exact Or.inr ⟨E, hE, h⟩
  · rintro (⟨E, hE, h⟩ | ⟨E, hE, h⟩)
    · exact ⟨E, Or.inl hE, h⟩
    · exact ⟨E, Or.inr hE, h⟩

theorem acc_andU (A B : Finset (Finset (Fin n × Fin n))) (G : Finset (Fin n × Fin n)) :
    Acc (andU r A B) G → Acc A G ∧ Acc B G := by
  rintro ⟨E, hE, hEG⟩
  simp only [andU, mem_filter, mem_image, mem_product] at hE
  obtain ⟨⟨⟨E1, E2⟩, ⟨h1, h2⟩, rfl⟩, -⟩ := hE
  exact ⟨⟨E1, h1, subset_union_left.trans hEG⟩, ⟨E2, h2, subset_union_right.trans hEG⟩⟩

theorem card_andU_le (A B : Finset (Finset (Fin n × Fin n))) : (andU r A B).card ≤ A.card * B.card :=
  (card_filter_le _ _).trans (card_image_le.trans (by rw [card_product]))

theorem approx_good (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 1 ≤ r) (hl : 2 ≤ l) (hm : 1 ≤ mpar r l)
    (C : BCirc (Fin n × Fin n)) : TermsOK r (approx q r l C) ∧ (approx q r l C).card ≤ mpar r l := by
  induction C with
  | var e =>
    refine ⟨fun E hE => ?_, by simp [approx]; exact hm⟩
    simp only [approx, mem_singleton] at hE; subst hE
    exact ⟨fun p hp p' hp' _ => by simp at hp hp'; rw [hp, hp'], by simp; exact hr⟩
  | tt =>
    refine ⟨fun E hE => ?_, by simp [approx]; exact hm⟩
    simp only [approx, mem_singleton] at hE; subst hE
    exact ⟨fun p hp => by simp at hp, by simp⟩
  | ff => exact ⟨fun E hE => by simp [approx] at hE, by simp [approx]⟩
  | or a b ha hb =>
    have hok : TermsOK r (approx q r l a ∪ approx q r l b) := by
      intro E hE; rcases mem_union.1 hE with h | h; exact ha.1 E h; exact hb.1 E h
    obtain ⟨h1, -, h3, -⟩ := reduce_props hq0 hq1 hl _ hok
    exact ⟨h1, h3⟩
  | and a b ha hb =>
    have hok : TermsOK r (andU r (approx q r l a) (approx q r l b)) := fun E hE => (mem_filter.1 hE).2
    obtain ⟨h1, -, h3, -⟩ := reduce_props hq0 hq1 hl _ hok
    exact ⟨h1, h3⟩

theorem acc_approx_var (e : Fin n × Fin n) (G : Finset (Fin n × Fin n)) :
    Acc (approx q r l (BCirc.var e)) G ↔ e ∈ G := by simp [approx, Acc]

/-- Errors introduced at a gate, on a negative test. -/
def NewNeg (q : ℝ) (r l : ℕ) (u : BCirc (Fin n × Fin n)) (x : Fin n ⊕ Fin n → Bool) : Prop :=
  match u with
  | BCirc.or a b => Acc (approx q r l (BCirc.or a b)) (negG x) ∧
      ¬ (Acc (approx q r l a) (negG x) ∨ Acc (approx q r l b) (negG x))
  | BCirc.and a b => Acc (approx q r l (BCirc.and a b)) (negG x) ∧
      ¬ (Acc (approx q r l a) (negG x) ∧ Acc (approx q r l b) (negG x))
  | _ => False

/-- Errors introduced at a gate, on a positive test. -/
def NewPos (q : ℝ) (r l : ℕ) (u : BCirc (Fin n × Fin n)) (G : Finset (Fin n × Fin n)) : Prop :=
  match u with
  | BCirc.and a b => (Acc (approx q r l a) G ∧ Acc (approx q r l b) G) ∧ ¬ Acc (approx q r l (BCirc.and a b)) G
  | _ => False

theorem negErr (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 1 ≤ r) (hl : 2 ≤ l) (hm : 1 ≤ mpar r l)
    (x : Fin n ⊕ Fin n → Bool) (C : BCirc (Fin n × Fin n)) :
    Acc (approx q r l C) (negG x) → (C.eval (negG x)) = false →
      ∃ u ∈ (BCirc.subs C).filter BCirc.IsGate, NewNeg q r l u x := by
  induction C with
  | var e => intro h1 h2; rw [acc_approx_var] at h1; simp [BCirc.eval, h1] at h2
  | tt => intro _ h2; simp [BCirc.eval] at h2
  | ff => intro h1 _; simp [approx, Acc] at h1
  | or a b ha hb =>
    intro h1 h2
    simp only [BCirc.eval, Bool.or_eq_false_iff] at h2
    by_cases hc : Acc (approx q r l a) (negG x) ∨ Acc (approx q r l b) (negG x)
    · rcases hc with hc | hc
      · obtain ⟨u, hu, h⟩ := ha hc h2.1
        exact ⟨u, mem_filter.2 ⟨by simp [BCirc.subs, (mem_filter.1 hu).1], (mem_filter.1 hu).2⟩, h⟩
      · obtain ⟨u, hu, h⟩ := hb hc h2.2
        exact ⟨u, mem_filter.2 ⟨by simp [BCirc.subs, (mem_filter.1 hu).1], (mem_filter.1 hu).2⟩, h⟩
    · exact ⟨BCirc.or a b, mem_filter.2 ⟨BCirc.mem_subs_self _, trivial⟩, h1, hc⟩
  | and a b ha hb =>
    intro h1 h2
    simp only [BCirc.eval, Bool.and_eq_false_iff] at h2
    by_cases hc : Acc (approx q r l a) (negG x) ∧ Acc (approx q r l b) (negG x)
    · rcases h2 with h2 | h2
      · obtain ⟨u, hu, h⟩ := ha hc.1 h2
        exact ⟨u, mem_filter.2 ⟨by simp [BCirc.subs, (mem_filter.1 hu).1], (mem_filter.1 hu).2⟩, h⟩
      · obtain ⟨u, hu, h⟩ := hb hc.2 h2
        exact ⟨u, mem_filter.2 ⟨by simp [BCirc.subs, (mem_filter.1 hu).1], (mem_filter.1 hu).2⟩, h⟩
    · exact ⟨BCirc.and a b, mem_filter.2 ⟨BCirc.mem_subs_self _, trivial⟩, h1, hc⟩

theorem posErr (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 1 ≤ r) (hl : 2 ≤ l) (hm : 1 ≤ mpar r l)
    (G : Finset (Fin n × Fin n)) (C : BCirc (Fin n × Fin n)) :
    C.eval G = true → ¬ Acc (approx q r l C) G →
      ∃ u ∈ (BCirc.subs C).filter BCirc.IsGate, NewPos q r l u G := by
  induction C with
  | var e => intro h1 h2; rw [acc_approx_var] at h2; simp [BCirc.eval] at h1; exact absurd h1 h2
  | tt => intro _ h2; exact absurd ⟨∅, by simp [approx], empty_subset _⟩ h2
  | ff => intro h1 _; simp [BCirc.eval] at h1
  | or a b ha hb =>
    intro h1 h2
    simp only [BCirc.eval, Bool.or_eq_true] at h1
    have hok : TermsOK r (approx q r l a ∪ approx q r l b) := by
      intro E hE
      rcases mem_union.1 hE with h | h
      · exact (approx_good hq0 hq1 hr hl hm a).1 E h
      · exact (approx_good hq0 hq1 hr hl hm b).1 E h
    have hgrow := (reduce_props hq0 hq1 hl _ hok).2.1 G
    rcases h1 with h1 | h1
    · by_cases hc : Acc (approx q r l a) G
      · exact absurd (hgrow ((acc_union _ _ G).2 (Or.inl hc))) h2
      · obtain ⟨u, hu, h⟩ := ha h1 hc
        exact ⟨u, mem_filter.2 ⟨by simp [BCirc.subs, (mem_filter.1 hu).1], (mem_filter.1 hu).2⟩, h⟩
    · by_cases hc : Acc (approx q r l b) G
      · exact absurd (hgrow ((acc_union _ _ G).2 (Or.inr hc))) h2
      · obtain ⟨u, hu, h⟩ := hb h1 hc
        exact ⟨u, mem_filter.2 ⟨by simp [BCirc.subs, (mem_filter.1 hu).1], (mem_filter.1 hu).2⟩, h⟩
  | and a b ha hb =>
    intro h1 h2
    simp only [BCirc.eval, Bool.and_eq_true] at h1
    by_cases hc : Acc (approx q r l a) G ∧ Acc (approx q r l b) G
    · exact ⟨BCirc.and a b, mem_filter.2 ⟨BCirc.mem_subs_self _, trivial⟩, hc, h2⟩
    · by_cases hca : Acc (approx q r l a) G
      · have hcb : ¬ Acc (approx q r l b) G := fun h => hc ⟨hca, h⟩
        obtain ⟨u, hu, h⟩ := hb h1.2 hcb
        exact ⟨u, mem_filter.2 ⟨by simp [BCirc.subs, (mem_filter.1 hu).1], (mem_filter.1 hu).2⟩, h⟩
      · obtain ⟨u, hu, h⟩ := ha h1.1 hca
        exact ⟨u, mem_filter.2 ⟨by simp [BCirc.subs, (mem_filter.1 hu).1], (mem_filter.1 hu).2⟩, h⟩

open Classical in
theorem Pr_newNeg_le (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 1 ≤ r) (hl : 2 ≤ l) (hm : 2 ≤ mpar r l)
    (u : BCirc (Fin n × Fin n)) :
    Pr q (fun x => NewNeg q r l u x) ≤ (mpar r l : ℝ) ^ 2 * (1 - q ^ r) ^ l := by
  have hm1 : 1 ≤ mpar r l := by omega
  have hδ : 0 ≤ (1 - q ^ r) ^ l := pow_nonneg (by linarith [pow_le_one₀ hq0 hq1 (n := r)]) _
  have hmsq : (2 * mpar r l : ℝ) ≤ (mpar r l : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ mpar r l := by exact_mod_cast hm
    nlinarith
  cases u with
  | or a b =>
    have hok : TermsOK r (approx q r l a ∪ approx q r l b) := by
      intro E hE
      rcases mem_union.1 hE with h | h
      · exact (approx_good hq0 hq1 hr hl hm1 a).1 E h
      · exact (approx_good hq0 hq1 hr hl hm1 b).1 E h
    have h4 := (reduce_props hq0 hq1 hl _ hok).2.2.2
    have hc : ((approx q r l a ∪ approx q r l b).card : ℝ) ≤ 2 * mpar r l := by
      have := card_union_le (approx q r l a) (approx q r l b)
      have := (approx_good hq0 hq1 hr hl hm1 a).2
      have := (approx_good hq0 hq1 hr hl hm1 b).2
      exact_mod_cast (by omega : (approx q r l a ∪ approx q r l b).card ≤ 2 * mpar r l)
    calc _ ≤ Pr q (fun x => Acc (reduce q r l (approx q r l a ∪ approx q r l b)) (negG x) ∧
          ¬ Acc (approx q r l a ∪ approx q r l b) (negG x)) := by
          apply Pr_mono hq0 hq1
          rintro x ⟨h1, h2⟩
          exact ⟨h1, fun h => h2 ((acc_union _ _ _).1 h)⟩
      _ ≤ _ := h4
      _ ≤ 2 * mpar r l * (1 - q ^ r) ^ l := mul_le_mul_of_nonneg_right hc hδ
      _ ≤ _ := mul_le_mul_of_nonneg_right hmsq hδ
  | and a b =>
    have hok : TermsOK r (andU r (approx q r l a) (approx q r l b)) := fun E hE => (mem_filter.1 hE).2
    have h4 := (reduce_props hq0 hq1 hl _ hok).2.2.2
    have hc : ((andU r (approx q r l a) (approx q r l b)).card : ℝ) ≤ (mpar r l : ℝ) ^ 2 := by
      have hu := card_andU_le (r := r) (approx q r l a) (approx q r l b)
      have ha' := (approx_good hq0 hq1 hr hl hm1 a).2
      have hb' := (approx_good hq0 hq1 hr hl hm1 b).2
      have : (andU r (approx q r l a) (approx q r l b)).card ≤ mpar r l ^ 2 := by
        rw [sq]; exact hu.trans (Nat.mul_le_mul ha' hb')
      exact_mod_cast this
    calc _ ≤ Pr q (fun x => Acc (reduce q r l (andU r (approx q r l a) (approx q r l b))) (negG x) ∧
          ¬ Acc (andU r (approx q r l a) (approx q r l b)) (negG x)) := by
          apply Pr_mono hq0 hq1
          rintro x ⟨h1, h2⟩
          exact ⟨h1, fun h => h2 (acc_andU _ _ _ h)⟩
      _ ≤ _ := h4
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hδ
  | var e => exact le_trans (le_of_eq (by simp [Pr, Ex, NewNeg])) (mul_nonneg (by positivity) hδ)
  | tt => exact le_trans (le_of_eq (by simp [Pr, Ex, NewNeg])) (mul_nonneg (by positivity) hδ)
  | ff => exact le_trans (le_of_eq (by simp [Pr, Ex, NewNeg])) (mul_nonneg (by positivity) hδ)

open Classical in
theorem card_newPos_le (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 1 ≤ r) (hl : 2 ≤ l) (hm : 1 ≤ mpar r l)
    (u : BCirc (Fin n × Fin n)) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => NewPos q r l u (permGraph σ))).card ≤
      mpar r l ^ 2 * (n - (r + 1)).factorial := by
  cases u with
  | and a b =>
    set A := approx q r l a
    set B := approx q r l b
    have hok : TermsOK r (andU r A B) := fun E hE => (mem_filter.1 hE).2
    have hgrow := (reduce_props hq0 hq1 hl _ hok).2.1
    have hsub : univ.filter (fun σ : Equiv.Perm (Fin n) => NewPos q r l (BCirc.and a b) (permGraph σ)) ⊆
        ((A ×ˢ B).filter (fun p => r < (p.1 ∪ p.2).card)).biUnion
          (fun p => univ.filter (fun σ : Equiv.Perm (Fin n) => p.1 ∪ p.2 ⊆ permGraph σ)) := by
      intro σ hσ
      rw [mem_filter] at hσ
      obtain ⟨-, hσ⟩ := hσ
      simp only [NewPos] at hσ
      obtain ⟨⟨⟨E, hE, hEG⟩, ⟨F, hF, hFG⟩⟩, hno⟩ := hσ
      rw [mem_biUnion]
      refine ⟨(E, F), mem_filter.2 ⟨mem_product.2 ⟨hE, hF⟩, ?_⟩, mem_filter.2 ⟨mem_univ _, union_subset hEG hFG⟩⟩
      by_contra hle
      push Not at hle
      apply hno
      apply hgrow
      refine ⟨E ∪ F, mem_filter.2 ⟨mem_image.2 ⟨(E, F), mem_product.2 ⟨hE, hF⟩, rfl⟩,
        (permGraph_matching σ).subset (union_subset hEG hFG), hle⟩, union_subset hEG hFG⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ ((n - (r + 1)).factorial) fun p hp =>
      card_perm_through_le _ _ (mem_filter.1 hp).2).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
    rw [card_product, sq]
    exact Nat.mul_le_mul (approx_good hq0 hq1 hr hl hm a).2 (approx_good hq0 hq1 hr hl hm b).2
  | var e =>
    have : univ.filter (fun σ : Equiv.Perm (Fin n) => NewPos q r l (BCirc.var e) (permGraph σ)) = ∅ :=
      filter_eq_empty_iff.2 (fun σ _ h => (h : False).elim)
    rw [this]; simp
  | tt =>
    have : univ.filter (fun σ : Equiv.Perm (Fin n) => NewPos q r l (BCirc.tt) (permGraph σ)) = ∅ :=
      filter_eq_empty_iff.2 (fun σ _ h => (h : False).elim)
    rw [this]; simp
  | ff =>
    have : univ.filter (fun σ : Equiv.Perm (Fin n) => NewPos q r l (BCirc.ff) (permGraph σ)) = ∅ :=
      filter_eq_empty_iff.2 (fun σ _ h => (h : False).elim)
    rw [this]; simp
  | or a b =>
    have : univ.filter (fun σ : Equiv.Perm (Fin n) => NewPos q r l (BCirc.or a b) (permGraph σ)) = ∅ :=
      filter_eq_empty_iff.2 (fun σ _ h => (h : False).elim)
    rw [this]; simp

end Approx

/-- **Combinatorial core of `thm:gap`.**  Let `C` be a monotone Boolean circuit (fan-in two, constants
allowed) with `t` gates, accepting every bipartite graph with a perfect matching and rejecting every
graph with `ν(G) ≤ K`.  For `0 ≤ q ≤ 1`, `r ≥ 1`, `l ≥ 2`, `m = r!(2r)!(L-1)^{2r}`, `L = l(r+1)^r`:
either `n! ≤ t m² (n-r-1)!` (empty final approximator) or
`q^r - μ(#outside(S∪T) > K) ≤ t m² (1-q^r)^l`. -/
theorem gap_core (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r l : ℕ) (hr : 1 ≤ r) (hl : 2 ≤ l) (K : ℕ)
    (C : BCirc (Fin n × Fin n)) (hpos : ∀ G, HasPM G → C.eval G = true)
    (hneg : ∀ G, nu G ≤ K → C.eval G = false) :
    (n.factorial : ℝ) ≤ (BCirc.gates C : ℝ) * (mpar r l : ℝ) ^ 2 * (n - (r + 1)).factorial ∨
    q ^ r - Pr q (fun x : Fin n ⊕ Fin n → Bool => K + 1 ≤ falseCount x) ≤
      (BCirc.gates C : ℝ) * (mpar r l : ℝ) ^ 2 * (1 - q ^ r) ^ l := by
  classical
  have hm2 : 2 ≤ mpar r l := by
    unfold mpar
    have h1 : 1 ≤ r.factorial := Nat.factorial_pos r
    have h2 : 2 ≤ (2 * r).factorial := by
      calc 2 = (2 : ℕ).factorial := rfl
        _ ≤ _ := Nat.factorial_le (by omega)
    have hL : 2 ≤ Lpar r l := by
      unfold Lpar; have : 1 ≤ (r + 1) ^ r := Nat.one_le_pow _ _ (by omega); nlinarith
    have h3 : 1 ≤ (Lpar r l - 1) ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
    calc 2 = 1 * 2 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hm1 : 1 ≤ mpar r l := by omega
  set Gs := (BCirc.subs C).filter BCirc.IsGate
  have hGs : Gs.card = BCirc.gates C := rfl
  rcases (approx q r l C).eq_empty_or_nonempty with h0 | ⟨E, hE⟩
  · left
    -- every permutation is a positive error
    have hall : (univ : Finset (Equiv.Perm (Fin n))) ⊆
        Gs.biUnion (fun u => univ.filter (fun σ : Equiv.Perm (Fin n) => NewPos q r l u (permGraph σ))) := by
      intro σ _
      have hev : C.eval (permGraph σ) = true := hpos _ ⟨σ, fun i => mem_permGraph.2 rfl⟩
      have hnacc : ¬ Acc (approx q r l C) (permGraph σ) := by rw [h0]; simp [Acc]
      obtain ⟨u, hu, h⟩ := posErr hq0 hq1 hr hl hm1 _ C hev hnacc
      exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, h⟩⟩
    have := (card_le_card hall).trans (card_biUnion_le.trans
      (sum_le_card_nsmul _ _ _ fun u _ => card_newPos_le hq0 hq1 hr hl hm1 u))
    rw [card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, hGs] at this
    exact_mod_cast (show n.factorial ≤ BCirc.gates C * mpar r l ^ 2 * (n - (r + 1)).factorial by
      rw [mul_assoc]; exact this)
  · right
    have hδ : 0 ≤ (1 - q ^ r) ^ l := pow_nonneg (by linarith [pow_le_one₀ hq0 hq1 (n := r)]) _
    have hEr := ((approx_good hq0 hq1 hr hl hm1 C).1 E hE).2
    calc q ^ r - Pr q (fun x : Fin n ⊕ Fin n → Bool => K + 1 ≤ falseCount x)
        ≤ Pr q (fun x => Acc (approx q r l C) (negG x)) - Pr q (fun x => C.eval (negG x) = true) := by
          have h1 : q ^ r ≤ Pr q (fun x => Acc (approx q r l C) (negG x)) :=
            (Pr_term_accepts hq0 hq1 r E hEr).trans (Pr_mono hq0 hq1 fun x hx => ⟨E, hE, hx⟩)
          have h2 : Pr q (fun x => C.eval (negG x) = true) ≤ Pr q (fun x : Fin n ⊕ Fin n → Bool => K + 1 ≤ falseCount x) := by
            apply Pr_mono hq0 hq1
            intro x hx
            by_contra hlt
            have : nu (negG x) ≤ K := by have := nu_negG_le x; omega
            rw [hneg _ this] at hx; exact Bool.noConfusion hx
          linarith
      _ ≤ Pr q (fun x => ∃ u ∈ Gs, NewNeg q r l u x) := by
          have : Pr q (fun x => Acc (approx q r l C) (negG x)) ≤
              Pr q (fun x => (∃ u ∈ Gs, NewNeg q r l u x) ∨ C.eval (negG x) = true) := by
            apply Pr_mono hq0 hq1
            intro x hx
            by_cases hev : C.eval (negG x) = true
            · exact Or.inr hev
            · exact Or.inl (negErr hq0 hq1 hr hl hm1 x C hx (by simpa using hev))
          linarith [Pr_or_le hq0 hq1 (fun x => ∃ u ∈ Gs, NewNeg q r l u x) (fun x => C.eval (negG x) = true)]
      _ ≤ ∑ u ∈ Gs, Pr q (fun x => NewNeg q r l u x) := by
          convert Pr_biUnion_le hq0 hq1 Gs (fun u x => NewNeg q r l u x)
      _ ≤ ∑ _u ∈ Gs, (mpar r l : ℝ) ^ 2 * (1 - q ^ r) ^ l :=
          sum_le_sum fun u _ => Pr_newNeg_le hq0 hq1 hr hl hm2 u
      _ = _ := by rw [sum_const, nsmul_eq_mul, hGs]; ring

end BoundedCoefficients

#print axioms BoundedCoefficients.gap_core
