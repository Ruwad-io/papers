import Mathlib

/-!
# Article J — le modèle : clauses strictes, `SAT_n`, `prop:upper`(a) pour `SAT_n`, `eq:trivialUB`

* `Clause3 n` : clauses strictes à 3 littéraux sur `n` variables (un ensemble de 3 variables et un
  signe pour chacune). `card_clause3` : `M = 8·C(n,3)`.
* `SATn X` pour un motif de suppression `X : Clause3 n → Bool` (`true` = supprimée).
* `SATn_monotone`, `SATn_bot` (`n ≥ 3`), `SATn_top`.
* `upper_a_SAT` : `prop:upper`(a) tel qu'énoncé, pour `f = SAT_n`.
* `trivialUB` (`eq:trivialUB`) : `SAT_n(X) ⟺ ∃ z, ∀ C violée par z, X_C`, et chaque `z` viole
  exactement une clause sur chaque triple (`card_violated` : `C(n,3)` clauses violées).
-/

namespace MonotoneRealSat

/-- A strict 3-clause on `n` variables: a set of three distinct variables and a sign per variable
(`σ v = true` means the literal `z_v`, `false` means `¬ z_v`). -/
abbrev Clause3 (n : ℕ) := Σ S : {S : Finset (Fin n) // S.card = 3}, (S.1 → Bool)

/-- `M = 8 · C(n,3)`. -/
theorem card_clause3 (n : ℕ) : Fintype.card (Clause3 n) = 8 * n.choose 3 := by
  rw [Fintype.card_sigma]
  have : ∀ S : {S : Finset (Fin n) // S.card = 3}, Fintype.card (S.1 → Bool) = 8 := by
    intro S
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, S.2]; rfl
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_subtype, mul_comm]
  congr 1
  have := Finset.card_powersetCard 3 (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [← this]; congr 1; ext S; simp [Finset.mem_powersetCard]

/-- The clause `C` is satisfied by the assignment `z`. -/
def Sat (z : Fin n → Bool) (C : Clause3 n) : Prop := ∃ v : C.1.1, z v = C.2 v

/-- The clause `C` is violated by `z`. -/
def Violated (z : Fin n → Bool) (C : Clause3 n) : Prop := ∀ v : C.1.1, z v ≠ C.2 v

lemma violated_iff_not_sat (z : Fin n → Bool) (C : Clause3 n) : Violated z C ↔ ¬ Sat z C := by
  simp [Violated, Sat]

/-- `z` is a model of the deletion pattern `X` (`X C = true`: the clause is deleted). -/
def IsModel (X : Clause3 n → Bool) (z : Fin n → Bool) : Prop := ∀ C, X C = false → Sat z C

open Classical in
/-- `#(X)`, the number of models. -/
noncomputable def numModels (X : Clause3 n → Bool) : ℕ :=
  (Finset.univ.filter (fun z => IsModel X z)).card

open Classical in
/-- `SAT_n(X) = [#(X) ≥ 1]`. -/
noncomputable def SATn (X : Clause3 n → Bool) : Bool := decide (∃ z, IsModel X z)

lemma SATn_eq_true (X : Clause3 n → Bool) : SATn X = true ↔ 1 ≤ numModels X := by
  classical
  simp only [SATn, decide_eq_true_eq, numModels, Nat.one_le_iff_ne_zero, ne_eq,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_forall,
    not_not]

/-- Deleting clauses can only create models: `SAT_n` is non-decreasing. -/
theorem SATn_monotone : Monotone (SATn (n := n)) := by
  intro X Y hXY
  classical
  by_cases h : ∃ z, IsModel X z
  · obtain ⟨z, hz⟩ := h
    have : ∃ z, IsModel Y z := ⟨z, fun C hC => hz C (by
      have := hXY C; rw [hC] at this; revert this; cases X C <;> simp)⟩
    simp [SATn, this]
  · simp [SATn, h]

/-- All clauses present, `n ≥ 3`: no model. -/
theorem SATn_bot (hn : 3 ≤ n) : SATn (⊥ : Clause3 n → Bool) = false := by
  classical
  simp only [SATn, decide_eq_false_iff_not, not_exists]
  intro z hz
  let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  have hS : S.card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff], rfl⟩
  obtain ⟨v, hv⟩ := hz ⟨⟨S, hS⟩, fun v => !z v⟩ rfl
  simp at hv

/-- All clauses deleted: every assignment is a model. -/
theorem SATn_top : SATn (⊤ : Clause3 n → Bool) = true := by
  classical
  simp only [SATn, decide_eq_true_eq]
  exact ⟨fun _ => false, fun C hC => by simp at hC⟩

/-- `eq:trivialUB`, the formula: `SAT_n(X) = ⋁_z ⋀_{C violated by z} X_C`. -/
theorem trivialUB (X : Clause3 n → Bool) :
    SATn X = true ↔ ∃ z : Fin n → Bool, ∀ C, Violated z C → X C = true := by
  classical
  rw [SATn, decide_eq_true_iff]
  simp only [IsModel]
  constructor
  · rintro ⟨z, hz⟩; refine ⟨z, fun C hC => ?_⟩
    by_contra h
    exact (violated_iff_not_sat z C).1 hC (hz C (by simpa using h))
  · rintro ⟨z, hz⟩; refine ⟨z, fun C hC => ?_⟩
    by_contra h
    have := hz C ((violated_iff_not_sat z C).2 h); rw [hC] at this; exact absurd this (by simp)

/-- Every `z` violates exactly one clause on each triple of variables: the violated clauses are in
bijection with the triples, so each `⋀` of `eq:trivialUB` has `C(n,3)` leaves (formula of size
`2^n C(n,3)`). -/
theorem card_violated (z : Fin n → Bool) :
    Nat.card {C : Clause3 n // Violated z C} = n.choose 3 := by
  classical
  have e : {C : Clause3 n // Violated z C} ≃ {S : Finset (Fin n) // S.card = 3} :=
    { toFun := fun C => C.1.1
      invFun := fun S => ⟨⟨S, fun v => !z v.1⟩, fun v => by simp⟩
      left_inv := by
        rintro ⟨⟨S, σ⟩, hC⟩
        have : σ = fun v => !z v.1 := by
          funext v; have := hC v
          cases h : z v <;> cases h' : σ v <;> simp_all
        subst this; rfl
      right_inv := fun S => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := Finset.card_powersetCard 3 (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [← this]; congr 1; ext S; simp [Finset.mem_powersetCard]

/-- Number of `true` coordinates, `|X| = ∑_C X_C`. -/
noncomputable def weight {ι : Type*} [Fintype ι] (x : ι → Bool) : ℝ :=
  ((Finset.univ.filter (fun i => x i = true)).card : ℝ)

lemma weight_mono {ι : Type*} [Fintype ι] : Monotone (weight (ι := ι)) := by
  intro x y hxy
  unfold weight
  have : Finset.univ.filter (fun i => x i = true) ⊆ Finset.univ.filter (fun i => y i = true) := by
    intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hx
    have := hxy i; rw [hx] at this; exact top_le_iff.mp this
  exact_mod_cast Finset.card_le_card this

lemma weight_strict {ι : Type*} [Fintype ι] {x y : ι → Bool} (hxy : x ≤ y) (hne : x ≠ y) :
    weight x + 1 ≤ weight y := by
  unfold weight
  have hss : Finset.univ.filter (fun i => x i = true) ⊂ Finset.univ.filter (fun i => y i = true) := by
    refine (Finset.ssubset_iff_subset_ne).mpr ⟨?_, ?_⟩
    · intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hx
      have := hxy i; rw [hx] at this; exact top_le_iff.mp this
    · intro heq; apply hne; funext i
      have := Finset.ext_iff.mp heq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases hx : x i <;> cases hy : y i <;> simp_all
  exact_mod_cast Finset.card_lt_card hss

/-- `prop:upper`(a), as stated, for `SAT_n` (`n ≥ 3`): `P = ∑_C X_C` and `Q = ∑_C X_C - SAT_n`
are non-decreasing, `P - Q = SAT_n` and `Q(1) - Q(0) = M - 1`, `M = 8 C(n,3)`. -/
theorem upper_a_SAT (hn : 3 ≤ n) :
    let P : (Clause3 n → Bool) → ℝ := weight
    let Q : (Clause3 n → Bool) → ℝ := fun X => weight X - (if SATn X then 1 else 0)
    Monotone P ∧ Monotone Q ∧ (∀ X, P X - Q X = if SATn X then 1 else 0) ∧
      Q ⊤ - Q ⊥ = (8 * n.choose 3 : ℕ) - 1 := by
  intro P Q
  refine ⟨weight_mono, ?_, fun X => by simp [P, Q], ?_⟩
  · intro x y hxy
    simp only [Q]
    have hf := SATn_monotone hxy
    cases hfx : SATn x <;> cases hfy : SATn y
    · simpa using weight_mono hxy
    · have hne : x ≠ y := by rintro rfl; rw [hfx] at hfy; exact absurd hfy (by simp)
      have := weight_strict hxy hne
      simp only [Bool.false_eq_true, ite_false, ite_true]; linarith
    · rw [hfx, hfy] at hf; exact absurd hf (by decide)
    · simpa using weight_mono hxy
  · have h1 : weight (⊤ : Clause3 n → Bool) = (8 * n.choose 3 : ℕ) := by
      have := card_clause3 n
      simp only [weight, Pi.top_apply]
      have e : (Finset.univ.filter (fun _ : Clause3 n => (⊤ : Bool) = true)) = Finset.univ :=
        Finset.filter_true_of_mem (fun _ _ => rfl)
      rw [e, Finset.card_univ, this]
    have h0 : weight (⊥ : Clause3 n → Bool) = 0 := by simp [weight]
    simp only [Q, SATn_top, SATn_bot hn, h1, h0]
    simp

end MonotoneRealSat

#print axioms MonotoneRealSat.card_clause3
#print axioms MonotoneRealSat.SATn_monotone
#print axioms MonotoneRealSat.upper_a_SAT
#print axioms MonotoneRealSat.trivialUB
#print axioms MonotoneRealSat.card_violated
