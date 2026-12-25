import KineticRepresentations.F_Defs

/-!
# Article F — `lem:local`, direction « relèvement cinétique ⇒ test local »

`lem:local` (article) : `F` passe le test local ssi il existe `W̃` cinétique avec `W̃(g(x)) = G F(x)`.
On formalise ici le sens `W̃ ⇒ test local` (avec `p_i = W̃_i|_{y_i = 0}`), de bout en bout.
Le sens réciproque (division par `g_i`, inverse à gauche rationnel de `G`) n'est pas formalisé.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

open MvPolynomial Finset
open scoped Matrix Classical

namespace KineticRepresentations

variable {m n : ℕ}

lemma eval_monomial_mon {σ : Type*} [Fintype σ] (y : σ → ℝ) (α : σ →₀ ℕ) (c : ℝ) :
    eval y (monomial α c) = c * mon y α := by
  rw [eval_monomial, Finsupp.prod_fintype]
  · rfl
  · intro i; simp

/-- Restriction `W_i|_{y_i = 0}` : on garde les monômes sans `y_i`. -/
noncomputable def restrictZero {σ : Type*} (p : MvPolynomial σ ℝ) (s : σ) : MvPolynomial σ ℝ :=
  ∑ α ∈ p.support.filter (fun α => α s = 0), monomial α (p.coeff α)

lemma coeff_restrictZero {σ : Type*} (p : MvPolynomial σ ℝ) (s : σ) (β : σ →₀ ℕ) :
    (restrictZero p s).coeff β = if β ∈ p.support.filter (fun α => α s = 0) then p.coeff β else 0 := by
  unfold restrictZero
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]

lemma eval_restrictZero {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) (s : σ) (y : σ → ℝ)
    (hy : y s = 0) : eval y (restrictZero p s) = eval y p := by
  conv_rhs => rw [p.as_sum]
  rw [← Finset.sum_filter_add_sum_filter_not p.support (fun α => α s = 0), map_add, restrictZero]
  have : eval y (∑ α ∈ p.support.filter (fun α => ¬ α s = 0), monomial α (p.coeff α)) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro α hα
    rw [eval_monomial_mon, mon_eq_zero hy (Finset.mem_filter.mp hα).2, mul_zero]
  rw [this, add_zero]

/-- `lem:local`, sens direct (article : « If `W̃_i = P_i − y_i Q_i`, setting `y_i = 0` gives the local
test with `p_i = P_i|_{y_i=0}` »). Si `W̃` est cinétique et `W̃(g(x)) = G F(x)` pour tout `x`, alors `F`
passe le test local. -/
theorem localTest_of_kinetic (D : PolyData m n) (F : Fin n → MvPolynomial (Fin n) ℝ)
    (Wt : Fin m → MvPolynomial (Fin m) ℝ) (hkin : Kinetic id Wt)
    (hW : ∀ x, evalV Wt (D.g x) = D.G *ᵥ evalF F x) : LocalTest D F := by
  intro i
  refine ⟨restrictZero (Wt i) i, ?_, ?_, ?_⟩
  · intro β
    rw [coeff_restrictZero]
    split_ifs with h
    · by_contra hneg
      exact hkin i β (lt_of_not_ge hneg) (Finset.mem_filter.mp h).2
    · exact le_refl 0
  · intro α hα
    rw [mem_support_iff, coeff_restrictZero] at hα
    split_ifs at hα with h
    · exact (Finset.mem_filter.mp h).2
    · exact absurd rfl hα
  · intro x hx
    rw [eval_restrictZero _ _ _ hx]
    exact (congrFun (hW x) i).symm

end KineticRepresentations

#print axioms KineticRepresentations.localTest_of_kinetic
