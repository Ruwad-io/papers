/-
# Article F — calculus for polynomial maps: smoothness, chain rule, local existence of solutions
-/
import KineticRepresentations.F_Defs

open MvPolynomial Finset
open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KineticRepresentations

variable {m n : ℕ}

section Calc
variable {σ : Type*} [Fintype σ]

/-- Polynomial functions are smooth. -/
lemma contDiff_eval (p : MvPolynomial σ ℝ) : ContDiff ℝ ⊤ (fun x : σ → ℝ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (by fun_prop : ContDiff ℝ ⊤ fun x : σ → ℝ => x i)

/-- Chain rule: `d/dt p(y(t)) = ∑_i ∂_i p(y(t)) · y_i'(t)`. -/
lemma hasDerivAt_eval_comp (p : MvPolynomial σ ℝ) {y : ℝ → σ → ℝ} {y' : σ → ℝ} {t : ℝ}
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => eval (y s) p) (∑ i, eval (y t) (pderiv i p) * y' i) t := by
  have hyi : ∀ i, HasDerivAt (fun s => y s i) (y' i) t := fun i => (hasDerivAt_pi.mp hy) i
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, add_mul, sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    classical
    have := hp.mul (hyi i)
    convert this using 1
    · funext s; simp
    · simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, add_mul, sum_add_distrib,
        apply_ite (eval (y t)), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        sum_ite_eq', sum_ite_eq, mem_univ, if_true]
      rw [sum_mul]
      congr 1
      exact sum_congr rfl fun x _ => by ring

/-- Local existence of solutions of `ẋ = F(x)` for a polynomial field `F`. -/
lemma exists_local_solution (F : Fin n → MvPolynomial (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    ∃ ε > 0, ∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧ ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt x (evalF F (x t)) t := by
  have hcd : ContDiff ℝ 1 (evalF F) := by
    rw [contDiff_pi]
    intro i
    exact (contDiff_eval (F i)).of_le le_top
  obtain ⟨r, hr, ε, hε, h⟩ :=
    (hcd.contDiffAt (x := x₀)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨x, hx0, hx⟩ := h x₀ (Metric.mem_closedBall_self hr.le)
  exact ⟨ε, hε, x, hx0, fun t ht => hx t (by simpa using ht)⟩

end Calc

/-- (E) from the identity `W(g(ξ)) = G F(ξ)` for all `ξ ∈ ℝⁿ` (local existence of solutions). -/
theorem isLift0_of_identity {D : PolyData m n} {F : Fin n → MvPolynomial (Fin n) ℝ}
    {W : Fin m → MvPolynomial (Fin m) ℝ} (hkin : Kinetic id W) (hcons : ∀ y, evalV W y ∈ D.V)
    (hpt : ∀ ξ, evalV W (D.g ξ) = D.G *ᵥ evalF F ξ) : IsLift0 D F W := by
  refine ⟨hkin, hcons, fun x₀ _ => ?_⟩
  obtain ⟨ε, hε, x, hx0, hx⟩ := exists_local_solution F x₀
  refine ⟨ε, hε, x, hx0, fun t ht => ?_⟩
  have h1 := (hx t ⟨by linarith [ht.1], ht.2⟩).hasDerivWithinAt (s := Set.Ici t)
  refine ⟨h1, ?_⟩
  rw [hpt]
  exact hasDerivWithinAt_g D h1

end KineticRepresentations

#print axioms KineticRepresentations.isLift0_of_identity
