import Mathlib

/-!
# Article K — `lem:pairs` (division par les paires de racines), Lean 4 + Mathlib, preuves complètes

Norme `‖F‖₁ = Σ|f_k|` sur `ℝ[X]`, sous-multiplicativité `nrm_mul_le` démontrée. Théorème `pairs` :
si `‖Q - sⁿ‖₁ ≤ δ`, `0 ≤ δ < 1`, et `D = Q G`, alors `‖D_lo‖₁ ≤ δ ‖D_hi‖₁` et
`‖D_hi‖₁ ≥ (1-δ) ‖G‖₁` (`lo` = degré `< n`). Cas particulier : `G` (et `Q`) polynômes, alors que
l'article prend `G` analytique sur un disque de rayon `> 1` (série de norme `ℓ¹` finie) ;
l'argument est identique, l'analyticité ne servant qu'à `‖G‖₁ < ∞`. Dans l'article `n = 2j`.
-/

namespace EffectiveBautin

open Polynomial

/-- `ℓ¹` norm of the coefficients restricted to the exponents satisfying `p`. -/
noncomputable def nrmP (p : ℕ → Prop) [DecidablePred p] (F : ℝ[X]) : ℝ :=
  ∑ k ∈ F.support.filter p, |F.coeff k|

/-- `‖F‖₁ = Σ |f_k|`. -/
noncomputable def nrm (F : ℝ[X]) : ℝ := ∑ k ∈ F.support, |F.coeff k|

/-- `‖F_lo‖₁`: part of degree `< n`. -/
noncomputable abbrev nrmLo (n : ℕ) (F : ℝ[X]) : ℝ := nrmP (· < n) F

/-- `‖F_hi‖₁`: part of degree `≥ n`. -/
noncomputable abbrev nrmHi (n : ℕ) (F : ℝ[X]) : ℝ := nrmP (fun k => ¬ k < n) F

variable (p : ℕ → Prop) [DecidablePred p]

lemma nrmP_eq (F : ℝ[X]) (s : Finset ℕ) (hs : F.support ⊆ s) :
    nrmP p F = ∑ k ∈ s.filter p, |F.coeff k| := by
  apply Finset.sum_subset (Finset.filter_subset_filter _ hs)
  intro k hk hk'
  have : k ∉ F.support := fun h => hk' (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hk).2⟩)
  rw [Polynomial.notMem_support_iff.mp this, abs_zero]

lemma nrmP_nonneg (F : ℝ[X]) : 0 ≤ nrmP p F := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma nrm_eq_nrmP (F : ℝ[X]) : nrm F = nrmP (fun _ => True) F := by
  simp [nrm, nrmP]

lemma nrm_split (n : ℕ) (F : ℝ[X]) : nrm F = nrmLo n F + nrmHi n F := by
  simp only [nrm, nrmLo, nrmHi, nrmP]
  rw [Finset.sum_filter_add_sum_filter_not]

lemma nrmP_add_le (F G : ℝ[X]) : nrmP p (F + G) ≤ nrmP p F + nrmP p G := by
  classical
  rw [nrmP_eq p (F + G) (F.support ∪ G.support) Polynomial.support_add,
    nrmP_eq p F (F.support ∪ G.support) Finset.subset_union_left,
    nrmP_eq p G (F.support ∪ G.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [coeff_add]; exact abs_add_le _ _

lemma nrmP_neg (F : ℝ[X]) : nrmP p (-F) = nrmP p F := by
  simp [nrmP, Polynomial.support_neg]

lemma nrmP_zero : nrmP p (0 : ℝ[X]) = 0 := by simp [nrmP]

lemma nrmP_sum_le {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) :
    nrmP p (∑ i ∈ s, F i) ≤ ∑ i ∈ s, nrmP p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrmP_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (nrmP_add_le p _ _).trans (by linarith)

lemma nrmP_monomial_le (k : ℕ) (c : ℝ) : nrmP p (monomial k c) ≤ |c| := by
  rw [nrmP_eq p _ {k} (Polynomial.support_monomial_subset k c)]
  by_cases hk : p k
  · simp [Finset.filter_singleton, hk]
  · simp [Finset.filter_singleton, hk]

/-- Submultiplicativity of the `ℓ¹` norm. -/
lemma nrm_mul_le (F G : ℝ[X]) : nrm (F * G) ≤ nrm F * nrm G := by
  have hF := F.as_sum_support
  have hG := G.as_sum_support
  have hFG : F * G = ∑ i ∈ F.support, ∑ j ∈ G.support,
      monomial (i + j) (F.coeff i * G.coeff j) := by
    conv_lhs => rw [hF, hG]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => monomial_mul_monomial _ _ _ _
  rw [nrm_eq_nrmP, hFG]
  refine (nrmP_sum_le _ _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => nrmP_sum_le _ _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    nrmP_monomial_le _ (i + j) _).trans ?_
  simp only [nrm, Finset.sum_mul_sum, abs_mul, le_refl]

lemma nrmHi_mul_X_pow (n : ℕ) (G : ℝ[X]) : nrmHi n (G * X ^ n) = nrm G := by
  classical
  show nrmP _ _ = _
  rw [nrmP_eq _ _ (G.support.image (· + n))]
  · have : (G.support.image (· + n)).filter (fun k => ¬ k < n) = G.support.image (· + n) :=
      Finset.filter_true_of_mem fun k hk => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk; omega
    rw [this, Finset.sum_image (fun a _ b _ h => by simpa using h)]
    simp [nrm, coeff_mul_X_pow]
  · intro k hk
    rw [Polynomial.mem_support_iff, coeff_mul_X_pow'] at hk
    split_ifs at hk with h
    · exact Finset.mem_image.mpr ⟨k - n, Polynomial.mem_support_iff.mpr hk, by omega⟩
    · exact absurd rfl hk

lemma nrmLo_mul_X_pow (n : ℕ) (G : ℝ[X]) : nrmLo n (G * X ^ n) = 0 := by
  simp only [nrmLo, nrmP]
  exact Finset.sum_eq_zero fun k hk => by
    rw [coeff_mul_X_pow', if_neg (by have := (Finset.mem_filter.mp hk).2; omega), abs_zero]

/-- `lem:pairs`, for polynomials `Q`, `G`: if `‖Q - sⁿ‖₁ ≤ δ < 1` and `D = Q G`, then
`‖D_lo‖₁ ≤ δ ‖D_hi‖₁` and `‖D_hi‖₁ ≥ (1 - δ) ‖G‖₁`, where `D_lo` is the part of degree `< n`. -/
theorem pairs (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (Q G : ℝ[X])
    (hQ : nrm (Q - X ^ n) ≤ δ) :
    nrmLo n (Q * G) ≤ δ * nrmHi n (Q * G) ∧ (1 - δ) * nrm G ≤ nrmHi n (Q * G) := by
  set T := (Q - X ^ n) * G
  have hD : Q * G = G * X ^ n + T := by simp only [T]; ring
  have hT : nrm T ≤ δ * nrm G :=
    (nrm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hQ (by
      rw [nrm_eq_nrmP]; exact nrmP_nonneg _ _))
  have hTs := nrm_split n T
  have hTlo := nrmP_nonneg (· < n) T
  have hThi := nrmP_nonneg (fun k => ¬ k < n) T
  -- hi part: `G X^n = D - T`
  have hhi : nrm G ≤ nrmHi n (Q * G) + nrmHi n T := by
    have : G * X ^ n = Q * G + -T := by rw [hD]; ring
    rw [← nrmHi_mul_X_pow n G, this]
    have h := nrmP_add_le (fun k => ¬ k < n) (Q * G) (-T)
    rw [nrmP_neg] at h
    exact h
  -- lo part
  have hlo : nrmLo n (Q * G) ≤ nrmLo n T := by
    rw [hD]
    have h : nrmLo n (G * X ^ n + T) ≤ nrmLo n (G * X ^ n) + nrmLo n T := nrmP_add_le _ _ _
    rw [nrmLo_mul_X_pow, zero_add] at h
    exact h
  have hG0 : 0 ≤ nrm G := by rw [nrm_eq_nrmP]; exact nrmP_nonneg _ _
  constructor
  · nlinarith
  · nlinarith

end EffectiveBautin

#print axioms EffectiveBautin.pairs
#print axioms EffectiveBautin.nrm_mul_le
