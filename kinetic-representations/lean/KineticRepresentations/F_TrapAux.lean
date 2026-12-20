/-
# Article F — `prop:trap`(3), (4): auxiliary species on `T_N`
-/
import KineticRepresentations.F_Trap

open MvPolynomial Finset
open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KineticRepresentations

variable (N : ℕ)

/-- Slack variable `i` and auxiliary variable `r`. -/
noncomputable abbrev vs {k : ℕ} (i : Fin 4) : MvPolynomial (Fin 4 ⊕ Fin k) ℝ := X (Sum.inl i)
noncomputable abbrev va {k : ℕ} (r : Fin k) : MvPolynomial (Fin 4 ⊕ Fin k) ℝ := X (Sum.inr r)

lemma kinetic_zero_row {σ : Type*} (s : σ) (α : σ →₀ ℕ) (h : (0 : MvPolynomial σ ℝ).coeff α < 0) : α s ≠ 0 := by
  simp at h

lemma trap_gpt (a b : ℝ) : (trapData N).g ![a, b] = ![a, 1 - a, b, 1 / (N : ℝ) + a - b] := by
  rw [trap_g]; rfl

lemma trap_mem_pt (a b : ℝ) :
    ![a, b] ∈ (trapData N).P ↔ 0 ≤ a ∧ 0 ≤ 1 - a ∧ 0 ≤ b ∧ 0 ≤ 1 / (N : ℝ) + a - b := by
  rw [trap_mem_P]; rfl

lemma trap_GF_pt (a b : ℝ) :
    (trapData N).G *ᵥ evalF (trapF N) ![a, b] = ![0, 0, 1 - N * b, -(1 - N * b)] := by
  rw [trap_GF]; rfl

/-! ### One auxiliary species `p = 1/(1+Nx)`: degree 3 -/

/-- `ẋ = Ẋ = 0`, `ż = N p w − N² x p z`, `ẇ = −ż`. -/
noncomputable def W1 : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 1) ℝ := ![0, 0,
  C (N : ℝ) * va 0 * vs 3 - vs 2 * (C ((N : ℝ) ^ 2) * vs 0 * va 0),
  C ((N : ℝ) ^ 2) * vs 0 * va 0 * vs 2 - vs 3 * (C (N : ℝ) * va 0)]

noncomputable def U1 : Fin 1 → MvPolynomial (Fin 4 ⊕ Fin 1) ℝ := ![0]

noncomputable def φ1 (ξ : Fin 2 → ℝ) : Fin 1 → ℝ := ![1 / (1 + N * ξ 0)]

lemma P_x_nonneg {ξ : Fin 2 → ℝ} (h : ξ ∈ (trapData N).P) : 0 ≤ ξ 0 := (trap_mem_P.mp h).1

lemma trapSol_fst (x₀ : Fin 2 → ℝ) (t : ℝ) : trapSol N x₀ t 0 = x₀ 0 := by simp [trapSol]

theorem trap_one_aux (hN : 1 ≤ N) :
    IsLift (trapData N) (trapF N) 1 (W1 N) (U1) (φ1 N) ∧ Admissible (trapData N) (φ1 N) ∧ DegLE (W1 N) 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · apply isLift_of_global
    · intro i α h
      have hX := NonnegCoeffs.X (σ := Fin 4 ⊕ Fin 1)
      have hCN := NonnegCoeffs.C (σ := Fin 4 ⊕ Fin 1) hNpos.le
      fin_cases i
      · exact kinetic_zero_row _ α h
      · exact kinetic_zero_row _ α h
      · exact kinetic_of_sub ((hCN.mul (hX _)).mul (hX _)) _ α h
      · exact kinetic_of_sub (((NonnegCoeffs.C (by positivity)).mul (hX _)).mul (hX _) |>.mul (hX _)) _ α h
    · intro r α h
      fin_cases r; simp [U1] at h
    · intro z
      rw [PolyData.mem_V_iff]
      refine ⟨![0, evalV (W1 N) z 2], ?_⟩
      rw [trap_G_mulVec]
      ext i; fin_cases i <;> simp [evalV, W1] <;> ring
    · intro x hx r
      fin_cases r
      have := P_x_nonneg N hx
      simp [φ1]; positivity
    · intro x₀ hx₀
      have hx0 := P_x_nonneg N hx₀
      refine ⟨trapSol N x₀, fun _ => φ1 N x₀, trapSol_zero N x₀, rfl, fun t _ => ⟨trapSol_deriv N hN x₀ t, ?_, ?_⟩⟩
      · have : evalV U1 (Sum.elim ((trapData N).g (trapSol N x₀ t)) (φ1 N x₀)) = 0 := by
          ext r; fin_cases r; simp [evalV, U1]
        rw [this]; exact hasDerivAt_const t _
      · rw [trap_GF, trap_g]
        have h1 := trap_aux_one (N : ℝ) hNpos (x₀ 0) (trapSol N x₀ t 1) hx0
        ext i
        fin_cases i <;> simp [evalV, W1, φ1, trapSol_fst]
        · linear_combination h1
        · linear_combination -h1
  · refine ⟨fun x hx r => ?_, fun x₀ _ => ⟨1, 1, one_pos, fun x hx _ r => ?_⟩⟩
    · fin_cases r
      have := P_x_nonneg N hx
      simp [φ1]; positivity
    · fin_cases r
      have := P_x_nonneg N hx
      simp only [φ1, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith
  · intro i
    fin_cases i
    · simp [W1]
    · simp [W1]
    · simp only [W1, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.cons_val_succ',
        Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Matrix.cons_val_one]
      exact totalDegree_sub_le
        ((totalDegree_mul_le (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_le _))
          (totalDegree_X_le _)).trans (by norm_num))
        (totalDegree_mul_le (totalDegree_X_le _)
          (totalDegree_mul_le (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_le _))
            (totalDegree_X_le _)))
    · simp only [W1, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_three, Matrix.cons_val_succ',
        Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Matrix.cons_val_one, Fin.succ_one_eq_two, Matrix.cons_val_two]
      exact totalDegree_sub_le
        ((totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le (totalDegree_C_le _ 0)
          (totalDegree_X_le _)) (totalDegree_X_le _)) (totalDegree_X_le _)))
        ((totalDegree_mul_le (totalDegree_X_le _)
          (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_le _))).trans (by norm_num))

/-! ### Two auxiliary species `p = 1/(1+Nx)`, `q = Nx/(1+Nx)`: degree 2 -/

/-- `ż = N (p w − q z)`, `ẇ = −ż`. -/
noncomputable def W2 : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 2) ℝ := ![0, 0,
  C (N : ℝ) * va 0 * vs 3 - vs 2 * (C (N : ℝ) * va 1),
  C (N : ℝ) * va 1 * vs 2 - vs 3 * (C (N : ℝ) * va 0)]

noncomputable def U2 : Fin 2 → MvPolynomial (Fin 4 ⊕ Fin 2) ℝ := ![0, 0]

noncomputable def φ2 (ξ : Fin 2 → ℝ) : Fin 2 → ℝ := ![1 / (1 + N * ξ 0), N * ξ 0 / (1 + N * ξ 0)]

/-- `prop:trap`(3), second system: a conservative kinetic lift of degree `2` with two auxiliary species; the
initialization is nonnegative on `T_N` but `q` vanishes on the facet `x = 0`. -/
theorem trap_two_aux (hN : 1 ≤ N) :
    IsLift (trapData N) (trapF N) 2 (W2 N) U2 (φ2 N) ∧ DegLE (W2 N) 2 ∧
    ∀ ξ, ξ 0 = 0 → φ2 N ξ 1 = 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_, fun ξ h => by simp [φ2, h]⟩
  · apply isLift_of_global
    · intro i α h
      have hX := NonnegCoeffs.X (σ := Fin 4 ⊕ Fin 2)
      have hCN := NonnegCoeffs.C (σ := Fin 4 ⊕ Fin 2) hNpos.le
      fin_cases i
      · exact kinetic_zero_row _ α h
      · exact kinetic_zero_row _ α h
      · exact kinetic_of_sub ((hCN.mul (hX _)).mul (hX _)) _ α h
      · exact kinetic_of_sub ((hCN.mul (hX _)).mul (hX _)) _ α h
    · intro r α h
      fin_cases r <;> simp [U2] at h
    · intro z
      rw [PolyData.mem_V_iff]
      refine ⟨![0, evalV (W2 N) z 2], ?_⟩
      rw [trap_G_mulVec]
      ext i; fin_cases i <;> simp [evalV, W2] <;> ring
    · intro x hx r
      have := P_x_nonneg N hx
      fin_cases r <;> simp [φ2] <;> positivity
    · intro x₀ hx₀
      have hx0 := P_x_nonneg N hx₀
      refine ⟨trapSol N x₀, fun _ => φ2 N x₀, trapSol_zero N x₀, rfl, fun t _ => ⟨trapSol_deriv N hN x₀ t, ?_, ?_⟩⟩
      · have : evalV U2 (Sum.elim ((trapData N).g (trapSol N x₀ t)) (φ2 N x₀)) = 0 := by
          ext r; fin_cases r <;> simp [evalV, U2]
        rw [this]; exact hasDerivAt_const t _
      · rw [trap_GF, trap_g]
        have h1 := trap_aux_two (N : ℝ) hNpos (x₀ 0) (trapSol N x₀ t 1) hx0
        ext i
        fin_cases i <;> simp [evalV, W2, φ2, trapSol_fst]
        · linear_combination h1
        · linear_combination -h1
  · intro i
    fin_cases i
    · simp [W2]
    · simp [W2]
    · simp only [W2, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.cons_val_succ',
        Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Matrix.cons_val_one]
      exact totalDegree_sub_le
        (totalDegree_mul_le (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_le _))
          (totalDegree_X_le _))
        (totalDegree_mul_le (totalDegree_X_le _)
          (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_le _)))
    · simp only [W2, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_three, Matrix.cons_val_succ',
        Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Matrix.cons_val_one, Fin.succ_one_eq_two, Matrix.cons_val_two]
      exact totalDegree_sub_le
        (totalDegree_mul_le (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_le _))
          (totalDegree_X_le _))
        (totalDegree_mul_le (totalDegree_X_le _)
          (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_le _)))

/-! ### `prop:trap`(4): no lift of degree `2` with a positive initialization -/

/-- `prop:trap`(4). Let `(W, U)` be a conservative kinetic lift of `F` on `T_N` with any number `k` of auxiliary
species and an initialization `φ` that is positive on `T_N` (local boundedness not required). Then
`deg W ≥ 3`, i.e. `W` does not have all components of degree `≤ 2`. -/
theorem trap_no_degree_two (hN : 1 ≤ N) (k : ℕ) (W : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin k) ℝ)
    (U : Fin k → MvPolynomial (Fin 4 ⊕ Fin k) ℝ) (φ : (Fin 2 → ℝ) → Fin k → ℝ)
    (hL : IsLift (trapData N) (trapF N) k W U φ) (hφ : ∀ ξ ∈ (trapData N).P, ∀ r, 0 < φ ξ r) :
    ¬ DegLE W 2 := by
  classical
  intro hdeg
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : (0 : ℝ) < 1 / N := by positivity
  have hpt := hL.pointwise
  have hkin := hL.kinW
  -- coefficient relations from (C)
  have hrel : ∀ α, (W 1).coeff α = -(W 0).coeff α ∧ (W 3).coeff α = (W 0).coeff α - (W 2).coeff α := by
    intro α
    obtain ⟨v, hv⟩ := ((trapData N).mem_V_iff _).mp (coeff_mem_of_forall _ W hL.cons α)
    rw [trap_G_mulVec] at hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2; have h3 := congrFun hv 3
    simp at h0 h1 h2 h3
    constructor <;> linarith
  -- the evaluation points
  set y : (Fin 2 → ℝ) → (Fin 4 ⊕ Fin k → ℝ) := fun ξ => Sum.elim ((trapData N).g ξ) (φ ξ) with hy
  have hy_nonneg : ∀ ξ ∈ (trapData N).P, ∀ s, 0 ≤ y ξ s := by
    intro ξ hξ s
    rcases s with i | r
    · exact hξ i
    · exact (hφ ξ hξ r).le
  have hzero : ∀ ξ ∈ (trapData N).P, ∀ α : Fin 4 ⊕ Fin k →₀ ℕ,
      (∀ i, (trapData N).g ξ i = 0 → α (Sum.inl i) = 0) → ∀ s, y ξ s = 0 → α s = 0 := by
    intro ξ hξ α hα s hs
    rcases s with i | r
    · exact hα i hs
    · exact absurd hs (hφ ξ hξ r).ne'
  have heval : ∀ ξ ∈ (trapData N).P, ∀ i, eval (y ξ) (W i) = ((trapData N).G *ᵥ evalF (trapF N) ξ) i :=
    fun ξ hξ i => congrFun (hpt ξ hξ) i
  have hd : (0 : ℝ) < 1 / N := hδ
  -- Step 1: facet `x = 0`
  set ξ1 : Fin 2 → ℝ := ![0, 1 / (N : ℝ) / 2] with hξ1
  have hξ1P : ξ1 ∈ (trapData N).P := by
    rw [hξ1, trap_mem_pt]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hg1 : ∀ i, (trapData N).g ξ1 i = 0 → i = 0 := by
    intro i hi
    rw [hξ1, trap_gpt] at hi
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hi ⊢ <;> first | rfl | (exfalso; linarith)
  have step1 : ∀ α, α (Sum.inl 0) = 0 → (W 0).coeff α = 0 := by
    intro α hα
    refine coeff_eq_zero_of_eval_nonpos (hy_nonneg ξ1 hξ1P) ?_ ?_ α ?_
    · intro β hβ
      by_contra hneg
      exact hkin 0 β (lt_of_not_ge hneg) (hβ _ (by show (trapData N).g ξ1 0 = 0; rw [hξ1, trap_gpt]; rfl))
    · rw [heval ξ1 hξ1P, hξ1, trap_GF_pt]; simp
    · exact hzero ξ1 hξ1P α (fun i hi => by rw [hg1 i hi]; exact hα)
  -- Step 2: facet `X = 0`
  set ξ2 : Fin 2 → ℝ := ![1, 1 / 2] with hξ2
  have hξ2P : ξ2 ∈ (trapData N).P := by
    rw [hξ2, trap_mem_pt]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hg2 : ∀ i, (trapData N).g ξ2 i = 0 → i = 1 := by
    intro i hi
    rw [hξ2, trap_gpt] at hi
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hi ⊢ <;> first | rfl | (exfalso; linarith)
  have step2 : ∀ α, α (Sum.inl 1) = 0 → (W 0).coeff α = 0 := by
    intro α hα
    have : (W 1).coeff α = 0 := by
      refine coeff_eq_zero_of_eval_nonpos (hy_nonneg ξ2 hξ2P) ?_ ?_ α ?_
      · intro β hβ
        by_contra hneg
        exact hkin 1 β (lt_of_not_ge hneg) (hβ _ (by show (trapData N).g ξ2 1 = 0; rw [hξ2, trap_gpt]; simp))
      · rw [heval ξ2 hξ2P, hξ2, trap_GF_pt]; simp
      · exact hzero ξ2 hξ2P α (fun i hi => by rw [hg2 i hi]; exact hα)
    have h := (hrel α).1
    linarith
  -- Step 3: the monomial `x X`
  have hdegα : ∀ i, ∀ α ∈ (W i).support, ∑ s, α s ≤ 2 := fun i α hα => degree_sum_le (hdeg i) hα
  set α0 : Fin 4 ⊕ Fin k →₀ ℕ := Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 1) 1 with hα0
  have hpair0 : ∀ α ∈ (W 0).support, α = α0 := by
    intro α hα
    have hc : (W 0).coeff α ≠ 0 := mem_support_iff.mp hα
    exact finsupp_eq_pair (by simp) (fun h => hc (step1 α h)) (fun h => hc (step2 α h)) (hdegα 0 α hα)
  set ξ3 : Fin 2 → ℝ := ![1 / 2, 1 / (N : ℝ) / 4] with hξ3
  have hξ3P : ξ3 ∈ (trapData N).P := by
    rw [hξ3, trap_mem_pt]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hy3pos : ∀ s, y ξ3 s ≠ 0 := by
    intro s
    rcases s with i | r
    · show (trapData N).g ξ3 i ≠ 0
      rw [hξ3, trap_gpt]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> intro h <;> linarith
    · exact (hφ ξ3 hξ3P r).ne'
  have step3 : ∀ α, (W 0).coeff α = 0 := by
    intro α
    by_contra hc
    have hα := hpair0 α (mem_support_iff.mpr hc)
    have hsum := heval ξ3 hξ3P 0
    rw [hξ3, trap_GF_pt, ← hξ3, eval_eq_mon] at hsum
    simp only [Fin.isValue, Matrix.cons_val_zero] at hsum
    rw [Finset.sum_eq_single α0 (fun β hβ hne => absurd (hpair0 β hβ) hne)
      (fun h => by rw [notMem_support_iff.mp h, zero_mul])] at hsum
    rw [hα] at hc
    have hmon := mon_pos (hy_nonneg ξ3 hξ3P) (α := α0) (fun s hs => absurd hs (hy3pos s))
    rcases mul_eq_zero.mp hsum with h | h
    · exact hc h
    · exact hmon.ne' h
  -- Step 4: `W_w = −W_z`
  have hw : ∀ α, (W 3).coeff α = -(W 2).coeff α := by
    intro α; rw [(hrel α).2, step3]; ring
  -- Step 5: vertex `(0, δ)`
  set ξ4 : Fin 2 → ℝ := ![0, 1 / (N : ℝ)] with hξ4
  have hξ4P : ξ4 ∈ (trapData N).P := by
    rw [hξ4, trap_mem_pt]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hg4 : ∀ i, (trapData N).g ξ4 i = 0 → i = 0 ∨ i = 3 := by
    intro i hi
    rw [hξ4, trap_gpt] at hi
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hi ⊢ <;> first | (simp; done) | (exfalso; linarith)
  have step5 : ∀ α, α (Sum.inl 0) = 0 → α (Sum.inl 3) = 0 → (W 2).coeff α = 0 := by
    intro α hα0' hα3
    refine coeff_eq_zero_of_eval_nonneg (hy_nonneg ξ4 hξ4P) ?_ ?_ α ?_
    · intro β hβ
      have hb3 : β (Sum.inl 3) = 0 := hβ _ (by show (trapData N).g ξ4 3 = 0; rw [hξ4, trap_gpt]; simp)
      have : 0 ≤ (W 3).coeff β := by
        by_contra hneg; exact hkin 3 β (lt_of_not_ge hneg) hb3
      rw [hw] at this; linarith
    · rw [heval ξ4 hξ4P, hξ4, trap_GF_pt]; simp [hNpos.ne']
    · refine hzero ξ4 hξ4P α (fun i hi => ?_)
      rcases hg4 i hi with h | h <;> subst h <;> assumption
  -- Step 6: the facet `w = 0`
  set α1 : Fin 4 ⊕ Fin k →₀ ℕ := Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 2) 1 with hα1
  have hedge : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (W 2).coeff α1 * (x * (1 / N + x)) = -(N * x) := by
    intro x hx0 hx1
    set ξ : Fin 2 → ℝ := ![x, 1 / (N : ℝ) + x] with hξ
    have hξP : ξ ∈ (trapData N).P := by
      rw [hξ, trap_mem_pt]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have hsum := heval ξ hξP 2
    rw [hξ, trap_GF_pt, ← hξ, eval_eq_mon] at hsum
    have hval : (1 - (N : ℝ) * (1 / (N : ℝ) + x)) = -(N * x) := by field_simp; ring
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hsum
    rw [hval] at hsum
    have hyw : y ξ (Sum.inl 3) = 0 := by show (trapData N).g ξ 3 = 0; rw [hξ, trap_gpt]; simp
    rw [Finset.sum_eq_single α1] at hsum
    · rw [← hsum, mon_pair _ (by simp)]
      have h0 : y ξ (Sum.inl 0) = x := by show (trapData N).g ξ 0 = x; rw [hξ, trap_gpt]; simp
      have h2 : y ξ (Sum.inl 2) = 1 / N + x := by show (trapData N).g ξ 2 = _; rw [hξ, trap_gpt]; simp
      rw [h0, h2]
    · intro β hβ hne
      by_cases hb3 : β (Sum.inl 3) = 0
      · exfalso
        have hc : (W 2).coeff β ≠ 0 := mem_support_iff.mp hβ
        have hb0 : β (Sum.inl 0) ≠ 0 := fun h => hc (step5 β h hb3)
        have hle : (W 2).coeff β ≤ 0 := by
          have : 0 ≤ (W 3).coeff β := by
            by_contra hneg; exact hkin 3 β (lt_of_not_ge hneg) hb3
          rw [hw] at this; linarith
        have hb2 : β (Sum.inl 2) ≠ 0 := hkin 2 β (lt_of_le_of_ne hle hc)
        exact hne (finsupp_eq_pair (by simp) hb0 hb2 (hdegα 2 β hβ))
      · rw [mon_eq_zero hyw hb3, mul_zero]
    · intro h; rw [notMem_support_iff.mp h, zero_mul]
  have e1 := hedge 1 zero_le_one le_rfl
  have e2 := hedge (1 / 2) (by norm_num) (by norm_num)
  set c := (W 2).coeff α1
  have : c * (1 / N) = -(N : ℝ) - c := by linarith
  nlinarith

/-- `prop:trap`(3)+(4): the least degree of a lift of `F` on `T_N` with an admissible initialization is exactly
`3`, attained with one auxiliary species. -/
theorem trap_aux_min_degree (hN : 1 ≤ N) :
    (∃ W U φ, IsLift (trapData N) (trapF N) 1 W U φ ∧ Admissible (trapData N) φ ∧ DegLE W 3) ∧
    ∀ k W U φ, IsLift (trapData N) (trapF N) k W U φ → Admissible (trapData N) φ → ¬ DegLE W 2 :=
  ⟨⟨W1 N, U1, φ1 N, trap_one_aux N hN⟩,
   fun k W U φ hL hadm => trap_no_degree_two N hN k W U φ hL hadm.1⟩

end KineticRepresentations

#print axioms KineticRepresentations.trap_one_aux
#print axioms KineticRepresentations.trap_two_aux
#print axioms KineticRepresentations.trap_no_degree_two
#print axioms KineticRepresentations.trap_aux_min_degree
