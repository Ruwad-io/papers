/-
# Article F — `prop:trap`: the trapezoids `T_N`
-/
import KineticRepresentations.F_Edge
import KineticRepresentations.F

open MvPolynomial Finset
open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KineticRepresentations

/-- The trapezoid `T_N`: coordinates `(x, z)`, slacks `x, X = 1 − x, z, w = δ + x − z`, `δ = 1/N`. -/
noncomputable def trapData (N : ℕ) : PolyData 4 2 where
  b := ![0, 1, 0, 1 / N]
  G := !![1, 0; -1, 0; 0, 1; 1, -1]

/-- The field `F = (0, 1 − N z)`. -/
noncomputable def trapF (N : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ := ![0, 1 - C (N : ℝ) * X 1]

lemma trap_g (N : ℕ) (ξ : Fin 2 → ℝ) :
    (trapData N).g ξ = ![ξ 0, 1 - ξ 0, ξ 1, 1 / N + ξ 0 - ξ 1] := by
  ext i
  fin_cases i <;> simp [PolyData.g, trapData, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma trap_GF (N : ℕ) (ξ : Fin 2 → ℝ) :
    (trapData N).G *ᵥ evalF (trapF N) ξ = ![0, 0, 1 - N * ξ 1, -(1 - N * ξ 1)] := by
  ext i
  fin_cases i <;> simp [trapData, trapF, evalF, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma trap_G_mulVec (N : ℕ) (v : Fin 2 → ℝ) :
    (trapData N).G *ᵥ v = ![v 0, -v 0, v 1, v 0 - v 1] := by
  ext i
  fin_cases i <;> simp [trapData, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma trap_mem_P {N : ℕ} {ξ : Fin 2 → ℝ} :
    ξ ∈ (trapData N).P ↔ 0 ≤ ξ 0 ∧ 0 ≤ 1 - ξ 0 ∧ 0 ≤ ξ 1 ∧ 0 ≤ 1 / (N : ℝ) + ξ 0 - ξ 1 := by
  simp only [PolyData.P, Set.mem_setOf_eq, trap_g, Fin.forall_fin_succ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero_pi, IsEmpty.forall_iff]
  simp [Fin.forall_fin_succ]

/-- `prop:trap`: the facet arrangement of `T_N` is simple: at every point `ξ ∈ ℝ²`, the normals of the lines
through `ξ` are linearly independent (any relation `∑ c_i G_i = 0` supported on these lines is trivial). -/
theorem trap_arrangement_simple (N : ℕ) (hN : 1 ≤ N) (ξ : Fin 2 → ℝ) (c : Fin 4 → ℝ)
    (hc : ∀ i, (trapData N).g ξ i ≠ 0 → c i = 0) (hrel : Matrix.vecMul c (trapData N).G = 0) :
    c = 0 := by
  have hδ : (0 : ℝ) < 1 / N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have h0 := congrFun hrel 0
  have h1 := congrFun hrel 1
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, trapData] at h0 h1
  have hc' : ∀ i, (trapData N).g ξ i = 0 ∨ c i = 0 := fun i => by
    by_cases h : (trapData N).g ξ i = 0
    · exact Or.inl h
    · exact Or.inr (hc i h)
  have e0 := hc' 0; have e1 := hc' 1; have e2 := hc' 2; have e3 := hc' 3
  simp only [trap_g, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3
  ext i
  rcases e0 with a0 | a0 <;> rcases e1 with a1 | a1 <;> rcases e2 with a2 | a2 <;>
    rcases e3 with a3 | a3 <;> fin_cases i <;> simp <;> linarith

/-! ### Upper bound: a lift of degree `N + 1` -/

section Upper
variable (N : ℕ)

/-- Slack variables `x, X, z, w` as `X 0, X 1, X 2, X 3`. -/
noncomputable abbrev yx : MvPolynomial (Fin 4) ℝ := X 0
noncomputable abbrev yX : MvPolynomial (Fin 4) ℝ := X 1
noncomputable abbrev yz : MvPolynomial (Fin 4) ℝ := X 2
noncomputable abbrev yw : MvPolynomial (Fin 4) ℝ := X 3

noncomputable def κN : ℝ := (N : ℝ) / (N + 1)
noncomputable def δN : ℝ := 1 / (N : ℝ)

/-- `A = N X^N + κ x²`. -/
noncomputable def polyA : MvPolynomial (Fin 4) ℝ := C (N : ℝ) * yX ^ N + C (κN N) * yx ^ 2
/-- `B = κ + ∑_{j=1}^{N−1} (j+1) X^{j−1}`. -/
noncomputable def polyB : MvPolynomial (Fin 4) ℝ :=
  C (κN N) + ∑ j ∈ Ico 1 N, C ((j : ℝ) + 1) * yX ^ (j - 1)
/-- `C = N − κ + ∑_{j=1}^{N−1} (N − j − 1) X^j`. -/
noncomputable def polyC : MvPolynomial (Fin 4) ℝ :=
  C ((N : ℝ) - κN N) + ∑ j ∈ Ico 1 N, C ((N : ℝ) - j - 1) * yX ^ j

/-- The six-term lift, written coordinatewise as `P_i − y_i Q_i`:
`wA V(0,1) + x²XB V(1,1) + δxXB V(1,0) + xXwB V(−1,0) + xXzB V(−1,−1) + xzC V(0,−1)`. -/
noncomputable def trapW : Fin 4 → MvPolynomial (Fin 4) ℝ := ![
  (yx ^ 2 * yX * polyB N + C (δN N) * yx * yX * polyB N) - yx * (yX * yw * polyB N + yX * yz * polyB N),
  (yx * yX * yw * polyB N + yx * yX * yz * polyB N) - yX * (yx ^ 2 * polyB N + C (δN N) * yx * polyB N),
  (yw * polyA N + yx ^ 2 * yX * polyB N) - yz * (yx * yX * polyB N + yx * polyC N),
  (C (δN N) * yx * yX * polyB N + yx * yz * polyC N) - yw * (yx * yX * polyB N + polyA N)]

lemma κN_nonneg : 0 ≤ κN N := by unfold κN; positivity
lemma δN_nonneg : 0 ≤ δN N := by unfold δN; positivity

lemma polyA_nonneg : NonnegCoeffs (polyA N) :=
  ((NonnegCoeffs.C (Nat.cast_nonneg N)).mul ((NonnegCoeffs.X _).pow _)).add
    ((NonnegCoeffs.C (κN_nonneg N)).mul ((NonnegCoeffs.X _).pow _))

lemma polyB_nonneg : NonnegCoeffs (polyB N) :=
  (NonnegCoeffs.C (κN_nonneg N)).add (NonnegCoeffs.sum _ fun j _ =>
    (NonnegCoeffs.C (by positivity)).mul ((NonnegCoeffs.X _).pow _))

lemma polyC_nonneg : NonnegCoeffs (polyC N) := by
  refine (NonnegCoeffs.C ?_).add (NonnegCoeffs.sum _ fun j hj => (NonnegCoeffs.C ?_).mul ((NonnegCoeffs.X _).pow _))
  · unfold κN
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith
  · have : j + 1 ≤ N := (mem_Ico.mp hj).2
    have : ((j : ℝ) + 1) ≤ N := by exact_mod_cast this
    linarith

lemma trapW_kinetic : Kinetic id (trapW N) := by
  have hA := polyA_nonneg N; have hB := polyB_nonneg N; have hC := polyC_nonneg N
  have hX := NonnegCoeffs.X (σ := Fin 4); have hδ := NonnegCoeffs.C (σ := Fin 4) (δN_nonneg N)
  intro i α h
  fin_cases i
  · exact kinetic_of_sub (((hX 0).pow 2 |>.mul (hX 1)).mul hB |>.add (((hδ.mul (hX 0)).mul (hX 1)).mul hB)) _ α h
  · exact kinetic_of_sub ((((hX 0).mul (hX 1)).mul (hX 3)).mul hB |>.add
      ((((hX 0).mul (hX 1)).mul (hX 2)).mul hB)) _ α h
  · exact kinetic_of_sub (((hX 3).mul hA).add ((((hX 0).pow 2).mul (hX 1)).mul hB)) _ α h
  · exact kinetic_of_sub (((((hδ.mul (hX 0)).mul (hX 1)).mul hB)).add (((hX 0).mul (hX 2)).mul hC)) _ α h

lemma eval_polyA (ξ : Fin 2 → ℝ) : eval ((trapData N).g ξ) (polyA N) = trapA N (ξ 0) := by
  simp [polyA, trapA, trap_g, κN]

lemma eval_polyB (ξ : Fin 2 → ℝ) : eval ((trapData N).g ξ) (polyB N) = trapB N (ξ 0) := by
  simp [polyB, trapB, trap_g, κN, map_sum]

lemma eval_polyC (ξ : Fin 2 → ℝ) : eval ((trapData N).g ξ) (polyC N) = trapC N (ξ 0) := by
  simp [polyC, trapC, trap_g, κN, map_sum]

lemma trapW_eval (hN : 1 ≤ N) (ξ : Fin 2 → ℝ) :
    evalV (trapW N) ((trapData N).g ξ) = (trapData N).G *ᵥ evalF (trapF N) ξ := by
  have h1 := trap_identity_one N hN (ξ 0)
  have h2 := trap_identity_two N hN (ξ 0)
  have hA := eval_polyA N ξ
  have hB := eval_polyB N ξ
  have hC := eval_polyC N ξ
  set yv := (trapData N).g ξ with hyv
  have hy : yv = ![ξ 0, 1 - ξ 0, ξ 1, 1 / N + ξ 0 - ξ 1] := trap_g N ξ
  have hy0 : yv 0 = ξ 0 := by rw [hy]; rfl
  have hy1 : yv 1 = 1 - ξ 0 := by rw [hy]; rfl
  have hy2 : yv 2 = ξ 1 := by rw [hy]; rfl
  have hy3 : yv 3 = 1 / N + ξ 0 - ξ 1 := by rw [hy]; rfl
  rw [trap_GF]
  ext i
  fin_cases i <;>
  simp only [evalV, trapW, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Fin.mk_one, Fin.reduceFinMk,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ', Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two] <;>
  simp only [map_add, map_sub, map_mul, map_pow, eval_X, eval_C, hA, hB, hC, hy0, hy1, hy2,
    hy3, δN, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · ring
  · ring
  · linear_combination h1 - ξ 1 * h2
  · linear_combination -(h1 - ξ 1 * h2)

lemma polyB_deg (hN : 2 ≤ N) : (polyB N).totalDegree ≤ N - 2 := by
  apply totalDegree_add_le (totalDegree_C_le _ _)
  apply totalDegree_sum_le
  intro j hj
  have := (mem_Ico.mp hj).2
  exact (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_pow_le _ _)).trans (by omega)

lemma polyA_deg (hN : 2 ≤ N) : (polyA N).totalDegree ≤ N := by
  apply totalDegree_add_le
  · exact (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_pow_le _ _)).trans (by omega)
  · exact (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_pow_le _ _)).trans (by omega)

lemma polyC_deg (hN : 2 ≤ N) : (polyC N).totalDegree ≤ N - 1 := by
  apply totalDegree_add_le (totalDegree_C_le _ _)
  apply totalDegree_sum_le
  intro j hj
  have := (mem_Ico.mp hj).2
  exact (totalDegree_mul_le (totalDegree_C_le _ 0) (totalDegree_X_pow_le _ _)).trans (by omega)

lemma trapW_deg (hN : 2 ≤ N) : DegLE (trapW N) (N + 1) := by
  have hB := polyB_deg N hN; have hA := polyA_deg N hN; have hC := polyC_deg N hN
  have hx : ∀ i : Fin 4, (X i : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 := fun i => totalDegree_X_le i
  have hx2 : ∀ i : Fin 4, ((X i : MvPolynomial (Fin 4) ℝ) ^ 2).totalDegree ≤ 2 :=
    fun i => totalDegree_X_pow_le i 2
  have hc := totalDegree_C_le (σ := Fin 4) (δN N) 0
  intro i
  fin_cases i <;> simp only [trapW, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
    Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_succ']
  · refine totalDegree_sub_le (totalDegree_add_le ?_ ?_) ?_
    · exact (totalDegree_mul_le (totalDegree_mul_le (hx2 0) (hx 1)) hB).trans (by omega)
    · exact (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le hc (hx 0)) (hx 1)) hB).trans (by omega)
    · exact (totalDegree_mul_le (hx 0) (totalDegree_add_le
        (totalDegree_mul_le (totalDegree_mul_le (hx 1) (hx 3)) hB)
        (totalDegree_mul_le (totalDegree_mul_le (hx 1) (hx 2)) hB))).trans (by omega)
  · refine totalDegree_sub_le (totalDegree_add_le ?_ ?_) ?_
    · exact (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le (hx 0) (hx 1)) (hx 3)) hB).trans
        (by omega)
    · exact (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le (hx 0) (hx 1)) (hx 2)) hB).trans
        (by omega)
    · exact (totalDegree_mul_le (hx 1) (totalDegree_add_le (d := N)
        ((totalDegree_mul_le (hx2 0) hB).trans (by omega))
        ((totalDegree_mul_le (totalDegree_mul_le hc (hx 0)) hB).trans (by omega)))).trans (by omega)
  · refine totalDegree_sub_le (totalDegree_add_le ?_ ?_) ?_
    · exact (totalDegree_mul_le (hx 3) hA).trans (by omega)
    · exact (totalDegree_mul_le (totalDegree_mul_le (hx2 0) (hx 1)) hB).trans (by omega)
    · exact (totalDegree_mul_le (hx 2) (totalDegree_add_le (d := N)
        ((totalDegree_mul_le (totalDegree_mul_le (hx 0) (hx 1)) hB).trans (by omega))
        ((totalDegree_mul_le (hx 0) hC).trans (by omega)))).trans (by omega)
  · refine totalDegree_sub_le (totalDegree_add_le ?_ ?_) ?_
    · exact (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le hc (hx 0)) (hx 1)) hB).trans (by omega)
    · exact (totalDegree_mul_le (totalDegree_mul_le (hx 0) (hx 2)) hC).trans (by omega)
    · exact (totalDegree_mul_le (hx 3) (totalDegree_add_le (d := N)
        ((totalDegree_mul_le (totalDegree_mul_le (hx 0) (hx 1)) hB).trans (by omega))
        (hA.trans (by omega)))).trans (by omega)

lemma trapW_cons (y : Fin 4 → ℝ) : evalV (trapW N) y ∈ (trapData N).V := by
  rw [PolyData.mem_V_iff]
  refine ⟨![evalV (trapW N) y 0, evalV (trapW N) y 2], ?_⟩
  rw [trap_G_mulVec]
  ext i
  fin_cases i <;>
  simp only [evalV, trapW, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Fin.mk_one, Fin.reduceFinMk,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ', Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, map_add, map_sub, map_mul, map_pow, eval_X, eval_C] <;> ring

/-- The solution of `ẋ = 0`, `ż = 1 − N z`. -/
noncomputable def trapSol (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![x₀ 0, 1 / N + (x₀ 1 - 1 / N) * Real.exp (-(N * t))]

lemma trapSol_zero (x₀ : Fin 2 → ℝ) : trapSol N x₀ 0 = x₀ := by
  ext i; fin_cases i <;> simp [trapSol]

lemma trapSol_deriv (hN : 1 ≤ N) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (trapSol N x₀) (evalF (trapF N) (trapSol N x₀ t)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simp only [trapSol, evalF, trapF]
    simpa using hasDerivAt_const t (x₀ 0)
  · simp only [trapSol, evalF, trapF]
    have h := ((hasDerivAt_id t).const_mul (-(N : ℝ))).exp
    have h2 := (h.const_mul (x₀ 1 - 1 / (N : ℝ))).const_add (1 / (N : ℝ))
    have hN' : (N : ℝ) ≠ 0 := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      exact this.ne'
    convert h2 using 1
    · funext s; simp [mul_comm]
    · simp
      field_simp
      ring

/-- The six-term lift of `prop:trap`(1) is a conservative kinetic lift of degree `≤ N + 1`. -/
theorem trap_lift_exists (hN : 2 ≤ N) : IsLift0 (trapData N) (trapF N) (trapW N) ∧ DegLE (trapW N) (N + 1) :=
  ⟨isLift0_of_global (trapW_kinetic N) (trapW_cons N) (trapW_eval N (by omega))
    (fun x₀ _ => ⟨trapSol N x₀, trapSol_zero N x₀, fun t _ => trapSol_deriv N (by omega) x₀ t⟩),
   trapW_deg N hN⟩

/-- Lower bound of `prop:trap`(1), via `thm:edge` at `a = 0`, `k = {z = 0}`, `k' = {x = 0}`. -/
theorem trap_lower (hN : 1 ≤ N) (W : Fin 4 → MvPolynomial (Fin 4) ℝ) (hW : IsLift0 (trapData N) (trapF N) W)
    (d : ℕ) (hd : DegLE W d) : N + 1 ≤ d := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hg0 : (trapData N).g 0 = ![(0 : ℝ), 1, 0, 1 / (N : ℝ)] := by rw [trap_g]; simp
  have hact : ∀ i, (trapData N).g 0 i = 0 → i = 0 ∨ i = 2 := by
    intro i hi
    rw [hg0] at hi
    fin_cases i <;> simp at hi ⊢ <;> omega
  have he : (trapData N).G *ᵥ ![0, 1] = ![0, 0, 1, -1] := by rw [trap_G_mulVec]; simp
  have hu : (trapData N).G *ᵥ ![1, 0] = ![1, -1, 0, 1] := by rw [trap_G_mulVec]; simp
  obtain ⟨h1, -, -⟩ := edge_ratio (trapData N) (trapF N) W hW d hd 0 (by rw [trap_mem_P]; simp)
    (by
      intro v hv
      have h0 := hv 0 (by rw [hg0]; simp)
      have h2 := hv 2 (by rw [hg0]; simp)
      rw [trap_G_mulVec] at h0 h2
      simp at h0 h2
      ext i; fin_cases i <;> simp [h0, h2])
    2 0 (by rw [hg0]; simp) (by decide) ![0, 1] ![1, 0] (by rw [he]; simp)
    (by
      intro i hi hik
      rcases hact i hi with h | h
      · subst h; rw [he]; simp
      · exact absurd h hik)
    (by
      intro i hi hik
      rcases hact i hi with h | h
      · exact absurd h hik
      · subst h; rw [hu]; simp)
    (by rw [trap_mem_P]; simp; positivity)
    1 0 one_pos
    (by ext i; fin_cases i <;> simp [evalF, trapF])
    (by
      have : (fun t : ℝ => ((trapData N).G *ᵥ evalF (trapF N) (0 + t • ![1, 0])) 2) = fun _ => 1 := by
        funext t; rw [trap_GF]; simp
      rw [this]; simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have hJ : univ.filter (fun j => ((trapData N).G *ᵥ ![0, 1]) j < 0) = {3} := by
    rw [he]; ext j; fin_cases j <;> simp
  rw [hJ, hu, hg0] at h1
  simp at h1
  have : ((N : ℝ) + 1) ≤ d := by linarith
  exact_mod_cast this

/-- `prop:trap`(1): for `N ≥ 2`, `F = (0, 1 − N z)` has conservative kinetic lifts without auxiliary species on
`T_N`, and their minimal degree is exactly `N + 1`. -/
theorem trap_min_degree (hN : 2 ≤ N) :
    (∃ W, IsLift0 (trapData N) (trapF N) W ∧ DegLE W (N + 1)) ∧
    ∀ W d, IsLift0 (trapData N) (trapF N) W → DegLE W d → N + 1 ≤ d :=
  ⟨⟨trapW N, trap_lift_exists N hN⟩, fun W d hW hd => trap_lower N (by omega) W hW d hd⟩

end Upper

/-! ### `prop:trap`(2): binary splitting and the depth bound -/

section Splitting
variable {R : Type*} [CommRing R] (Y : R)

/-- `S_m = ∑_{i<m} X^i`, `F_m = ∑_{i<m} (i+1) X^i`, `J_m = ∑_{i<m} (m−i) X^i`. -/
def sS (m : ℕ) : R := ∑ i ∈ range m, Y ^ i
def sF (m : ℕ) : R := ∑ i ∈ range m, ((i : R) + 1) * Y ^ i
def sJ (m : ℕ) : R := ∑ i ∈ range m, ((m : R) - i) * Y ^ i

theorem split_P (a b : ℕ) : Y ^ (a + b) = Y ^ a * Y ^ b := pow_add Y a b

theorem split_S (a b : ℕ) : sS Y (a + b) = sS Y a + Y ^ a * sS Y b := by
  induction b with
  | zero => simp [sS]
  | succ b ih =>
    simp only [sS] at ih ⊢
    rw [← add_assoc, sum_range_succ, ih, sum_range_succ, pow_add]; ring

theorem split_F (a b : ℕ) : sF Y (a + b) = sF Y a + Y ^ a * (sF Y b + (a : R) * sS Y b) := by
  induction b with
  | zero => simp [sF, sS]
  | succ b ih =>
    simp only [sF, sS] at ih ⊢
    rw [← add_assoc, sum_range_succ, ih, sum_range_succ, sum_range_succ, pow_add]
    push_cast; ring

lemma sJ_succ (k : ℕ) : sJ Y (k + 1) = sJ Y k + sS Y (k + 1) := by
  simp only [sJ, sS, sum_range_succ]
  have : ∑ i ∈ range k, (((k + 1 : ℕ) : R) - i) * Y ^ i = ∑ i ∈ range k, (((k : R) - i) * Y ^ i + Y ^ i) := by
    refine sum_congr rfl fun i _ => ?_; push_cast; ring
  rw [this, sum_add_distrib]; push_cast; ring

theorem split_J (a b : ℕ) : sJ Y (a + b) = sJ Y a + (b : R) * sS Y a + Y ^ a * sJ Y b := by
  induction b with
  | zero => simp [sJ]
  | succ b ih =>
    rw [← add_assoc, sJ_succ, ih, sJ_succ, show a + b + 1 = a + (b + 1) by ring, split_S]; push_cast; ring

end Splitting

/-- `B = κ + F_{N−1} + S_{N−1}` and `C = N − κ + X J_{N−2}` (with `X = 1 − x`). -/
theorem trapB_split (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    trapB N x = N / (N + 1) + sF (1 - x) (N - 1) + sS (1 - x) (N - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [trapB, sum_Ico_eq_sum_range, add_assoc]
  simp only [add_tsub_cancel_right, add_tsub_cancel_left, sF, sS, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  push_cast; ring

theorem trapC_split (N : ℕ) (hN : 2 ≤ N) (x : ℝ) :
    trapC N x = N - N / (N + 1) + (1 - x) * sJ (1 - x) (N - 2) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  rw [trapC, sum_Ico_eq_sum_range, show M + 2 - 1 = M + 1 by omega, sum_range_succ]
  simp only [sJ, mul_sum, show M + 2 - 2 = M by omega]
  have hlast : ((M + 2 : ℕ) : ℝ) - ((1 + M : ℕ) : ℝ) - 1 = 0 := by push_cast; ring
  rw [hlast, zero_mul, add_zero]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [show 1 + k = k + 1 by omega, pow_succ]; push_cast; ring

/-- Arithmetic circuits (formulas) over the variables `σ`; `mdepth` is the multiplicative depth. -/
inductive Circ (σ : Type*)
  | var : σ → Circ σ
  | const : ℝ → Circ σ
  | add : Circ σ → Circ σ → Circ σ
  | mul : Circ σ → Circ σ → Circ σ

namespace Circ
variable {σ : Type*}
noncomputable def toPoly : Circ σ → MvPolynomial σ ℝ
  | var s => X s
  | const c => C c
  | add a b => toPoly a + toPoly b
  | mul a b => toPoly a * toPoly b

def mdepth : Circ σ → ℕ
  | var _ => 0
  | const _ => 0
  | add a b => max (mdepth a) (mdepth b)
  | mul a b => max (mdepth a) (mdepth b) + 1

/-- A product gate at most doubles the degree. -/
theorem totalDegree_le (c : Circ σ) : (toPoly c).totalDegree ≤ 2 ^ mdepth c := by
  induction c with
  | var s => simp [toPoly, mdepth, totalDegree_X]
  | const a => simp [toPoly, mdepth, totalDegree_C]
  | add a b iha ihb =>
    simp only [toPoly, mdepth]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact iha.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    · exact ihb.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  | mul a b iha ihb =>
    simp only [toPoly, mdepth]
    refine (totalDegree_mul _ _).trans ?_
    have h1 := iha.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left (mdepth a) (mdepth b)))
    have h2 := ihb.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right (mdepth a) (mdepth b)))
    rw [pow_succ]; omega
end Circ

/-- `prop:trap`(2), depth bound: if formulas `c_i` compute the components of a conservative kinetic lift
of `F` without auxiliary species on `T_N`, some `c_i` has multiplicative depth `d` with `2^d ≥ N + 1`,
i.e. `d ≥ log₂(N+1)`. -/
theorem trap_depth_bound (N : ℕ) (hN : 1 ≤ N) (c : Fin 4 → Circ (Fin 4))
    (hW : IsLift0 (trapData N) (trapF N) (fun i => (c i).toPoly)) :
    N + 1 ≤ 2 ^ (Finset.univ.sup fun i => (c i).mdepth) := by
  apply trap_lower N hN _ hW
  intro i
  exact (Circ.totalDegree_le (c i)).trans
    (Nat.pow_le_pow_right (by norm_num) (Finset.le_sup (f := fun i => (c i).mdepth) (mem_univ i)))

end KineticRepresentations

#print axioms KineticRepresentations.trap_arrangement_simple
#print axioms KineticRepresentations.trap_lift_exists
#print axioms KineticRepresentations.trap_lower
#print axioms KineticRepresentations.trap_min_degree
#print axioms KineticRepresentations.trapB_split
#print axioms KineticRepresentations.trapC_split
#print axioms KineticRepresentations.trap_depth_bound
