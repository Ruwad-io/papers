import RosslerNewhouse.Sinks

/-!
# Sinks near a tangency: Lemma `le:renorm`, Steps 4 to 6

* `retMat`, `retMat_iff`: Step 5, the matrix `L` obtained from the cross form.
* `trace_retMat`: the identity `eq:trace`. `det_retMat`: the determinant of `L`.
* `eigenvalue_norm`, `sq_eq`: Step 6, trace `0` and `0 < det < 1` imply that both eigenvalues have
  modulus `√det < 1`.
* `exists_trace_zero`: Steps 4 and 5 as one statement. From `eq:F` and `eq:cross`: for all large `n`
  there is a solution `(X, η, μ)` of the equations of the periodic points with `tr L = 0`, and it
  tends to `(X_*, 0, 0)`. `cross_consistent` is an example of the hypotheses.
* `return_deriv`: `L` is the derivative of the return map.
* `Passage.sinks`, `Passage.renorm`: the conclusion of the lemma, sinks of arbitrarily large
  period, for `f_μ = P²` and for `P`.
-/

open Set Filter Topology Metric Function

namespace RosslerNewhouse.Renorm

/-! ### Step 5: the matrix `L` -/

/-- The matrix `L = Df_μ^{n+N}` at a periodic point, computed from the partial derivatives of `F`,
`G` and of `φ_n`, `ψ_n`. The indices `X`, `Y` are the partial derivatives with respect to the
first and the second variable. -/
noncomputable def retMat (FX FY GX GY φX φY ψX ψY : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(FX - φY * GX) / φX, (FY - φY * GY) / φX;
    ψX * ((FX - φY * GX) / φX) + ψY * GX, ψX * ((FY - φY * GY) / φX) + ψY * GY]

/-- "For the last `n` steps a variation satisfies `δξ₀ = ∂_Xφ_n δX' + ∂_Yφ_n δη₀`,
`δη' = ∂_Xψ_n δX' + ∂_Yψ_n δη₀`, where `(δX', δη')` is the variation at the end, and
`(δξ₀, δη₀) = (F_X δX + F_η δη, G_X δX + G_η δη)`. We solve for `(δX', δη')`." If `∂_Xφ_n ≠ 0`
there is exactly one solution, and it is `L (δX, δη)`. -/
theorem retMat_iff {FX FY GX GY φX φY ψX ψY : ℝ} (h : φX ≠ 0) (dX dη dX' dη' : ℝ) :
    (FX * dX + FY * dη = φX * dX' + φY * (GX * dX + GY * dη) ∧
      dη' = ψX * dX' + ψY * (GX * dX + GY * dη)) ↔
    ![dX', dη'] = (retMat FX FY GX GY φX φY ψX ψY).mulVec ![dX, dη] := by
  have e : (retMat FX FY GX GY φX φY ψX ψY).mulVec ![dX, dη] =
      ![((FX - φY * GX) * dX + (FY - φY * GY) * dη) / φX,
        ψX * (((FX - φY * GX) * dX + (FY - φY * GY) * dη) / φX) + ψY * (GX * dX + GY * dη)] := by
    ext i
    fin_cases i <;> simp [retMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [e]
  have h1 : dX' = ((FX - φY * GX) * dX + (FY - φY * GY) * dη) / φX ↔
      FX * dX + FY * dη = φX * dX' + φY * (GX * dX + GY * dη) := by
    rw [eq_div_iff h]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨h2, h3⟩
    have h4 := h1.2 h2
    ext i
    fin_cases i
    · simpa using h4
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h3, h4]
  · intro h2
    have h3 := congrFun h2 0
    have h4 := congrFun h2 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h3 h4
    refine ⟨h1.1 h3, ?_⟩
    rw [h4, h3]

/-- The right-hand side of `eq:trace`. -/
def rhs (FX FY GX GY φX φY ψX ψY : ℝ) : ℝ :=
  FX - φY * GX + ψX * (FY - φY * GY) + φX * ψY * GY

/-- **The identity `eq:trace`**. -/
theorem trace_retMat {FX FY GX GY φX φY ψX ψY : ℝ} (h : φX ≠ 0) :
    φX * (retMat FX FY GX GY φX φY ψX ψY).trace = rhs FX FY GX GY φX φY ψX ψY := by
  rw [Matrix.trace_fin_two]
  simp only [retMat, rhs, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

/-- The determinant of `L`, in the same notation. The paper does not need this formula, because
`0 < det L < 1` follows from (F1). -/
theorem det_retMat {FX FY GX GY φX φY ψX ψY : ℝ} (h : φX ≠ 0) :
    φX * (retMat FX FY GX GY φX φY ψX ψY).det = ψY * (FX * GY - FY * GX) := by
  rw [Matrix.det_fin_two]
  simp only [retMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

/-! ### Step 6: the eigenvalues -/

/-- **Step 6.** "The eigenvalues of `L` have sum `0` and product `det L`, so both have modulus
`(det L)^{1/2} < 1`." The eigenvalues are the complex roots of the characteristic polynomial. -/
theorem eigenvalue_norm {L : Matrix (Fin 2) (Fin 2) ℝ} (ht : L.trace = 0) (h0 : 0 < L.det)
    (h1 : L.det < 1) {z : ℂ} (hz : (L.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    ‖z‖ = √L.det ∧ ‖z‖ < 1 := by
  have h2 : z ^ 2 = -(L.det : ℂ) := by
    rw [Matrix.charpoly_fin_two, ht] at hz
    simp only [Polynomial.IsRoot.def, map_zero, zero_mul, sub_zero, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap] at hz
    linear_combination hz
  have h3 : ‖z‖ ^ 2 = L.det := by
    rw [← norm_pow, h2, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have h4 : ‖z‖ = √L.det := by rw [← h3, Real.sqrt_sq (norm_nonneg z)]
  refine ⟨h4, ?_⟩
  rw [h4]
  exact (Real.sqrt_lt' one_pos).2 (by simpa using h1)

/-- If the trace is `0`, then `L² = -det L`. -/
theorem sq_eq {L : Matrix (Fin 2) (Fin 2) ℝ} (ht : L.trace = 0) : L * L = (-L.det) • 1 := by
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two]
  have h : L 1 1 = -L 0 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h] <;> ring

/-! ### Steps 4 and 5: a zero of the trace on the curve of periodic points -/

/-- Partial derivative with respect to the first variable. -/
noncomputable def d1 (f : ℝ × ℝ × ℝ → ℝ) (w : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f w (1, 0, 0)

/-- Partial derivative with respect to the second variable. -/
noncomputable def d2 (f : ℝ × ℝ × ℝ → ℝ) (w : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f w (0, 1, 0)

/-- Partial derivative with respect to the third variable, the parameter `μ`. -/
noncomputable def d3 (f : ℝ × ℝ × ℝ → ℝ) (w : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f w (0, 0, 1)

/-- The point `(X, G(X, η, μ), μ)` at which `φ_n` and `ψ_n` are taken. -/
def mid (G : ℝ × ℝ × ℝ → ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (w.1, G w, w.2.2)

/-- The matrix `L` at the point `w = (X, η, μ)`. -/
noncomputable def Lmat (F G φ ψ : ℝ × ℝ × ℝ → ℝ) (w : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  retMat (d1 F w) (d2 F w) (d1 G w) (d2 G w) (d1 φ (mid G w)) (d2 φ (mid G w))
    (d1 ψ (mid G w)) (d2 ψ (mid G w))

/-- The results of Steps 2 and 3. The variables of `F`, `G` are `(X, η, μ)`, and those of `φ_n`,
`ψ_n` are `(X, Y, μ)`. -/
structure Cross (F G : ℝ × ℝ × ℝ → ℝ) (φ ψ : ℕ → ℝ × ℝ × ℝ → ℝ) (Xs Ys : ℝ) : Prop where
  /-- "Near `(X_*, 0)` and for small `μ` we write `f_μ^N(X, η) = (F(X, η, μ), G(X, η, μ))`." These
  are smooth functions; the class `C²` is enough. -/
  smoothF : ContDiffAt ℝ 2 F (Xs, 0, 0)
  /-- See `smoothF`. -/
  smoothG : ContDiffAt ℝ 2 G (Xs, 0, 0)
  /-- `eq:F`: "`F = 0`" at `(X_*, 0, 0)`. -/
  F0 : F (Xs, 0, 0) = 0
  /-- "a point `q⁺ = (0, Y_*) = f_0^N(q⁻)`". -/
  G0 : G (Xs, 0, 0) = Ys
  /-- `eq:F`: "`∂_X F = 0`". -/
  FX : d1 F (Xs, 0, 0) = 0
  /-- `eq:F`: "`∂_X² F ≠ 0`". -/
  FXX : d1 (d1 F) (Xs, 0, 0) ≠ 0
  /-- `eq:F`: "`∂_μ F ≠ 0`". -/
  Fmu : d3 F (Xs, 0, 0) ≠ 0
  /-- `eq:cross`: "`φ_n`, `ψ_n` and all their first partial derivatives are at most
  `C₁(σ'^{-n} + λ'^n)`, `∂_X φ_n ≠ 0`." They are `C¹` functions. Only a neighbourhood of
  `(X_*, Y_*, 0)` is needed, and only that the bound tends to `0`. -/
  cross : ∃ Ω, IsOpen Ω ∧ (Xs, Ys, (0 : ℝ)) ∈ Ω ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ n, ContDiffOn ℝ 1 (φ n) Ω ∧ ContDiffOn ℝ 1 (ψ n) Ω ∧ ∀ w ∈ Ω,
      (|φ n w| ≤ ε n ∧ |d1 (φ n) w| ≤ ε n ∧ |d2 (φ n) w| ≤ ε n ∧ |d3 (φ n) w| ≤ ε n) ∧
      (|ψ n w| ≤ ε n ∧ |d1 (ψ n) w| ≤ ε n ∧ |d2 (ψ n) w| ≤ ε n ∧ |d3 (ψ n) w| ≤ ε n) ∧
      d1 (φ n) w ≠ 0

/-- A curve of zeros of `e` that crosses the zeros of `t`. Here `e` is `E_n`, divided by `∂_μF`,
and `t` is the right-hand side of `eq:trace`, divided by `∂_X²F`; the first variable is `X - X_*`.
"The equation `E_n(X, μ) = 0` has exactly one small solution `μ = m_n(X)`. It is continuous in
`X`"; "It is continuous in `X`, so it vanishes at some `X_n`". -/
lemma core {e t : ℝ × ℝ → ℝ} {δ ρ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ s ∈ Icc (-δ) δ, ∀ μ ∈ Icc (-δ) δ, ∀ μ' ∈ Icc (-δ) δ, μ ≤ μ' →
      (μ' - μ) / 2 ≤ e (s, μ') - e (s, μ))
    (h2 : ContinuousOn e (Icc (-δ) δ ×ˢ Icc (-δ) δ))
    (h3 : ∀ s ∈ Icc (-δ) δ, |e (s, 0)| ≤ δ / 2 ∧ |e (s, 0)| ≤ ρ / 2)
    (h5 : ContinuousOn t (Icc (-δ) δ ×ˢ Icc (-δ) δ))
    (h6 : ∀ μ ∈ Icc (-δ) δ, |μ| ≤ ρ → t (-δ, μ) ≤ 0 ∧ 0 ≤ t (δ, μ)) :
    ∃ s ∈ Icc (-δ) δ, ∃ μ ∈ Icc (-δ) δ, e (s, μ) = 0 ∧ t (s, μ) = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hl : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hr : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have ex : ∀ s ∈ Icc (-δ) δ, ∃ μ ∈ Icc (-δ) δ, e (s, μ) = 0 := by
    intro s hs
    have hc : ContinuousOn (fun μ => e (s, μ)) (Icc (-δ) δ) :=
      h2.comp (by fun_prop) fun μ hμ => ⟨hs, hμ⟩
    have k1 := h1 s hs (-δ) hl 0 h0 (by linarith)
    have k2 := h1 s hs 0 h0 δ hr hδ.le
    have k3 := abs_le.1 (h3 s hs).1
    obtain ⟨μ, hμ, h⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ) hc
      (show (0 : ℝ) ∈ Icc (e (s, -δ)) (e (s, δ)) from ⟨by linarith [k3.2], by linarith [k3.1]⟩)
    exact ⟨μ, hμ, h⟩
  choose! m hm hm0 using ex
  -- the distance of a point to the curve
  have key : ∀ s ∈ Icc (-δ) δ, ∀ μ ∈ Icc (-δ) δ, |μ - m s| ≤ 2 * |e (s, μ)| := by
    intro s hs μ hμ
    rcases le_total μ (m s) with h | h
    · have := h1 s hs μ hμ (m s) (hm s hs) h
      rw [hm0 s hs] at this
      rw [abs_of_nonpos (by linarith)]
      linarith [neg_le_abs (e (s, μ))]
    · have := h1 s hs (m s) (hm s hs) μ hμ h
      rw [hm0 s hs] at this
      rw [abs_of_nonneg (by linarith)]
      linarith [le_abs_self (e (s, μ))]
  have hmc : ContinuousOn m (Icc (-δ) δ) := by
    intro s hs
    have hc : ContinuousWithinAt (fun s' => 2 * |e (s', m s)|) (Icc (-δ) δ) s := by
      have : ContinuousOn (fun s' => e (s', m s)) (Icc (-δ) δ) :=
        h2.comp (by fun_prop) fun s' hs' => ⟨hs', hm s hs⟩
      exact (this.abs.const_mul 2) s hs
    have hc' : Tendsto (fun s' => 2 * |e (s', m s)|) (𝓝[Icc (-δ) δ] s) (𝓝 0) := by
      have := hc.tendsto
      simpa [hm0 s hs] using this
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ?_ hc')
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    rw [dist_comm, Real.dist_eq]
    exact key s' hs' (m s) (hm s hs)
  have hmρ : ∀ s ∈ Icc (-δ) δ, |m s| ≤ ρ := by
    intro s hs
    have := key s hs 0 h0
    rw [zero_sub, abs_neg] at this
    linarith [(h3 s hs).2]
  have htc : ContinuousOn (fun s => t (s, m s)) (Icc (-δ) δ) :=
    h5.comp (continuousOn_id.prodMk hmc) fun s hs => ⟨hs, hm s hs⟩
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ) htc
    (show (0 : ℝ) ∈ Icc (t (-δ, m (-δ))) (t (δ, m δ)) from
      ⟨(h6 _ (hm _ hl) (hmρ _ hl)).1, (h6 _ (hm _ hr) (hmρ _ hr)).2⟩)
  exact ⟨s, hs, m s, hm s hs, hm0 s hs, h⟩

/-- A linear form on `ℝ³` in terms of its three coefficients. -/
lemma form_apply (A : ℝ × ℝ × ℝ →L[ℝ] ℝ) (x y z : ℝ) :
    A (x, y, z) = x * A (1, 0, 0) + y * A (0, 1, 0) + z * A (0, 0, 1) := by
  have : (x, y, z) = x • ((1, 0, 0) : ℝ × ℝ × ℝ) + y • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      z • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
  rw [this, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]

/-- The norm of a linear form for the maximum norm. -/
lemma form_norm {A : ℝ × ℝ × ℝ →L[ℝ] ℝ} {ε : ℝ} (h1 : |A (1, 0, 0)| ≤ ε)
    (h2 : |A (0, 1, 0)| ≤ ε) (h3 : |A (0, 0, 1)| ≤ ε) : ‖A‖ ≤ 3 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  refine A.opNorm_le_bound (by positivity) ?_
  rintro ⟨x, y, z⟩
  have hx : |x| ≤ ‖(x, y, z)‖ := norm_fst_le (x, y, z)
  have hyz : ‖(y, z)‖ ≤ ‖(x, y, z)‖ := norm_snd_le (x, y, z)
  have hy : |y| ≤ ‖(x, y, z)‖ := (norm_fst_le (y, z)).trans hyz
  have hz : |z| ≤ ‖(x, y, z)‖ := (norm_snd_le (y, z)).trans hyz
  rw [form_apply, Real.norm_eq_abs]
  calc |x * A (1, 0, 0) + y * A (0, 1, 0) + z * A (0, 0, 1)|
      ≤ |x| * |A (1, 0, 0)| + |y| * |A (0, 1, 0)| + |z| * |A (0, 0, 1)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_) <;>
          simp only [abs_mul, le_refl]
    _ ≤ ‖(x, y, z)‖ * ε + ‖(x, y, z)‖ * ε + ‖(x, y, z)‖ * ε := by gcongr
    _ = 3 * ε * ‖(x, y, z)‖ := by ring

lemma norm3 (x y z : ℝ) : ‖(x, y, z)‖ = max |x| (max |y| |z|) := by
  rw [Prod.norm_def, Prod.norm_def]; rfl

variable {F G : ℝ × ℝ × ℝ → ℝ} {φ ψ : ℕ → ℝ × ℝ × ℝ → ℝ} {Xs Ys : ℝ}

/-- The partial derivatives of a `C²` function are continuous. -/
lemma continuousAt_fderiv_apply {f : ℝ × ℝ × ℝ → ℝ} {w : ℝ × ℝ × ℝ} (h : ContDiffAt ℝ 2 f w)
    (v : ℝ × ℝ × ℝ) : ContinuousAt (fun w => fderiv ℝ f w v) w :=
  ((h.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const

lemma continuousAt_mid {w : ℝ × ℝ × ℝ} (h : ContinuousAt G w) : ContinuousAt (mid G) w :=
  continuousAt_fst.prodMk (h.prodMk (continuousAt_snd.snd))

/-- The functions `w ↦ φ_n(X, G(w), μ)` and `w ↦ ψ_n(X, G(w), μ)` are small and have small Lipschitz
constants near `(X_*, 0, 0)`. -/
lemma small_lipschitz (H : Cross F G φ ψ Xs Ys) : ∃ Ω, IsOpen Ω ∧ ∃ ε : ℕ → ℝ,
    Tendsto ε atTop (𝓝 0) ∧ (∀ n, ContDiffOn ℝ 1 (φ n) Ω ∧ ContDiffOn ℝ 1 (ψ n) Ω ∧ ∀ w ∈ Ω,
      (|φ n w| ≤ ε n ∧ |d1 (φ n) w| ≤ ε n ∧ |d2 (φ n) w| ≤ ε n) ∧
      (|ψ n w| ≤ ε n ∧ |d1 (ψ n) w| ≤ ε n ∧ |d2 (ψ n) w| ≤ ε n) ∧ d1 (φ n) w ≠ 0) ∧
    ∃ K : ℝ, 1 ≤ K ∧ ∃ N ∈ 𝓝 (Xs, (0 : ℝ), (0 : ℝ)), (∀ w ∈ N, mid G w ∈ Ω) ∧
      ∀ n, ∀ w ∈ N, ∀ w' ∈ N,
        |φ n (mid G w) - φ n (mid G w')| ≤ K * ε n * ‖w - w'‖ ∧
        |ψ n (mid G w) - ψ n (mid G w')| ≤ K * ε n * ‖w - w'‖ := by
  obtain ⟨Ω, hΩ, hmem, ε, hε, h⟩ := H.cross
  refine ⟨Ω, hΩ, ε, hε, fun n => ⟨(h n).1, (h n).2.1, fun w hw => ?_⟩, ?_⟩
  · obtain ⟨a, b, c⟩ := (h n).2.2 w hw
    exact ⟨⟨a.1, a.2.1, a.2.2.1⟩, ⟨b.1, b.2.1, b.2.2.1⟩, c⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ _ hmem
  obtain ⟨K₀, t, ht, hK⟩ :=
    (H.smoothG.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  have hc : ContinuousAt (mid G) (Xs, 0, 0) := continuousAt_mid H.smoothG.continuousAt
  have hpre : mid G ⁻¹' ball (Xs, Ys, 0) r ∈ 𝓝 (Xs, (0 : ℝ), (0 : ℝ)) := by
    refine hc.preimage_mem_nhds ?_
    have : mid G (Xs, 0, 0) = (Xs, Ys, 0) := by simp [mid, H.G0]
    rw [this]
    exact ball_mem_nhds _ hr
  refine ⟨3 * max 1 (K₀ : ℝ), by linarith [le_max_left 1 (K₀ : ℝ)],
    t ∩ mid G ⁻¹' ball (Xs, Ys, 0) r,
    inter_mem ht hpre, fun w hw => hball hw.2, fun n w hw w' hw' => ?_⟩
  have hmid : ‖mid G w - mid G w'‖ ≤ max 1 (K₀ : ℝ) * ‖w - w'‖ := by
    have h1 : ‖G w - G w'‖ ≤ K₀ * ‖w - w'‖ := hK.norm_sub_le hw.1 hw'.1
    have p := norm_nonneg (w - w')
    have h2 : ‖(w - w').1‖ ≤ ‖w - w'‖ := norm_fst_le _
    have h3 : ‖(w - w').2.2‖ ≤ ‖w - w'‖ := (norm_snd_le _).trans (norm_snd_le _)
    have k1 : ‖w - w'‖ ≤ max 1 (K₀ : ℝ) * ‖w - w'‖ := le_mul_of_one_le_left p (le_max_left _ _)
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le (h2.trans k1) (max_le (h1.trans ?_) (h3.trans k1))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) p
  have hε0 : 0 ≤ ε n := (abs_nonneg _).trans ((h n).2.2 _ hmem).1.1
  have lip : ∀ f : ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ 1 f Ω →
      (∀ w ∈ Ω, |d1 f w| ≤ ε n ∧ |d2 f w| ≤ ε n ∧ |d3 f w| ≤ ε n) →
      |f (mid G w) - f (mid G w')| ≤ 3 * max 1 (K₀ : ℝ) * ε n * ‖w - w'‖ := by
    intro f hf hb
    have := (convex_ball (Xs, Ys, (0 : ℝ)) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
      (C := 3 * ε n)
      (fun z hz => (hf.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds (hball hz)))
      (fun z hz => form_norm (hb z (hball hz)).1 (hb z (hball hz)).2.1 (hb z (hball hz)).2.2)
      hw'.2 hw.2
    rw [Real.norm_eq_abs] at this
    calc _ ≤ 3 * ε n * ‖mid G w - mid G w'‖ := this
      _ ≤ 3 * ε n * (max 1 (K₀ : ℝ) * ‖w - w'‖) := by gcongr
      _ = _ := by ring
  exact ⟨lip _ (h n).1 fun w hw => ((h n).2.2 w hw).1.2,
    lip _ (h n).2.1 fun w hw => ((h n).2.2 w hw).2.1.2⟩

/-- The estimate of `eq:trace`: the terms with `φ_n`, `ψ_n` are small. -/
lemma rhs_sub_le {FX FY GX GY φX φY ψX ψY ν B : ℝ} (hν : ν ≤ 1)
    (h1 : |FY| ≤ B) (h2 : |GX| ≤ B) (h3 : |GY| ≤ B) (k1 : |φX| ≤ ν) (k2 : |φY| ≤ ν)
    (k3 : |ψX| ≤ ν) (k4 : |ψY| ≤ ν) : |rhs FX FY GX GY φX φY ψX ψY - FX| ≤ 4 * B * ν := by
  have h0 : 0 ≤ ν := (abs_nonneg _).trans k1
  have e : rhs FX FY GX GY φX φY ψX ψY - FX =
      -(φY * GX) + ψX * FY + (-(ψX * φY * GY) + φX * ψY * GY) := by unfold rhs; ring
  have j1 : |-(φY * GX)| ≤ ν * B := by rw [abs_neg, abs_mul]; gcongr
  have j2 : |ψX * FY| ≤ ν * B := by rw [abs_mul]; gcongr
  have j3 : |-(ψX * φY * GY)| ≤ ν * 1 * B := by
    rw [abs_neg, abs_mul, abs_mul]; gcongr; exact k2.trans hν
  have j4 : |φX * ψY * GY| ≤ ν * 1 * B := by
    rw [abs_mul, abs_mul]; gcongr; exact k4.trans hν
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  linarith

/-- The functions are differentiable at the points where they are used, and `∂_X φ_n ≠ 0`. -/
structure Smooth (F G φ ψ : ℝ × ℝ × ℝ → ℝ) (w : ℝ × ℝ × ℝ) : Prop where
  /-- `F` is differentiable at `w`. -/
  diffF : DifferentiableAt ℝ F w
  /-- `G` is differentiable at `w`. -/
  diffG : DifferentiableAt ℝ G w
  /-- `φ_n` is differentiable at `(X, G(w), μ)`. -/
  diffφ : DifferentiableAt ℝ φ (mid G w)
  /-- `ψ_n` is differentiable at `(X, G(w), μ)`. -/
  diffψ : DifferentiableAt ℝ ψ (mid G w)
  /-- "`∂_X φ_n ≠ 0`". -/
  ne : d1 φ (mid G w) ≠ 0

/-- **Lemma `le:renorm`, Steps 4 and 5.** For all large `n` there is a solution `(X, η, μ)` of
"`F(X, η, μ) = φ_n(X, G(X, η, μ), μ)`, `η = ψ_n(X, G(X, η, μ), μ)`" with `tr L = 0`, and it is as
close to `(X_*, 0, 0)` as we want: "we can choose `X_n → X_*`, and then `μ_n = m_n(X_n) → 0`". -/
theorem exists_trace_zero (H : Cross F G φ ψ Xs Ys) {U : Set (ℝ × ℝ × ℝ)}
    (hU : U ∈ 𝓝 (Xs, (0 : ℝ), (0 : ℝ))) :
    ∀ᶠ n in atTop, ∃ w ∈ U, F w = φ n (mid G w) ∧ w.2.1 = ψ n (mid G w) ∧
      Smooth F G (φ n) (ψ n) w ∧ (Lmat F G (φ n) (ψ n) w).trace = 0 := by
  obtain ⟨Ω, hΩ, ε, hε, hcr, K, hK, N, hN, hNΩ, hlip⟩ := small_lipschitz H
  set w₀ : ℝ × ℝ × ℝ := (Xs, 0, 0) with hw₀
  -- the derivatives at `(X_*, 0, 0)`
  set c := d3 F w₀ with hc
  set a := d2 F w₀ with ha
  set κ := d1 (d1 F) w₀ with hκ
  set κη := d2 (d1 F) w₀ with hκη
  set κμ := d3 (d1 F) w₀ with hκμ
  have hc0 : 0 < |c| := abs_pos.2 H.Fmu
  have hκ0 : 0 < |κ| := abs_pos.2 H.FXX
  obtain ⟨q, hq0, hq1, hq2⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ |κμ| * q ≤ |κ| / 8 := by
    refine ⟨min 1 (|κ| / (8 * (|κμ| + 1))), by positivity, min_le_left _ _, ?_⟩
    calc |κμ| * min 1 (|κ| / (8 * (|κμ| + 1))) ≤ (|κμ| + 1) * (|κ| / (8 * (|κμ| + 1))) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = |κ| / 8 := by field_simp
  -- the neighbourhoods
  have s1 : ∀ᶠ p in 𝓝 w₀ ×ˢ 𝓝 w₀, ‖F p.1 - F p.2 - fderiv ℝ F w₀ (p.1 - p.2)‖ ≤
      |c| * q / 8 * ‖p.1 - p.2‖ := by
    rw [← nhds_prod_eq]
    have h1 : HasStrictFDerivAt F (fderiv ℝ F w₀) w₀ :=
      H.smoothF.hasStrictFDerivAt_fderiv (by norm_num)
    exact h1.isLittleO.def (by positivity)
  obtain ⟨N₁, hN₁, hF⟩ := (eventually_prod_self_iff (r := fun w w' =>
    ‖F w - F w' - fderiv ℝ F w₀ (w - w')‖ ≤ |c| * q / 8 * ‖w - w'‖)).1 s1
  have dF : DifferentiableAt ℝ (d1 F) w₀ :=
    ((H.smoothF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have s2 : ∀ᶠ w in 𝓝 w₀, ‖d1 F w - d1 F w₀ - fderiv ℝ (d1 F) w₀ (w - w₀)‖ ≤
      |κ| / 8 * ‖w - w₀‖ := dF.hasFDerivAt.isLittleO.def (by positivity)
  set B := |a| + |d1 G w₀| + |d2 G w₀| + 1 with hB
  have s3 : ∀ᶠ w in 𝓝 w₀, |d2 F w| ≤ B ∧ |d1 G w| ≤ B ∧ |d2 G w| ≤ B := by
    have p1 := abs_nonneg a
    have p2 := abs_nonneg (d1 G w₀)
    have p3 := abs_nonneg (d2 G w₀)
    have k : ∀ f : ℝ × ℝ × ℝ → ℝ, ContDiffAt ℝ 2 f w₀ → ∀ v, |fderiv ℝ f w₀ v| < B →
        ∀ᶠ w in 𝓝 w₀, |fderiv ℝ f w v| ≤ B := fun f hf v hv =>
      ((continuousAt_fderiv_apply hf v).abs.eventually_lt continuousAt_const hv).mono
        fun _ h => h.le
    refine (k F H.smoothF _ ?_).and ((k G H.smoothG _ ?_).and (k G H.smoothG _ ?_))
    · change |a| < B; linarith
    · change |d1 G w₀| < B; linarith
    · change |d2 G w₀| < B; linarith
  have s4 : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ 2 F w ∧ ContDiffAt ℝ 2 G w :=
    (H.smoothF.eventually (by simp)).and (H.smoothG.eventually (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hU hN) (inter_mem hN₁ (s2.and (s3.and s4))))
  have hδ' : ∀ w ∈ closedBall w₀ δ, w ∈ U ∧ w ∈ N ∧ w ∈ N₁ ∧
      ‖d1 F w - d1 F w₀ - fderiv ℝ (d1 F) w₀ (w - w₀)‖ ≤ |κ| / 8 * ‖w - w₀‖ ∧
      (|d2 F w| ≤ B ∧ |d1 G w| ≤ B ∧ |d2 G w| ≤ B) ∧ ContDiffAt ℝ 2 F w ∧ ContDiffAt ℝ 2 G w :=
    fun w hw => ⟨(hball hw).1.1, (hball hw).1.2, (hball hw).2.1, (hball hw).2.2⟩
  -- the numbers `n` that are large enough
  have small : ∀ k d : ℝ, 0 < d → ∀ᶠ n in atTop, k * ε n ≤ d := fun k d hd => by
    have h1 : Tendsto (fun n => k * ε n) atTop (𝓝 0) := by simpa using hε.const_mul k
    exact (h1.eventually_lt_const hd).mono fun _ h => h.le
  filter_upwards [small 1 δ hδ, small 1 1 one_pos, small K (1 / 2) (by norm_num),
    small ((|a| + 1) * K) (|c| / 8) (by positivity),
    small (|a| + 1) (|c| * q * δ / 8) (by positivity), small |κη| (|κ| * δ / 8) (by positivity),
    small (4 * B) (|κ| * δ / 8) (by positivity)] with n n1 n1' n2 n3 n4 n5 n6
  rw [one_mul] at n1 n1'
  obtain ⟨hφc, hψc, hb⟩ := hcr n
  have hin : ∀ X' h μ, |X'| ≤ δ → |h| ≤ δ → |μ| ≤ δ → (Xs + X', h, μ) ∈ closedBall w₀ δ := by
    intro X' h μ h1 h2 h3
    rw [mem_closedBall, dist_eq_norm]
    have : (Xs + X', h, μ) - w₀ = (X', h, μ) := by simp [hw₀]
    rw [this, norm3]
    exact max_le h1 (max_le h2 h3)
  have hν : 0 ≤ ε n := by
    have := hin 0 0 0 (by simpa using hδ.le) (by simpa using hδ.le) (by simpa using hδ.le)
    exact (abs_nonneg _).trans (hb _ (hNΩ _ (hδ' _ this).2.1)).1.1
  have hKν : 0 ≤ K * ε n := by positivity
  -- the solution `η = η_n(X, μ)` of the second equation
  have ex : ∀ z : ℝ × ℝ, |z.1| ≤ δ → |z.2| ≤ δ →
      ∃ h, |h| ≤ ε n ∧ h = ψ n (mid G (Xs + z.1, h, z.2)) := by
    intro z h1 h2
    have hmem : ∀ h ∈ Icc (-δ) δ, (Xs + z.1, h, z.2) ∈ closedBall w₀ δ := fun h hh =>
      hin _ _ _ h1 (abs_le.2 hh) h2
    have hcont : ContinuousOn (fun h => h - ψ n (mid G (Xs + z.1, h, z.2))) (Icc (-δ) δ) := by
      refine continuousOn_id.sub ?_
      refine hψc.continuousOn.comp (fun h hh => ?_) fun h hh => hNΩ _ (hδ' _ (hmem h hh)).2.1
      have k1 : ContinuousAt (mid G) (Xs + z.1, h, z.2) :=
        continuousAt_mid (hδ' _ (hmem h hh)).2.2.2.2.2.2.continuousAt
      exact (ContinuousAt.comp (f := fun h : ℝ => (Xs + z.1, h, z.2)) k1
        (by fun_prop)).continuousWithinAt
    have hval : ∀ h ∈ Icc (-δ) δ, |ψ n (mid G (Xs + z.1, h, z.2))| ≤ ε n := fun h hh =>
      (hb _ (hNΩ _ (hδ' _ (hmem h hh)).2.1)).2.1.1
    have hl : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
    have hr : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
    obtain ⟨h, hh, h0⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ) hcont
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by linarith [(abs_le.1 (hval _ hl)).1], by linarith [(abs_le.1 (hval _ hr)).2]⟩)
    have h0 : h = ψ n (mid G (Xs + z.1, h, z.2)) := by simpa [sub_eq_zero] using h0
    refine ⟨h, ?_, h0⟩
    have := hval h hh
    rwa [← h0] at this
  choose! h hh1 hh2 using ex
  -- the curve `z ↦ (X, η_n(X, μ), μ)`, `z = (X - X_*, μ)`
  set j : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (Xs + z.1, h z, z.2) with hj
  have mem_box : ∀ z ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ, |z.1| ≤ δ ∧ |z.2| ≤ δ := fun z hz =>
    ⟨abs_le.2 hz.1, abs_le.2 hz.2⟩
  have hjmem : ∀ z ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ, j z ∈ closedBall w₀ δ := fun z hz =>
    hin _ _ _ (mem_box z hz).1 ((hh1 z (mem_box z hz).1 (mem_box z hz).2).trans n1) (mem_box z hz).2
  -- `η_n` has a small Lipschitz constant
  have hhlip : ∀ z ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ, ∀ z' ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ,
      |h z - h z'| ≤ K * ε n * ‖z - z'‖ ∧ ‖j z - j z'‖ ≤ ‖z - z'‖ := by
    intro z hz z' hz'
    have e1 : ‖j z - j z'‖ = max |z.1 - z'.1| (max |h z - h z'| |z.2 - z'.2|) := by
      have : j z - j z' = (z.1 - z'.1, h z - h z', z.2 - z'.2) := by simp [hj]
      rw [this, norm3]
    have e2 : ‖z - z'‖ = max |z.1 - z'.1| |z.2 - z'.2| := rfl
    have k1 := (hlip n _ (hδ' _ (hjmem z hz)).2.1 _ (hδ' _ (hjmem z' hz')).2.1).2
    have k2 : ψ n (mid G (j z)) = h z := (hh2 z (mem_box z hz).1 (mem_box z hz).2).symm
    have k3 : ψ n (mid G (j z')) = h z' := (hh2 z' (mem_box z' hz').1 (mem_box z' hz').2).symm
    rw [k2, k3] at k1
    have k4 : ‖j z - j z'‖ ≤ ‖z - z'‖ := by
      by_contra hlt
      rw [not_le] at hlt
      have k5 : ‖j z - j z'‖ = |h z - h z'| := by
        rw [e1] at hlt ⊢
        rw [e2] at hlt
        rcases max_cases |z.1 - z'.1| (max |h z - h z'| |z.2 - z'.2|) with ⟨u, -⟩ | ⟨u, -⟩
        · rw [u] at hlt; exact absurd (le_max_left _ _) (not_le.2 hlt)
        · rw [u] at hlt ⊢
          rcases max_cases |h z - h z'| |z.2 - z'.2| with ⟨v, -⟩ | ⟨v, -⟩
          · exact v
          · rw [v] at hlt; exact absurd (le_max_right _ _) (not_le.2 hlt)
      rw [k5] at k1 hlt
      have k6 := norm_nonneg (z - z')
      have k7 : K * ε n * |h z - h z'| ≤ 1 / 2 * |h z - h z'| := by gcongr
      linarith
    exact ⟨k1.trans (by gcongr), k4⟩
  have hjc : ContinuousOn j (Icc (-δ) δ ×ˢ Icc (-δ) δ) := by
    refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul ?_)
    intro z hz z' hz'
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (hhlip z hz z' hz').2
  have hmidc : ContinuousOn (fun z => mid G (j z)) (Icc (-δ) δ ×ˢ Icc (-δ) δ) := fun z hz =>
    (continuousAt_mid (hδ' _ (hjmem z hz)).2.2.2.2.2.2.continuousAt).comp_continuousWithinAt
      (hjc z hz)
  have hmidΩ : ∀ z ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ, mid G (j z) ∈ Ω := fun z hz =>
    hNΩ _ (hδ' _ (hjmem z hz)).2.1
  -- the functions `E_n` and the right-hand side of `eq:trace` on the curve
  set E : ℝ × ℝ → ℝ := fun z => F (j z) - φ n (mid G (j z)) with hE
  set R : ℝ × ℝ → ℝ := fun z => rhs (d1 F (j z)) (d2 F (j z)) (d1 G (j z)) (d2 G (j z))
    (d1 (φ n) (mid G (j z))) (d2 (φ n) (mid G (j z))) (d1 (ψ n) (mid G (j z)))
    (d2 (ψ n) (mid G (j z))) with hR
  have hFj : ∀ z ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ, ∀ z' ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ,
      |F (j z) - F (j z') - ((h z - h z') * a + (z.2 - z'.2) * c)| ≤ |c| * q / 8 * ‖z - z'‖ := by
    intro z hz z' hz'
    have k1 := hF _ (hδ' _ (hjmem z hz)).2.2.1 _ (hδ' _ (hjmem z' hz')).2.2.1
    have k2 : j z - j z' = (z.1 - z'.1, h z - h z', z.2 - z'.2) := by simp [hj]
    have k3 : fderiv ℝ F w₀ (j z - j z') = (h z - h z') * a + (z.2 - z'.2) * c := by
      rw [k2, form_apply]
      change (z.1 - z'.1) * d1 F w₀ + (h z - h z') * a + (z.2 - z'.2) * c = _
      rw [H.FX]; ring
    rw [k3, Real.norm_eq_abs] at k1
    exact k1.trans (mul_le_mul_of_nonneg_left (hhlip z hz z' hz').2 (by positivity))
  have box0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hKε : ε n ≤ K * ε n := le_mul_of_one_le_left hν hK
  have hcore : ∃ s ∈ Icc (-δ) δ, ∃ μ ∈ Icc (-δ) δ, c⁻¹ * E (s, μ) = 0 ∧ κ⁻¹ * R (s, μ) = 0 := by
    refine core (e := fun z => c⁻¹ * E z) (t := fun z => κ⁻¹ * R z) (ρ := q * δ) hδ ?_ ?_ ?_ ?_ ?_
    · -- `E_n` is monotone in `μ`
      intro s hs μ hμ μ' hμ' hle
      have hz : (s, μ) ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ := ⟨hs, hμ⟩
      have hz' : (s, μ') ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ := ⟨hs, hμ'⟩
      have nz : ‖((s, μ') : ℝ × ℝ) - (s, μ)‖ = μ' - μ := by
        have : ((s, μ') : ℝ × ℝ) - (s, μ) = (0, μ' - μ) := by simp
        rw [this, Prod.norm_def]
        simp [abs_of_nonneg (sub_nonneg.2 hle), hle]
      have hd : 0 ≤ μ' - μ := sub_nonneg.2 hle
      have k1 := hFj _ hz' _ hz
      have k2 := (hlip n _ (hδ' _ (hjmem _ hz')).2.1 _ (hδ' _ (hjmem _ hz)).2.1).1
      have k3 := (hhlip _ hz' _ hz).1
      have k4 := (hhlip _ hz' _ hz).2
      rw [nz] at k1 k3 k4
      have k5 : |E (s, μ') - E (s, μ) - (μ' - μ) * c| ≤ |c| / 2 * (μ' - μ) := by
        have e : E (s, μ') - E (s, μ) - (μ' - μ) * c =
            (F (j (s, μ')) - F (j (s, μ)) - ((h (s, μ') - h (s, μ)) * a + (μ' - μ) * c)) +
              ((h (s, μ') - h (s, μ)) * a -
                (φ n (mid G (j (s, μ'))) - φ n (mid G (j (s, μ))))) := by
          simp only [hE]; ring
        have m1 : |(h (s, μ') - h (s, μ)) * a| ≤ K * ε n * (μ' - μ) * |a| := by
          rw [abs_mul]; gcongr
        have m2 : |φ n (mid G (j (s, μ'))) - φ n (mid G (j (s, μ)))| ≤ K * ε n * (μ' - μ) :=
          k2.trans (by gcongr)
        have m3 : |c| * q / 8 * (μ' - μ) ≤ |c| * 1 / 8 * (μ' - μ) := by gcongr
        have m4 : (|a| + 1) * K * ε n * (μ' - μ) ≤ |c| / 8 * (μ' - μ) := by gcongr
        have m5 : 0 ≤ |c| * (μ' - μ) := by positivity
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add k1 (abs_sub _ _)).trans ?_)
        linarith
      have k6 : |c⁻¹ * E (s, μ') - c⁻¹ * E (s, μ) - (μ' - μ)| ≤ (μ' - μ) / 2 := by
        have e : c⁻¹ * E (s, μ') - c⁻¹ * E (s, μ) - (μ' - μ) =
            c⁻¹ * (E (s, μ') - E (s, μ) - (μ' - μ) * c) := by
          have : c ≠ 0 := H.Fmu
          field_simp
        rw [e, abs_mul, abs_inv, inv_mul_le_iff₀ hc0]
        linarith
      linarith [(abs_le.1 k6).1]
    · -- `E_n` is continuous
      refine continuousOn_const.mul (ContinuousOn.sub (fun z hz => ?_)
        (hφc.continuousOn.comp hmidc hmidΩ))
      exact (hδ' _ (hjmem z hz)).2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hjc z hz)
    · -- `E_n` is small for `μ = 0`
      intro s hs
      have hz : (s, (0 : ℝ)) ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ := ⟨hs, box0⟩
      have k1 := hF _ (hδ' _ (hjmem _ hz)).2.2.1 _ (mem_of_mem_nhds hN₁)
      have k2 : j (s, 0) - w₀ = (s, h (s, 0), 0) := by simp [hj, hw₀]
      have k3 : fderiv ℝ F w₀ (j (s, 0) - w₀) = h (s, 0) * a := by
        rw [k2, form_apply]
        change s * d1 F w₀ + h (s, 0) * a + 0 * c = _
        rw [H.FX]; ring
      have k4 : ‖j (s, 0) - w₀‖ ≤ δ := by
        have := hjmem _ hz
        rwa [mem_closedBall, dist_eq_norm] at this
      rw [k3, H.F0, Real.norm_eq_abs, sub_zero] at k1
      have k5 := hh1 (s, 0) (mem_box _ hz).1 (mem_box _ hz).2
      have k6 := (hb _ (hmidΩ _ hz)).1.1
      have k7 : |E (s, 0)| ≤ |c| * (q * δ / 2) := by
        have e : E (s, 0) = (F (j (s, 0)) - h (s, 0) * a) +
            (h (s, 0) * a - φ n (mid G (j (s, 0)))) := by simp only [hE]; ring
        have m1 : |h (s, 0) * a| ≤ ε n * |a| := by rw [abs_mul]; gcongr
        have m2 : |c| * q / 8 * ‖j (s, 0) - w₀‖ ≤ |c| * q / 8 * δ := by gcongr
        have m3 : 0 ≤ |c| * q * δ := by positivity
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add k1 (abs_sub _ _)).trans ?_)
        linarith
      have k8 : |c⁻¹ * E (s, 0)| ≤ q * δ / 2 := by
        rw [abs_mul, abs_inv, inv_mul_le_iff₀ hc0]
        exact k7
      refine ⟨k8.trans ?_, k8⟩
      have : q * δ ≤ 1 * δ := by gcongr
      linarith
    · -- the right-hand side of `eq:trace` is continuous
      have c1 : ∀ f : ℝ × ℝ × ℝ → ℝ, (∀ w ∈ closedBall w₀ δ, ContDiffAt ℝ 2 f w) → ∀ v,
          ContinuousOn (fun z => fderiv ℝ f (j z) v) (Icc (-δ) δ ×ˢ Icc (-δ) δ) :=
        fun f hf v z hz => ContinuousAt.comp_continuousWithinAt (f := j)
          (g := fun w => fderiv ℝ f w v) (continuousAt_fderiv_apply (hf _ (hjmem z hz)) v)
          (hjc z hz)
      have c2 : ∀ f : ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ 1 f Ω → ∀ v,
          ContinuousOn (fun z => fderiv ℝ f (mid G (j z)) v) (Icc (-δ) δ ×ˢ Icc (-δ) δ) :=
        fun f hf v => ((hf.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).comp hmidc
          hmidΩ).clm_apply continuousOn_const
      have f1 := c1 F fun w hw => (hδ' w hw).2.2.2.2.2.1
      have g1 := c1 G fun w hw => (hδ' w hw).2.2.2.2.2.2
      exact continuousOn_const.mul ((((f1 _).sub ((c2 _ hφc _).mul (g1 _))).add
        ((c2 _ hψc _).mul ((f1 _).sub ((c2 _ hφc _).mul (g1 _))))).add
        (((c2 _ hφc _).mul (c2 _ hψc _)).mul (g1 _)))
    · -- the signs at the two ends
      intro μ hμ hμq
      have key : ∀ s, |s| = δ → |κ⁻¹ * R (s, μ) - s| ≤ δ / 2 := by
        intro s hs
        have hz : (s, μ) ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ := ⟨abs_le.1 hs.le, hμ⟩
        obtain ⟨-, -, -, k1, ⟨b1, b2, b3⟩, -⟩ := hδ' _ (hjmem _ hz)
        have k2 : j (s, μ) - w₀ = (s, h (s, μ), μ) := by simp [hj, hw₀]
        have k3 : fderiv ℝ (d1 F) w₀ (j (s, μ) - w₀) = s * κ + h (s, μ) * κη + μ * κμ := by
          rw [k2, form_apply]; rfl
        have k4 : ‖j (s, μ) - w₀‖ ≤ δ := by
          have := hjmem _ hz
          rwa [mem_closedBall, dist_eq_norm] at this
        rw [k3, H.FX, sub_zero, Real.norm_eq_abs] at k1
        obtain ⟨⟨-, p1, p2⟩, ⟨-, p3, p4⟩, -⟩ := hb _ (hmidΩ _ hz)
        have k5 := rhs_sub_le (FX := d1 F (j (s, μ))) n1' b1 b2 b3 p1 p2 p3 p4
        have k6 := hh1 (s, μ) (mem_box _ hz).1 (mem_box _ hz).2
        have m1 : |h (s, μ) * κη| ≤ |κη| * ε n := by rw [abs_mul, mul_comm]; gcongr
        have m2 : |μ * κμ| ≤ |κ| / 8 * δ := by
          rw [abs_mul]
          calc |μ| * |κμ| ≤ q * δ * |κμ| := by gcongr
            _ = |κμ| * q * δ := by ring
            _ ≤ _ := by gcongr
        have m3 : |κ| / 8 * ‖j (s, μ) - w₀‖ ≤ |κ| / 8 * δ := by gcongr
        have k7 : |R (s, μ) - s * κ| ≤ |κ| * (δ / 2) := by
          have e : R (s, μ) - s * κ = ((R (s, μ) - d1 F (j (s, μ))) +
              (d1 F (j (s, μ)) - (s * κ + h (s, μ) * κη + μ * κμ))) +
                (h (s, μ) * κη + μ * κμ) := by ring
          rw [e]
          refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k5 k1))
            (abs_add_le _ _)).trans ?_)
          linarith
        have e : κ⁻¹ * R (s, μ) - s = κ⁻¹ * (R (s, μ) - s * κ) := by
          have : κ ≠ 0 := H.FXX
          field_simp
        rw [e, abs_mul, abs_inv, inv_mul_le_iff₀ hκ0]
        exact k7
      have k1 := abs_le.1 (key (-δ) (by rw [abs_neg, abs_of_pos hδ]))
      have k2 := abs_le.1 (key δ (abs_of_pos hδ))
      exact ⟨by linarith [k1.2], by linarith [k2.1]⟩
  -- the conclusion
  obtain ⟨s, hs, μ, hμ, he, ht⟩ := hcore
  have hz : (s, μ) ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ := ⟨hs, hμ⟩
  have he : E (s, μ) = 0 := (mul_eq_zero.1 he).resolve_left (inv_ne_zero H.Fmu)
  have ht : R (s, μ) = 0 := (mul_eq_zero.1 ht).resolve_left (inv_ne_zero H.FXX)
  have hne := (hb _ (hmidΩ _ hz)).2.2
  refine ⟨j (s, μ), (hδ' _ (hjmem _ hz)).1, sub_eq_zero.1 he,
    hh2 (s, μ) (mem_box _ hz).1 (mem_box _ hz).2, ⟨?_, ?_, ?_, ?_, hne⟩, ?_⟩
  · exact (hδ' _ (hjmem _ hz)).2.2.2.2.2.1.differentiableAt (by norm_num)
  · exact (hδ' _ (hjmem _ hz)).2.2.2.2.2.2.differentiableAt (by norm_num)
  · exact (hφc.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds (hmidΩ _ hz))
  · exact (hψc.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds (hmidΩ _ hz))
  have := trace_retMat (FX := d1 F (j (s, μ))) (FY := d2 F (j (s, μ))) (GX := d1 G (j (s, μ)))
    (GY := d2 G (j (s, μ))) (φY := d2 (φ n) (mid G (j (s, μ))))
    (ψX := d1 (ψ n) (mid G (j (s, μ)))) (ψY := d2 (ψ n) (mid G (j (s, μ)))) hne
  exact (mul_eq_zero.1 (this.trans ht)).resolve_left hne

/-- The hypotheses `Cross` are satisfied by an example: `F = (X-1)² + μ`, `G = X`,
`φ_n = 2^{-n} X`, `ψ_n = 2^{-n} Y`. -/
theorem cross_consistent : Cross (fun w => (w.1 - 1) ^ 2 + w.2.2) (fun w => w.1)
    (fun n w => (1 / 2) ^ n * w.1) (fun n w => (1 / 2) ^ n * w.2.1) 1 1 := by
  have dF : ∀ w v : ℝ × ℝ × ℝ, fderiv ℝ (fun w : ℝ × ℝ × ℝ => (w.1 - 1) ^ 2 + w.2.2) w v =
      2 * (w.1 - 1) * v.1 + v.2.2 := by
    intro w v
    have h1 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.1 - 1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) w :=
      hasFDerivAt_fst.sub_const 1
    have h2 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) w := hasFDerivAt_snd.snd
    have h3 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => (w.1 - 1) ^ 2 + w.2.2) _ w := (h1.pow 2).add h2
    rw [h3.fderiv]
    simp
  have d1F : d1 (fun w : ℝ × ℝ × ℝ => (w.1 - 1) ^ 2 + w.2.2) = fun w => 2 * (w.1 - 1) := by
    ext w; simp [d1, dF]
  have dφ : ∀ (n : ℕ) (w v : ℝ × ℝ × ℝ), fderiv ℝ (fun w : ℝ × ℝ × ℝ => (1 / 2 : ℝ) ^ n * w.1) w v =
      (1 / 2) ^ n * v.1 := by
    intro n w v
    rw [(HasFDerivAt.const_mul (hasFDerivAt_fst (𝕜 := ℝ) (p := w)) ((1 / 2 : ℝ) ^ n)).fderiv]
    simp
  have dψ : ∀ (n : ℕ) (w v : ℝ × ℝ × ℝ),
      fderiv ℝ (fun w : ℝ × ℝ × ℝ => (1 / 2 : ℝ) ^ n * w.2.1) w v = (1 / 2) ^ n * v.2.1 := by
    intro n w v
    have h2 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) w := hasFDerivAt_snd.fst
    rw [(h2.const_mul ((1 / 2 : ℝ) ^ n)).fderiv]
    simp
  refine ⟨by fun_prop, by fun_prop, by simp, rfl, by simp [d1F], ?_, by simp [d3, dF],
    ball 0 2, isOpen_ball, ?_, fun n => 2 * (1 / 2) ^ n, ?_,
    fun n => ⟨by fun_prop, by fun_prop, ?_⟩⟩
  · rw [d1F]
    have h1 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => 2 * (w.1 - 1))
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (1, 0, 0) :=
      (hasFDerivAt_fst.sub_const 1).const_mul 2
    simp [d1, h1.fderiv]
  · rw [mem_ball_zero_iff, norm3]; norm_num
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2
  · rintro ⟨x, y, z⟩ hw
    rw [mem_ball_zero_iff, norm3, max_lt_iff, max_lt_iff] at hw
    have p : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have q : |((1 : ℝ) / 2) ^ n| = (1 / 2) ^ n := abs_of_pos p
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only; rw [abs_mul, q]; nlinarith [hw.1]
    · simp only [d1, dφ, mul_one, q]; linarith
    · simp only [d2, dφ, mul_zero, abs_zero]; positivity
    · simp only [d3, dφ, mul_zero, abs_zero]; positivity
    · simp only; rw [abs_mul, q]; nlinarith [hw.2.1]
    · simp only [d1, dψ, mul_zero, abs_zero]; positivity
    · simp only [d2, dψ, mul_one, q]; linarith
    · simp only [d3, dψ, mul_zero, abs_zero]; positivity
    · simp only [d1, dφ, mul_one]; exact p.ne'

/-! ### From the zero of the trace to a sink -/

/-- **`L` is the derivative of the return map.** Let `R` be a map of the plane with a fixed point
`(X, η)`, such that near this point `(x', η') = R(x, h)` satisfies the cross form
`F(x, h, μ) = φ(x', G(x, h, μ), μ)`, `η' = ψ(x', G(x, h, μ), μ)`. Then the matrix of `DR` is `L`. -/
theorem return_deriv {F G φ ψ : ℝ × ℝ × ℝ → ℝ} {w : ℝ × ℝ × ℝ} (hs : Smooth F G φ ψ w)
    {R : ℝ × ℝ → ℝ × ℝ} (hR : DifferentiableAt ℝ R (w.1, w.2.1))
    (hfix : R (w.1, w.2.1) = (w.1, w.2.1))
    (h1 : ∀ᶠ z in 𝓝 (w.1, w.2.1), F (z.1, z.2, w.2.2) = φ ((R z).1, G (z.1, z.2, w.2.2), w.2.2))
    (h2 : ∀ᶠ z in 𝓝 (w.1, w.2.1), (R z).2 = ψ ((R z).1, G (z.1, z.2, w.2.2), w.2.2))
    (v : ℝ × ℝ) : ![(fderiv ℝ R (w.1, w.2.1) v).1, (fderiv ℝ R (w.1, w.2.1) v).2] =
      (Lmat F G φ ψ w).mulVec ![v.1, v.2] := by
  obtain ⟨X, η, μ⟩ := w
  simp only at hR hfix h1 h2 ⊢
  set D := fderiv ℝ R (X, η) with hD
  have dR : HasFDerivAt R D (X, η) := hR.hasFDerivAt
  have di : HasFDerivAt (fun z : ℝ × ℝ => (z.1, z.2, μ)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) (X, η) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const μ _))
  have dF := HasFDerivAt.comp (X, η) (f := fun z : ℝ × ℝ => (z.1, z.2, μ)) hs.diffF.hasFDerivAt di
  have dG := HasFDerivAt.comp (X, η) (f := fun z : ℝ × ℝ => (z.1, z.2, μ)) hs.diffG.hasFDerivAt di
  have dm := dR.fst.prodMk (dG.prodMk (hasFDerivAt_const μ (X, η)))
  have em : (((R (X, η)).1, G (X, η, μ), μ) : ℝ × ℝ × ℝ) = mid G (X, η, μ) := by rw [hfix]; rfl
  have hφ' := hs.diffφ.hasFDerivAt
  have hψ' := hs.diffψ.hasFDerivAt
  rw [← em] at hφ' hψ'
  have dφ := HasFDerivAt.comp (X, η)
    (f := fun z : ℝ × ℝ => ((R z).1, G (z.1, z.2, μ), μ)) hφ' dm
  have dψ := HasFDerivAt.comp (X, η)
    (f := fun z : ℝ × ℝ => ((R z).1, G (z.1, z.2, μ), μ)) hψ' dm
  have k1 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v) (dF.unique (dφ.congr_of_eventuallyEq h1))
  have k2 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v) (dR.snd.unique (dψ.congr_of_eventuallyEq h2))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply] at k1 k2
  rw [form_apply (fderiv ℝ F _), form_apply (fderiv ℝ φ _), form_apply (fderiv ℝ G _)] at k1
  rw [form_apply (fderiv ℝ ψ _), form_apply (fderiv ℝ G _)] at k2
  refine (retMat_iff hs.ne v.1 v.2 (D v).1 (D v).2).1 ⟨?_, ?_⟩
  · simp only [d1, d2]
    rw [← em]
    linarith
  · simp only [d1, d2]
    rw [← em]
    linarith

/-- The situation of Lemma `le:renorm` after Step 3, for a family `f_μ` of maps of the plane. The
coordinates `(ξ, η)` of Step 1 are given by the maps `χ_μ` from the coordinates to the plane; `q⁻`
is the point `χ_0(X_*, 0)`. The map `R n μ` is `f_μ^{n+N}` in these coordinates, near `q⁻`. -/
structure Passage (f χ : ℝ → ℝ × ℝ → ℝ × ℝ) (N : ℕ) (R : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ)
    (F G : ℝ × ℝ × ℝ → ℝ) (φ ψ : ℕ → ℝ × ℝ × ℝ → ℝ) (Xs Ys : ℝ) : Prop where
  /-- Steps 2 and 3. -/
  cross : Cross F G φ ψ Xs Ys
  /-- Statements on the points `w = (X, η, μ)` close to `(X_*, 0, 0)` that satisfy the two
  equations of Step 4, for `n` large. -/
  near : ∃ W ∈ 𝓝 (Xs, (0 : ℝ), (0 : ℝ)), ∀ᶠ n in atTop, ∀ w ∈ W, F w = φ n (mid G w) →
    w.2.1 = ψ n (mid G w) →
    -- "A point `(X, η)` close to `q⁻` is a fixed point of `f_μ^{n+N}` ... if and only if"
    R n w.2.2 (w.1, w.2.1) = (w.1, w.2.1) ∧
    -- `R n μ` is the map `f_μ^{n+N}` in the coordinates, and it is differentiable
    (∀ᶠ z in 𝓝 (w.1, w.2.1), (f w.2.2)^[n + N] (χ w.2.2 z) = χ w.2.2 (R n w.2.2 z)) ∧
    DifferentiableAt ℝ (R n w.2.2) (w.1, w.2.1) ∧
    -- Step 2: `ξ₀ = φ_n(ξ_n, η₀, μ)`, `η_n = ψ_n(ξ_n, η₀, μ)` for the last `n` steps
    (∀ᶠ z in 𝓝 (w.1, w.2.1), F (z.1, z.2, w.2.2) =
      φ n ((R n w.2.2 z).1, G (z.1, z.2, w.2.2), w.2.2)) ∧
    (∀ᶠ z in 𝓝 (w.1, w.2.1), (R n w.2.2 z).2 =
      ψ n ((R n w.2.2 z).1, G (z.1, z.2, w.2.2), w.2.2)) ∧
    -- Step 1: `χ_μ` is a change of coordinates
    (∃ D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, HasFDerivAt (χ w.2.2) (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) (w.1, w.2.1)) ∧
    -- Step 6: "By (F1) we have `0 < det L ≤ (3.4e-7)^{2(n+N)} < 1`"
    (0 < (Lmat F G (φ n) (ψ n) w).det ∧ (Lmat F G (φ n) (ψ n) w).det < 1) ∧
    -- the iterates are smooth, because `P(𝒯) ⊂ int 𝒯`
    ∀ k, DifferentiableAt ℝ (f w.2.2)^[k] (χ w.2.2 (w.1, w.2.1))
  /-- The coordinates depend continuously on `(μ, ξ, η)`. -/
  cont_chart : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => χ z.1 z.2) (0, (Xs, 0))
  /-- The iterates of `f_μ` depend continuously on `μ` and on the point, near `q⁻`. -/
  cont_iter : ∀ k, ContinuousAt (fun z : ℝ × (ℝ × ℝ) => (f z.1)^[k] z.2) (0, χ 0 (Xs, 0))
  /-- "If their periods were bounded for infinitely many `n`, then `q⁻` would be periodic. But its
  orbit converges to `p` and is not constant." -/
  not_periodic : ∀ k, 0 < k → (f 0)^[k] (χ 0 (Xs, 0)) ≠ χ 0 (Xs, 0)

/-- **Lemma `le:renorm`, Step 6.** Arbitrarily close to `μ = 0` and to `q⁻` there are sinks of `f_μ`
whose period is larger than a given number `k₀`. -/
theorem Passage.sinks {f χ : ℝ → ℝ × ℝ → ℝ × ℝ} {N : ℕ} {R : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ}
    (H : Passage f χ N R F G φ ψ Xs Ys) {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) {V : Set (ℝ × ℝ)}
    (hV : V ∈ 𝓝 (χ 0 (Xs, 0))) (k₀ : ℕ) :
    ∃ μ ∈ U, ∃ x ∈ V, ∃ k, k₀ < k ∧ Sinks.IsSink (f μ) k x := by
  obtain ⟨W, hW, hnear⟩ := H.near
  -- the points close to `q⁻` have no small period
  have h1 : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, χ 0 (Xs, 0)),
      ∀ k ∈ Finset.Icc 1 k₀, (f z.1)^[k] z.2 ≠ z.2 := by
    rw [eventually_all_finset]
    intro k hk
    exact Sinks.eventually_ne_of_ne (H.cont_iter k) continuousAt_snd
      (H.not_periodic k (Finset.mem_Icc.1 hk).1)
  have h2 : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, χ 0 (Xs, 0)), z.1 ∈ U ∧ z.2 ∈ V :=
    prod_mem_nhds hU hV
  have hc : ContinuousAt (fun w : ℝ × ℝ × ℝ => (w.2.2, χ w.2.2 (w.1, w.2.1))) (Xs, 0, 0) := by
    refine ContinuousAt.prodMk (by fun_prop) ?_
    exact ContinuousAt.comp (f := fun w : ℝ × ℝ × ℝ => (w.2.2, (w.1, w.2.1)))
      (g := fun z : ℝ × (ℝ × ℝ) => χ z.1 z.2) H.cont_chart (by fun_prop)
  have h3 := exists_trace_zero H.cross (inter_mem hW (hc.eventually (h1.and h2)))
  obtain ⟨n, ⟨w, hw, e1, e2, hs, ht⟩, hn, hn0⟩ :=
    (h3.and (hnear.and (eventually_gt_atTop 0))).exists
  obtain ⟨r1, r2, r3, r4, r5, ⟨D, hD⟩, ⟨r6, r7⟩, r8⟩ := hn w hw.1 e1 e2
  obtain ⟨p1, p2, p3⟩ := hw.2
  set μ := w.2.2 with hμ
  set x := (w.1, w.2.1) with hx
  set A := fderiv ℝ (f μ)^[n + N] (χ μ x) with hA
  set L := fderiv ℝ (R n μ) x with hL
  -- `f_μ^{n+N}` fixes the point
  have hfix : (f μ)^[n + N] (χ μ x) = χ μ x := by rw [r2.self_of_nhds, r1]
  -- `L² = -det L`
  have hLL : ∀ v, L (L v) = -(Lmat F G (φ n) (ψ n) w).det • v := by
    intro v
    have k1 := return_deriv hs r3 r1 r4 r5 v
    have k2 := return_deriv hs r3 r1 r4 r5 (L v)
    rw [← hx, ← hL] at k1 k2
    rw [k1, Matrix.mulVec_mulVec, sq_eq ht, Matrix.smul_mulVec, Matrix.one_mulVec] at k2
    have k3 := congrFun k2 0
    have k4 := congrFun k2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply] at k3 k4
    exact Prod.ext k3 k4
  -- the derivatives of `f_μ^{n+N}` and `R` are conjugate
  have hconj : ∀ v, A (D v) = D (L v) := by
    intro v
    have k1 : HasFDerivAt (fun z => (f μ)^[n + N] (χ μ z)) (A.comp (D : ℝ × ℝ →L[ℝ] ℝ × ℝ)) x :=
      HasFDerivAt.comp x (r8 (n + N)).hasFDerivAt hD
    have hD' : HasFDerivAt (χ μ) (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) (R n μ x) := by rw [r1]; exact hD
    have k2 : HasFDerivAt (fun z => χ μ (R n μ z)) ((D : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp L) x :=
      HasFDerivAt.comp x hD' r3.hasFDerivAt
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A v) (k1.unique (k2.congr_of_eventuallyEq r2))
  have hAA : A ^ 2 = -(Lmat F G (φ n) (ψ n) w).det • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := D.surjective v
    rw [pow_two]
    change A (A (D u)) = -(Lmat F G (φ n) (ψ n) w).det • D u
    rw [hconj, hconj, hLL, map_smul]
  have hnorm : ‖A ^ 2‖ < 1 := by
    rw [hAA, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos r6, ContinuousLinearMap.norm_id,
      mul_one]
    exact r7
  have hs1 := Sinks.IsSink.of_iterate (f := f μ) (x := χ μ x) (n := n + N) (by omega) hfix
    r8 ⟨2, hnorm⟩
  refine ⟨μ, p2, χ μ x, p3, _, ?_, hs1⟩
  -- the period is larger than `k₀`
  by_contra hle
  exact p1 _ (Finset.mem_Icc.2 ⟨hs1.pos, not_lt.1 hle⟩) (iterate_minimalPeriod)

/-- **Lemma `le:renorm`.** "Let `f_μ = P²_{c_*+μ}`." "Every neighbourhood of `c_*` contains, for
every `k₀`, a parameter `c` for which `P_c` has a sink [...] of period larger than `k₀`." The sink
has a point in a given neighbourhood `V` of `q⁻`, so it is in `𝒯`. The conclusion is the
hypothesis `Sinks.Family.renorm`. -/
theorem Passage.renorm {P χ : ℝ → ℝ × ℝ → ℝ × ℝ} {cs : ℝ} {N : ℕ}
    {R : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ} (H : Passage (fun μ => (P (cs + μ))^[2]) χ N R F G φ ψ Xs Ys)
    (hd : ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, χ 0 (Xs, 0)),
      ∀ k, DifferentiableAt ℝ (P (cs + z.1))^[k] z.2)
    {U : Set ℝ} (hU : U ∈ 𝓝 cs) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 (χ 0 (Xs, 0))) (k₀ : ℕ) :
    ∃ c ∈ U, ∃ n, k₀ < n ∧ ∃ q ∈ V, Sinks.IsSink (P c) n q := by
  obtain ⟨U₁, hU₁, V₁, hV₁, hsub⟩ := mem_nhds_prod_iff.1 hd
  have hU₂ : (fun μ => cs + μ) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    have hc : ContinuousAt (fun μ : ℝ => cs + μ) 0 := by fun_prop
    exact hc.preimage_mem_nhds (by simpa using hU)
  obtain ⟨μ, hμ, x, hx, k, hk, hs⟩ := H.sinks (inter_mem hU₁ hU₂) (inter_mem hV₁ hV) k₀
  have hdx : ∀ k, DifferentiableAt ℝ (P (cs + μ))^[k] x := hsub (Set.mk_mem_prod hμ.1 hx.1)
  obtain ⟨h1, h2⟩ := hs.of_sq hdx
  exact ⟨cs + μ, hμ.2, _, hk.trans_le h2, x, hx.2, h1⟩

end RosslerNewhouse.Renorm
