/-
# Article F — `thm:aux`: one auxiliary species
-/
import KineticRepresentations.F_Det

open MvPolynomial Finset
open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KineticRepresentations

variable {m n : ℕ}

lemma KinAt.rename_inl {k : ℕ} {i : Fin m} {p : MvPolynomial (Fin m) ℝ} (hp : KinAt i p) :
    KinAt (Sum.inl i : Fin m ⊕ Fin k) (rename Sum.inl p) := by
  classical
  intro α hα
  by_cases h : ∃ u, Finsupp.mapDomain Sum.inl u = α
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain _ Sum.inl_injective]
    apply hp
    rwa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hα
  · rw [coeff_rename_eq_zero]
    intro u hu; exact absurd ⟨u, hu⟩ h

lemma hasDerivAt_g (D : PolyData m n) {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {t : ℝ}
    (h : HasDerivAt x x' t) : HasDerivAt (fun s => D.g (x s)) (D.G *ᵥ x') t := by
  have hL := (LinearMap.toContinuousLinearMap D.G.mulVecLin).hasFDerivAt (x := x t)
  have := hL.comp_hasDerivAt t h
  simpa [PolyData.g, Function.comp_def] using this.const_add D.b

lemma continuous_g (D : PolyData m n) : Continuous D.g := by
  unfold PolyData.g
  exact continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id)

section Aux
variable (D : PolyData m n) (θ : ℝ) (Wt : Fin m → MvPolynomial (Fin m) ℝ)

/-- The species `z`. -/
noncomputable abbrev zvar : MvPolynomial (Fin m ⊕ Fin 1) ℝ := X (Sum.inr 0)

/-- `ẏ = (z/θ) V(y)`, `V = K W̃`. -/
noncomputable def auxW : Fin m → MvPolynomial (Fin m ⊕ Fin 1) ℝ :=
  fun i => C (1 / θ) * zvar * rename Sum.inl (KW D id Wt i)

/-- `ż = −(z³/θ²) ∇χ · V`. -/
noncomputable def auxU : Fin 1 → MvPolynomial (Fin m ⊕ Fin 1) ℝ :=
  fun _ => -(C (1 / θ ^ 2) * zvar ^ 3 *
    rename Sum.inl (∑ i, pderiv i (chipoly D (id : Fin m → Fin m)) * KW D id Wt i))

/-- `z(0) = θ / χ(y(0))`. -/
noncomputable def auxφ (x : Fin n → ℝ) : Fin 1 → ℝ := fun _ => θ / D.chival (D.g x)

lemma chival_g_continuous : Continuous fun x => D.chival (D.g x) := by
  have h : (fun x => D.chival (D.g x)) = fun x => eval (D.g x) (chipoly D (id : Fin m → Fin m)) := by
    funext x; rw [eval_chipoly]; rfl
  rw [h]
  exact (contDiff_eval _).continuous.comp (continuous_g D)

/-- `thm:aux`. Let `P` be simple (`rank G = n`), `W̃` kinetic with `W̃(g(x)) = G F(x)` for all `x`
(as given by `lem:local`), and `θ > 0`. The system `ẏ = (z/θ) K(y) W̃(y)`, `ż = −(z³/θ²) ∇χ(y)·K(y)W̃(y)`,
`z(0) = θ/χ(y(0))` is a conservative kinetic lift of `F` with one auxiliary species and an admissible
initialization; along the lift `y = g(x)` and `z = θ/χ(g(x))`, with the same time variable. -/
theorem aux_lift (hrank : Submodule.span ℝ (Set.range fun i => D.G i) = ⊤) (hsimple : SimplePolytope D)
    (hθ : 0 < θ) (F : Fin n → MvPolynomial (Fin n) ℝ) (hkin : Kinetic id Wt)
    (hWt : ∀ x, evalV Wt (D.g x) = D.G *ᵥ evalF F x) :
    IsLift D F 1 (auxW D θ Wt) (auxU D θ Wt) (auxφ D θ) ∧ Admissible D (auxφ D θ) := by
  classical
  have hχpos : ∀ x ∈ D.P, 0 < D.chival (D.g x) := (D.chival_pos_iff_simple hrank).mpr hsimple
  have hKkin := KW_kinetic D (id : Fin m → Fin m) Wt hkin
  -- values of `V = K W̃` on `Y`
  have hV : ∀ x, evalV (KW D id Wt) (D.g x) = D.chival (D.g x) • (D.G *ᵥ evalF F x) := by
    intro x
    rw [eval_KW, hWt, Matrix.mulVec_mulVec, D.Kmat_mul_G, Matrix.smul_mulVec]
    rfl
  have hevW : ∀ (y : Fin m → ℝ) (zz : Fin 1 → ℝ),
      evalV (auxW D θ Wt) (Sum.elim y zz) = (zz 0 / θ) • evalV (KW D id Wt) y := by
    intro y zz; ext i
    simp [auxW, evalV, eval_rename, Function.comp_def, div_eq_inv_mul, mul_comm, mul_left_comm]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- (K) for `W`
    rw [kinetic_iff_kinAt]
    intro i
    have h1 : KinAt (Sum.inl i : Fin m ⊕ Fin 1) (rename Sum.inl (KW D id Wt i)) :=
      KinAt.rename_inl (((kinetic_iff_kinAt _ _).mp hKkin.1) i)
    exact KinAt.nonneg_mul ((NonnegCoeffs.C (by positivity)).mul (NonnegCoeffs.X _)) h1
  · -- (K) for `U`
    rw [kinetic_iff_kinAt]
    intro r
    fin_cases r
    have : auxU D θ Wt 0 = zvar * (-(C (1 / θ ^ 2) * zvar ^ 2 *
        rename Sum.inl (∑ i, pderiv i (chipoly D (id : Fin m → Fin m)) * KW D id Wt i))) := by
      simp only [auxU]; ring
    simp only [Fin.zero_eta, Fin.isValue]
    rw [this]
    exact KinAt.X_mul _ _
  · -- (C)
    intro ζ
    have : ζ = Sum.elim (ζ ∘ Sum.inl) (ζ ∘ Sum.inr) := by ext (j | r) <;> rfl
    rw [this, hevW]
    exact D.V.smul_mem _ (hKkin.2 _)
  · intro x hx r; exact (div_pos hθ (hχpos x hx)).le
  · -- (E)
    intro x₀ hx₀
    obtain ⟨ε, hε, x, hx0, hx⟩ := exists_local_solution F x₀
    have hxc : ContinuousAt (fun s => D.chival (D.g (x s))) 0 :=
      (chival_g_continuous D).continuousAt.comp (hx 0 ⟨by linarith, hε⟩).continuousAt
    have hev : ∀ᶠ s in nhds (0 : ℝ), 0 < D.chival (D.g (x s)) := by
      apply hxc.eventually (lt_mem_nhds _)
      simpa [hx0] using hχpos x₀ hx₀
    obtain ⟨ε', hε', hball⟩ := Metric.eventually_nhds_iff.mp hev
    set ε'' := min ε ε' with hε''
    have hε''pos : 0 < ε'' := lt_min hε hε'
    refine ⟨ε'', hε''pos, x, fun s => auxφ D θ (x s), hx0, by simp only [hx0], fun t ht => ?_⟩
    have htε : t ∈ Set.Ioo (-ε) ε := ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hxt := hx t htε
    have hχt : 0 < D.chival (D.g (x t)) := hball (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_right ε ε'])
    have hgx := hasDerivAt_g D hxt
    refine ⟨hxt.hasDerivWithinAt, ?_, ?_⟩
    · -- `ẏ = (z/θ) V`
      rw [hevW, hV]
      simp only [auxφ]
      rw [smul_smul, show θ / D.chival (D.g (x t)) / θ * D.chival (D.g (x t)) = 1 by
        field_simp, one_smul]
      exact hgx.hasDerivWithinAt
    · -- `ż = −(z³/θ²) ∇χ · V`
      have hχd := hasDerivAt_eval_comp (chipoly D (id : Fin m → Fin m)) hgx
      have hχd' : HasDerivAt (fun s => D.chival (D.g (x s)))
          (∑ i, eval (D.g (x t)) (pderiv i (chipoly D (id : Fin m → Fin m))) * (D.G *ᵥ evalF F (x t)) i) t := by
        convert hχd using 1
        funext s; rw [eval_chipoly]; rfl
      have hz := (hχd'.inv hχt.ne').const_mul θ
      apply HasDerivAt.hasDerivWithinAt
      rw [hasDerivAt_pi]
      intro r
      fin_cases r
      simp only [Fin.zero_eta, Fin.isValue, auxφ]
      convert hz using 1
      · funext s; simp [div_eq_mul_inv]
      · simp only [evalV, auxU, map_neg, map_mul, eval_C, map_pow, eval_X, eval_rename, Sum.elim_inr,
          Function.comp_def, Sum.elim_inl, map_sum]
        have hVi : ∀ i, eval (D.g (x t)) (KW D id Wt i) = D.chival (D.g (x t)) * (D.G *ᵥ evalF F (x t)) i := by
          intro i; have := congrFun (hV (x t)) i; simpa [evalV] using this
        simp only [hVi]
        set S := ∑ i, eval (D.g (x t)) (pderiv i (chipoly D (id : Fin m → Fin m))) *
          (D.G *ᵥ evalF F (x t)) i with hS
        have : ∑ i, eval (D.g (x t)) (pderiv i (chipoly D (id : Fin m → Fin m))) *
            (D.chival (D.g (x t)) * (D.G *ᵥ evalF F (x t)) i) = D.chival (D.g (x t)) * S := by
          rw [hS, mul_sum]; exact sum_congr rfl fun i _ => by ring
        rw [this]
        simp only [auxφ]
        field_simp
  · -- admissibility
    refine ⟨fun x hx r => div_pos hθ (hχpos x hx), fun x₀ hx₀ => ?_⟩
    have hc : ContinuousAt (fun x => θ / D.chival (D.g x)) x₀ :=
      continuousAt_const.div (chival_g_continuous D).continuousAt (hχpos x₀ hx₀).ne'
    have hev : ∀ᶠ x in nhds x₀, |θ / D.chival (D.g x)| < |θ / D.chival (D.g x₀)| + 1 :=
      (continuous_abs.continuousAt.comp hc).eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨|θ / D.chival (D.g x₀)| + 1, δ, hδ, fun x _ hd r => (hball hd).le⟩

end Aux

end KineticRepresentations

#print axioms KineticRepresentations.aux_lift
