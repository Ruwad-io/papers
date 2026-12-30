import Mathlib

/-!
# A simple loop of curvature at most `K` bounds a region that contains a disc of radius `1/K`

This file proves Lemma A.1 of Appendix A (label `le:loop`): let `γ` be a simple closed plane curve
that is `C²` up to its ends, except for a corner of arbitrary angle at one point. If its curvature
is at most `K`, the closed region `R` bounded by `γ` contains a disc of radius `1/K`.

The plane is `ℂ`, and `γ` is parametrised by arc length on `[0, L]`, with the corner at
`γ(0) = γ(L)`. The Jordan curve theorem is not in Mathlib. The region is therefore a set `R` with
the properties that this theorem gives: `R` is compact, its boundary is the curve, and its
complement is connected. Nothing else is assumed.

The proof is the one of the paper. The topological part of step (4) is replaced by an argument
with the integral of `dζ / (ζ - z)` along an arc and its chord, and the three common points of two
circles are replaced by their radical axis.
-/

open Set Filter Topology Complex Metric

namespace HenonNewhouse.Loop

/-- The unit tangent vector `e^{iθ(t)}`. -/
noncomputable def tang (θ : ℝ → ℝ) (t : ℝ) : ℂ := cexp (θ t * I)

/-- The point at the signed distance `r` from `γ(t)` on the normal (positive to the left). -/
noncomputable def cen (γ : ℝ → ℂ) (θ : ℝ → ℝ) (t r : ℝ) : ℂ := γ t + r * (I * tang θ t)

/-- A plane curve parametrised by arc length, with tangent angle `θ`, of curvature at most `K`. -/
structure IsCurve (γ : ℝ → ℂ) (θ : ℝ → ℝ) (K : ℝ) : Prop where
  /-- The bound of the curvature is positive. -/
  K_pos : 0 < K
  /-- The tangent vector is `e^{iθ}`. -/
  der : ∀ t, HasDerivAt γ (tang θ t) t
  /-- The tangent turns by at most `K` per unit of length. -/
  lip : ∀ s t, |θ s - θ t| ≤ K * |s - t|

variable {γ : ℝ → ℂ} {θ : ℝ → ℝ} {K L : ℝ}

lemma norm_tang (t : ℝ) : ‖tang θ t‖ = 1 := norm_exp_ofReal_mul_I _

lemma tang_ne (t : ℝ) : tang θ t ≠ 0 := exp_ne_zero _

lemma tang_mul_conj (s t : ℝ) : tang θ s * (starRingEnd ℂ) (tang θ t) =
    cexp ((θ s - θ t : ℝ) * I) := by
  unfold tang
  rw [← exp_conj, ← exp_add]
  congr 1
  simp
  ring

/-- The displacement `γ(s) - γ(t)` in the frame of the tangent at `t`. -/
noncomputable def disp (γ : ℝ → ℂ) (θ : ℝ → ℝ) (t s : ℝ) : ℂ :=
  (γ s - γ t) * (starRingEnd ℂ) (tang θ t)

lemma hasDerivAt_disp (h : IsCurve γ θ K) (t s : ℝ) :
    HasDerivAt (disp γ θ t) (cexp ((θ s - θ t : ℝ) * I)) s := by
  have := ((h.der s).sub_const (γ t)).mul_const ((starRingEnd ℂ) (tang θ t))
  rwa [tang_mul_conj] at this

lemma arc_fwd (h : IsCurve γ θ K) {t s : ℝ} (hts : t ≤ s) (hs : K * (s - t) ≤ Real.pi / 2) :
    Real.sin (K * (s - t)) / K ≤ (disp γ θ t s).re ∧
      |(disp γ θ t s).im| ≤ (1 - Real.cos (K * (s - t))) / K := by
  have hK := h.K_pos
  have hpi := Real.pi_pos
  have hang : ∀ u ∈ Icc t s, |θ u - θ t| ≤ K * (u - t) ∧ K * (u - t) ≤ Real.pi / 2 := by
    intro u hu
    have h1 := h.lip u t
    rw [abs_of_nonneg (sub_nonneg.2 hu.1)] at h1
    exact ⟨h1, (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hK.le).trans hs⟩
  have hre : ∀ u, HasDerivAt (fun u => (disp γ θ t u).re) (Real.cos (θ u - θ t)) u := by
    intro u
    have := reCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_disp h t u)
    exact this.congr_deriv (exp_ofReal_mul_I_re _)
  have him : ∀ u, HasDerivAt (fun u => (disp γ θ t u).im) (Real.sin (θ u - θ t)) u := by
    intro u
    have := imCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_disp h t u)
    exact this.congr_deriv (exp_ofReal_mul_I_im _)
  have hlin : ∀ u, HasDerivAt (fun u => K * (u - t)) K u := fun u => by
    simpa using ((hasDerivAt_id u).sub_const t).const_mul K
  have hsin : ∀ u, HasDerivAt (fun u => Real.sin (K * (u - t)) / K) (Real.cos (K * (u - t))) u :=
    fun u => ((hlin u).sin.div_const K).congr_deriv (by field_simp)
  have hcos : ∀ u, HasDerivAt (fun u => (1 - Real.cos (K * (u - t))) / K)
      (Real.sin (K * (u - t))) u :=
    fun u => (((hlin u).cos.const_sub 1).div_const K).congr_deriv (by field_simp)
  have mono : ∀ (f f' : ℝ → ℝ), (∀ u, HasDerivAt f (f' u) u) → (∀ u ∈ Icc t s, 0 ≤ f' u) →
      f t ≤ f s := by
    intro f f' hf hf'
    have := monotoneOn_of_deriv_nonneg (convex_Icc t s)
      (fun u _ => (hf u).continuousAt.continuousWithinAt)
      (fun u _ => (hf u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hf u).deriv]; exact hf' u (interior_subset hu))
    exact this ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
  have h0 : disp γ θ t t = 0 := by simp [disp]
  refine ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩
  · have := mono _ _ (fun u => (hre u).sub (hsin u)) fun u hu => ?_
    · simpa [h0] using this
    · obtain ⟨h1, h2⟩ := hang u hu
      rw [← Real.cos_abs (θ u - θ t), sub_nonneg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1
  · have := mono _ _ (fun u => (him u).add (hcos u)) fun u hu => ?_
    · simp only [Pi.add_apply, h0, zero_im, sub_self, mul_zero, Real.cos_zero, zero_div,
        add_zero] at this
      linarith
    · obtain ⟨h1, h2⟩ := hang u hu
      have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -(θ u - θ t)) (y := K * (u - t))
        (by linarith [(abs_le.1 h1).2]) h2 (by linarith [(abs_le.1 h1).1])
      rw [Real.sin_neg] at h3
      linarith
  · have := mono _ _ (fun u => (hcos u).sub (him u)) fun u hu => ?_
    · simp only [Pi.sub_apply, h0, zero_im, sub_self, mul_zero, Real.cos_zero, zero_div,
        ] at this
      linarith
    · obtain ⟨h1, h2⟩ := hang u hu
      have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := θ u - θ t) (y := K * (u - t))
        (by linarith [(abs_le.1 h1).1]) h2 (by linarith [(abs_le.1 h1).2])
      linarith

/-- The same curve with the opposite orientation. -/
lemma IsCurve.reverse (h : IsCurve γ θ K) :
    IsCurve (fun u => γ (-u)) (fun u => θ (-u) + Real.pi) K where
  K_pos := h.K_pos
  der t := by
    have := (h.der (-t)).scomp t (hasDerivAt_neg t)
    refine this.congr_deriv ?_
    simp [tang, add_mul, exp_add]
  lip s t := by
    have := h.lip (-s) (-t)
    have e : |-s - -t| = |s - t| := by rw [← abs_neg]; congr 1; ring
    rw [e] at this
    simpa using this

lemma arc_ineq {K x y δ : ℝ} (hK : 0 < K) (h0 : 0 < δ) (h1 : K * δ ≤ Real.pi / 2)
    (hx : Real.sin (K * δ) / K ≤ x) (hy : |y| ≤ (1 - Real.cos (K * δ)) / K) :
    0 < x ∧ 2 * |y| / K ≤ x ^ 2 + y ^ 2 := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (K * δ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc : 0 ≤ Real.cos (K * δ) := Real.cos_nonneg_of_mem_Icc
    ⟨by have : 0 < K * δ := by positivity
        linarith, h1⟩
  have hx0 : 0 < Real.sin (K * δ) / K := by positivity
  refine ⟨hx0.trans_le hx, ?_⟩
  have h2 := Real.sin_sq_add_cos_sq (K * δ)
  have h3 : (Real.sin (K * δ) / K) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx0.le hx 2
  have h4 : Real.cos (K * δ) / K ≤ 1 / K - |y| := by
    have : (1 - Real.cos (K * δ)) / K = 1 / K - Real.cos (K * δ) / K := by ring
    linarith
  have h5 : (Real.cos (K * δ) / K) ^ 2 ≤ (1 / K - |y|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h4 2
  have h6 : (Real.sin (K * δ) / K) ^ 2 + (Real.cos (K * δ) / K) ^ 2 = (1 / K) ^ 2 := by
    rw [div_pow, div_pow, ← add_div, h2]; ring
  have h7 : 2 * |y| / K = 2 * (1 / K) * |y| := by ring
  rw [h7, ← sq_abs y]
  nlinarith

/-- **Step (1).** An arc of curvature at most `K` that starts at `γ(t)` and has length at most
`π/(2K)` never comes back above `γ(t)`, and stays outside the two open discs of radius `1/K`
tangent to the curve at `γ(t)`: in the frame of the tangent at `t`, `2 |y| / K ≤ x² + y²`. -/
lemma arc (h : IsCurve γ θ K) {t s : ℝ} (hne : s ≠ t) (hs : K * |s - t| ≤ Real.pi / 2) :
    (t < s → 0 < (disp γ θ t s).re) ∧ (s < t → (disp γ θ t s).re < 0) ∧
      2 * |(disp γ θ t s).im| / K ≤ (disp γ θ t s).re ^ 2 + (disp γ θ t s).im ^ 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : disp (fun u => γ (-u)) (fun u => θ (-u) + Real.pi) (-t) (-s) = -disp γ θ t s := by
      simp [disp, tang, add_mul, exp_add]
    have e : |s - t| = -s - -t := by rw [abs_of_neg (sub_neg.2 hlt)]; ring
    rw [e] at hs
    have h2 := arc_fwd h.reverse (t := -t) (s := -s) (by linarith) hs
    have h3 := arc_ineq h.K_pos (by linarith) hs h2.1 h2.2
    rw [h1] at h3
    simp only [neg_re, neg_im, abs_neg, neg_sq] at h3
    exact ⟨fun h => absurd h hlt.not_gt, fun _ => by linarith [h3.1], h3.2⟩
  · rw [abs_of_pos (sub_pos.2 hlt)] at hs
    have h2 := arc_fwd h hlt.le hs
    have h3 := arc_ineq h.K_pos (sub_pos.2 hlt) hs h2.1 h2.2
    exact ⟨fun _ => h3.1, fun h => absurd h (not_lt.2 hlt.le), h3.2⟩

lemma sq_dist_cen (s t r : ℝ) : ‖γ s - cen γ θ t r‖ ^ 2 =
    (disp γ θ t s).re ^ 2 + (disp γ θ t s).im ^ 2 - 2 * r * (disp γ θ t s).im + r ^ 2 := by
  have h1 : (γ s - cen γ θ t r) * (starRingEnd ℂ) (tang θ t) = disp γ θ t s - r * I := by
    have h2 : tang θ t * (starRingEnd ℂ) (tang θ t) = 1 := by
      rw [tang_mul_conj]; simp
    unfold cen disp
    linear_combination (-(r : ℂ) * I) * h2
  have h3 : ‖γ s - cen γ θ t r‖ = ‖disp γ θ t s - r * I‖ := by
    rw [← h1, norm_mul, RCLike.norm_conj, norm_tang, mul_one]
  rw [h3, ← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- Step (1), with a disc of radius `|r| < 1/K` tangent at `γ(t)`: a short arc that starts at
`γ(t)` meets the closed disc only at `γ(t)`. -/
lemma lt_dist_cen (h : IsCurve γ θ K) {t s r : ℝ} (hne : s ≠ t)
    (hs : K * |s - t| ≤ Real.pi / 2) (hr : |r| < 1 / K) : |r| < ‖γ s - cen γ θ t r‖ := by
  obtain ⟨h1, h1', h2⟩ := arc h hne hs
  have h1 : (disp γ θ t s).re ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (h1' h).ne
    · exact (h1 h).ne'
  have h3 := sq_dist_cen (γ := γ) (θ := θ) s t r
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [h3, sq_abs]
  set x := (disp γ θ t s).re
  set y := (disp γ θ t s).im
  have h4 : 2 * r * y ≤ 2 * |r| * |y| := by
    have := le_abs_self (r * y)
    rw [abs_mul] at this
    linarith
  have h5 : 2 * |y| / K = 2 * (1 / K) * |y| := by ring
  rw [h5] at h2
  have hx : 0 < x ^ 2 := by positivity
  rcases (abs_nonneg y).eq_or_lt with h6 | h6
  · rw [← h6] at h4
    have := sq_nonneg y
    nlinarith
  · have := mul_lt_mul_of_pos_right hr h6
    linarith

lemma norm_cen_sub (t r r' : ℝ) : ‖cen γ θ t r - cen γ θ t r'‖ = |r - r'| := by
  have : cen γ θ t r - cen γ θ t r' = ((r - r' : ℝ) : ℂ) * (I * tang θ t) := by
    unfold cen; push_cast; ring
  rw [this, norm_mul, norm_mul, norm_I, norm_tang, norm_real, Real.norm_eq_abs]
  ring

lemma cen_zero (t : ℝ) : cen γ θ t 0 = γ t := by simp [cen]

lemma norm_cen_sub_self (t r : ℝ) : ‖cen γ θ t r - γ t‖ = |r| := by
  have := norm_cen_sub (γ := γ) (θ := θ) t r 0
  rwa [cen_zero, sub_zero] at this

/-! ### The integral of `dζ / (ζ - z)` along a closed curve

We use the integral of `dζ / (ζ - z)` along the closed curve formed by an arc of `γ` and by its
chord. It is locally constant outside the curve, it vanishes on an unbounded connected set, and it
jumps when `z` crosses the arc. This replaces the Jordan curve theorem. -/

lemma logdiff {c c' : ℝ → ℂ} {u v : ℝ} {z1 z2 : ℂ} (hc : ∀ s, HasDerivAt c (c' s) s)
    (hc' : Continuous c') (h : ∀ s ∈ uIcc u v, ‖z1 - z2‖ < ‖c s - z2‖) :
    (∫ s in u..v, c' s / (c s - z1)) - ∫ s in u..v, c' s / (c s - z2) =
      log ((c v - z1) / (c v - z2)) - log ((c u - z1) / (c u - z2)) := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  have n2 : ∀ s ∈ uIcc u v, c s - z2 ≠ 0 := fun s hs h0 => by
    have := h s hs
    rw [h0, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have n1 : ∀ s ∈ uIcc u v, c s - z1 ≠ 0 := fun s hs h0 => by
    have := h s hs
    rw [sub_eq_zero.1 h0] at this
    exact lt_irrefl _ this
  have i1 : IntervalIntegrable (fun s => c' s / (c s - z1)) MeasureTheory.volume u v :=
    (hc'.continuousOn.div (by fun_prop) n1).intervalIntegrable
  have i2 : IntervalIntegrable (fun s => c' s / (c s - z2)) MeasureTheory.volume u v :=
    (hc'.continuousOn.div (by fun_prop) n2).intervalIntegrable
  rw [← intervalIntegral.integral_sub i1 i2]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => log ((c s - z1) / (c s - z2))) (fun s hs => ?_) (i1.sub i2)
  have hs1 := n1 s hs
  have hs2 := n2 s hs
  have hmem : (c s - z1) / (c s - z2) ∈ slitPlane := by
    have : (c s - z1) / (c s - z2) = 1 + (z2 - z1) / (c s - z2) := by field_simp; ring
    rw [this]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 hs2), norm_sub_rev]
    exact h s hs
  refine (HasDerivAt.clog_real (((hc s).sub_const z1).div ((hc s).sub_const z2) hs2)
    hmem).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp

lemma log_int {c c' : ℝ → ℂ} {u v : ℝ} {z w : ℂ} (hc : ∀ s, HasDerivAt c (c' s) s)
    (hc' : Continuous c') (hw : w ≠ 0) (h : ∀ s ∈ uIcc u v, (c s - z) / w ∈ slitPlane) :
    (∫ s in u..v, c' s / (c s - z)) = log ((c v - z) / w) - log ((c u - z) / w) := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  have n1 : ∀ s ∈ uIcc u v, c s - z ≠ 0 := fun s hs h0 => by
    have := h s hs
    rw [h0, zero_div] at this
    exact slitPlane_ne_zero this rfl
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => log ((c s - z) / w)) (fun s hs => ?_)
    (hc'.continuousOn.div (by fun_prop) n1).intervalIntegrable
  refine (HasDerivAt.clog_real (((hc s).sub_const z).div_const w) (h s hs)).congr_deriv ?_
  have := n1 s hs
  field_simp

/-- The chord from `x` to `y`. -/
noncomputable def chord (x y : ℂ) (s : ℝ) : ℂ := x + s * (y - x)

lemma hasDerivAt_chord (x y : ℂ) (s : ℝ) : HasDerivAt (chord x y) (y - x) s := by
  have := ((ofRealCLM.hasDerivAt (x := s)).mul_const (y - x)).const_add x
  exact HasDerivAt.congr_deriv (f := chord x y) this (by simp)

lemma chord_mem {x y : ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : chord x y s ∈ segment ℝ x y := by
  rw [segment_eq_image']
  exact ⟨s, hs, by simp [chord]⟩

/-- The closed curve formed by the arc `γ([t₁,t₂])` and by its chord. -/
noncomputable def trace (γ : ℝ → ℂ) (t1 t2 : ℝ) : Set ℂ := γ '' Icc t1 t2 ∪ segment ℝ (γ t2) (γ t1)

/-- The integral of `dζ / (ζ - z)` along the arc `γ([t₁,t₂])` and back along its chord. -/
noncomputable def W (γ : ℝ → ℂ) (θ : ℝ → ℝ) (t1 t2 : ℝ) (z : ℂ) : ℂ :=
  (∫ s in t1..t2, tang θ s / (γ s - z)) +
    ∫ s in (0 : ℝ)..1, (γ t1 - γ t2) / (chord (γ t2) (γ t1) s - z)

lemma IsCurve.cont (h : IsCurve γ θ K) : Continuous γ :=
  continuous_iff_continuousAt.2 fun s => (h.der s).continuousAt

lemma IsCurve.contθ (h : IsCurve γ θ K) : Continuous θ :=
  (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun s t => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h.K_pos.le]; exact h.lip s t).continuous

lemma IsCurve.contT (h : IsCurve γ θ K) : Continuous (tang θ) := by
  have := h.contθ
  unfold tang
  fun_prop

lemma isCompact_trace (h : IsCurve γ θ K) (t1 t2 : ℝ) : IsCompact (trace γ t1 t2) :=
  (isCompact_Icc.image h.cont).union (by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop))

lemma W_eq_of_close (h : IsCurve γ θ K) {t1 t2 : ℝ} (h12 : t1 ≤ t2) {z1 z2 : ℂ}
    (hz : ∀ ζ ∈ trace γ t1 t2, ‖z1 - z2‖ < ‖ζ - z2‖) : W γ θ t1 t2 z1 = W γ θ t1 t2 z2 := by
  have e1 := logdiff (u := t1) (v := t2) h.der h.contT (z1 := z1) (z2 := z2) fun s hs =>
    hz _ (Or.inl ⟨s, by rwa [uIcc_of_le h12] at hs, rfl⟩)
  have e2 := logdiff (u := 0) (v := 1) (hasDerivAt_chord (γ t2) (γ t1)) continuous_const
    (z1 := z1) (z2 := z2) fun s hs =>
      hz _ (Or.inr (chord_mem (by rwa [uIcc_of_le zero_le_one] at hs)))
  have c0 : chord (γ t2) (γ t1) 0 = γ t2 := by simp [chord]
  have c1 : chord (γ t2) (γ t1) 1 = γ t1 := by simp [chord]
  rw [c0, c1] at e2
  unfold W
  linear_combination e1 + e2

lemma W_const (h : IsCurve γ θ K) {t1 t2 : ℝ} (h12 : t1 ≤ t2) {A : Set ℂ} (hA : IsPreconnected A)
    (hd : ∀ z ∈ A, z ∉ trace γ t1 t2) {z1 z2 : ℂ} (h1 : z1 ∈ A) (h2 : z2 ∈ A) :
    W γ θ t1 t2 z1 = W γ θ t1 t2 z2 := by
  refine hA.induction₂' (fun x y => W γ θ t1 t2 x = W γ θ t1 t2 y) (fun x hx => ?_)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) h1 h2
  have hc := (isCompact_trace h t1 t2).isClosed
  have hopen : (trace γ t1 t2)ᶜ ∈ 𝓝 x := hc.isOpen_compl.mem_nhds (hd x hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hopen
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)] with y hy
  have : W γ θ t1 t2 y = W γ θ t1 t2 x := by
    refine W_eq_of_close h h12 fun ζ hζ => ?_
    have h3 : ε ≤ ‖ζ - x‖ := by
      by_contra hlt
      exact hball (by rw [mem_ball, dist_eq_norm]; exact not_le.1 hlt) hζ
    rw [mem_ball, dist_eq_norm] at hy
    exact hy.trans_le h3
  exact ⟨this.symm, this⟩

lemma W_zero (h : IsCurve γ θ K) {t1 t2 : ℝ} (h12 : t1 ≤ t2) {A : Set ℂ} (hA : IsPreconnected A)
    (hd : ∀ z ∈ A, z ∉ trace γ t1 t2) (hub : ∀ B : ℝ, ∃ z ∈ A, B < ‖z‖) {z : ℂ} (hz : z ∈ A) :
    W γ θ t1 t2 z = 0 := by
  obtain ⟨B, hB⟩ := (isCompact_trace h t1 t2).isBounded.exists_norm_le
  by_contra hne
  have hpos : 0 < ‖W γ θ t1 t2 z‖ := norm_pos_iff.2 hne
  set C := (t2 - t1) + ‖γ t1 - γ t2‖ with hC
  have hC0 : 0 ≤ C := add_nonneg (sub_nonneg.2 h12) (norm_nonneg _)
  obtain ⟨y, hy, hy'⟩ := hub (B + (C + 1) / ‖W γ θ t1 t2 z‖)
  have hq : 0 < (C + 1) / ‖W γ θ t1 t2 z‖ := by positivity
  have hm : 0 < ‖y‖ - B := by linarith
  have key : ∀ ζ ∈ trace γ t1 t2, ‖y‖ - B ≤ ‖ζ - y‖ := fun ζ hζ => by
    have h1 := norm_sub_norm_le y ζ
    have h2 := hB ζ hζ
    rw [norm_sub_rev] at h1
    linarith
  have b1 : ‖∫ s in t1..t2, tang θ s / (γ s - y)‖ ≤ 1 / (‖y‖ - B) * |t2 - t1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le h12] at hs
    rw [norm_div, norm_tang]
    exact one_div_le_one_div_of_le hm (key _ (Or.inl ⟨s, Ioc_subset_Icc_self hs, rfl⟩))
  have b2 : ‖∫ s in (0 : ℝ)..1, (γ t1 - γ t2) / (chord (γ t2) (γ t1) s - y)‖ ≤
      ‖γ t1 - γ t2‖ / (‖y‖ - B) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm
      (key _ (Or.inr (chord_mem (Ioc_subset_Icc_self hs))))
  have b3 : ‖W γ θ t1 t2 y‖ ≤ C / (‖y‖ - B) := by
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.2 h12), hC]
    simp
    ring
  rw [W_const h h12 hA hd hy hz, le_div_iff₀ hm] at b3
  have b4 : C + 1 < ‖W γ θ t1 t2 z‖ * (‖y‖ - B) := by
    have : (C + 1) / ‖W γ θ t1 t2 z‖ < ‖y‖ - B := by linarith
    rwa [div_lt_iff₀' hpos] at this
  linarith

lemma cen_div (t s r : ℝ) : (γ s - cen γ θ t r) / tang θ t = disp γ θ t s - r * I := by
  have h2 : tang θ t * (starRingEnd ℂ) (tang θ t) = 1 := by rw [tang_mul_conj]; simp
  rw [div_eq_iff (tang_ne t)]
  unfold cen disp
  linear_combination (γ s - γ t) * (-h2)

lemma cen_div' (t s r : ℝ) : (γ s - cen γ θ t r) / (-tang θ t) = -disp γ θ t s + r * I := by
  rw [div_neg, cen_div]; ring

lemma continuous_cen (t : ℝ) : Continuous fun r : ℝ => cen γ θ t r := by
  exact continuous_const.add (continuous_ofReal.mul continuous_const)

set_option maxHeartbeats 1000000 in
-- one long proof with many estimates of complex integrals
/-- The jump of the integral when `z` crosses the arc. -/
lemma jump (h : IsCurve γ θ K) {t1 t2 τ : ℝ} (h1 : t1 < τ) (h2 : τ < t2)
    (hinj : ∀ s ∈ Icc t1 t2, s ≠ τ → γ s ≠ γ τ) (hch : γ τ ∉ segment ℝ (γ t2) (γ t1)) :
    Tendsto (fun r : ℝ => W γ θ t1 t2 (cen γ θ τ r) - W γ θ t1 t2 (cen γ θ τ (-r))) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * I)) := by
  have hK := h.K_pos
  have hpi := Real.pi_pos
  -- a short arc around `τ`
  obtain ⟨d, hd0, hd1, hd2, hdK⟩ : ∃ d > 0, t1 ≤ τ - d ∧ τ + d ≤ t2 ∧ K * d ≤ Real.pi / 2 := by
    refine ⟨min (min (τ - t1) (t2 - τ)) (Real.pi / 2 / K), ?_, ?_, ?_, ?_⟩
    · have := sub_pos.2 h1; have := sub_pos.2 h2; positivity
    · have := (min_le_left (min (τ - t1) (t2 - τ)) (Real.pi / 2 / K)).trans (min_le_left _ _)
      linarith
    · have := (min_le_left (min (τ - t1) (t2 - τ)) (Real.pi / 2 / K)).trans (min_le_right _ _)
      linarith
    · have := min_le_right (min (τ - t1) (t2 - τ)) (Real.pi / 2 / K)
      rwa [le_div_iff₀' hK] at this
  -- the rest of the closed curve is far from `γ(τ)`
  set Far : Set ℂ := (γ '' Icc t1 (τ - d) ∪ γ '' Icc (τ + d) t2) ∪ segment ℝ (γ t2) (γ t1) with hFar
  have hFc : IsCompact Far :=
    ((isCompact_Icc.image h.cont).union (isCompact_Icc.image h.cont)).union
    (by rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop))
  have hFn : γ τ ∉ Far := by
    rintro ((⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩) | hs)
    · exact hinj s ⟨hs.1, by linarith [hs.2]⟩ (by rintro rfl; linarith [hs.2]) hs'
    · exact hinj s ⟨by linarith [hs.1], hs.2⟩ (by rintro rfl; linarith [hs.1]) hs'
    · exact hch hs
  obtain ⟨m, hm, hball⟩ := Metric.mem_nhds_iff.1 (hFc.isClosed.isOpen_compl.mem_nhds hFn)
  have hfar : ∀ ζ ∈ Far, m ≤ ‖ζ - γ τ‖ := fun ζ hζ => by
    by_contra hlt
    exact hball (by rw [mem_ball, dist_eq_norm]; exact not_le.1 hlt) hζ
  set e1 := γ (τ - d) with he1
  set e2 := γ (τ + d) with he2
  have he1F : e1 ∈ Far := Or.inl (Or.inl ⟨_, ⟨hd1, le_rfl⟩, rfl⟩)
  have he2F : e2 ∈ Far := Or.inl (Or.inr ⟨_, ⟨le_rfl, hd2⟩, rfl⟩)
  have hnear : ∀ s ∈ Icc (τ - d) (τ + d), K * |s - τ| ≤ Real.pi / 2 := fun s hs => by
    have : |s - τ| ≤ d := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (mul_le_mul_of_nonneg_left this hK.le).trans hdK
  let G : ℝ → ℂ := fun r => (log ((e1 - cen γ θ τ r) / (e1 - cen γ θ τ (-r))) -
      log ((e2 - cen γ θ τ r) / (e2 - cen γ θ τ (-r)))) +
    (log ((e2 - cen γ θ τ r) / tang θ τ) - log ((e2 - cen γ θ τ (-r)) / tang θ τ)) -
    (log ((e1 - cen γ θ τ r) / (-tang θ τ)) - log ((e1 - cen γ θ τ (-r)) / (-tang θ τ)))
  -- exact formula
  have hform : ∀ r : ℝ, 0 < r → r < 1 / K → 4 * r < m →
      W γ θ t1 t2 (cen γ θ τ r) - W γ θ t1 t2 (cen γ θ τ (-r)) = 2 * Real.pi * I + G r := by
    intro r hr hrK hrm
    set zp := cen γ θ τ r with hzp
    set zm := cen γ θ τ (-r) with hzm
    have hz : ‖zp - zm‖ = 2 * r := by
      rw [hzp, hzm, norm_cen_sub, sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    have hzm' : ‖zm - γ τ‖ = r := by rw [hzm, norm_cen_sub_self, abs_neg, abs_of_pos hr]
    have hzp' : ‖zp - γ τ‖ = r := by rw [hzp, norm_cen_sub_self, abs_of_pos hr]
    have hfm : ∀ ζ ∈ Far, ‖zp - zm‖ < ‖ζ - zm‖ := fun ζ hζ => by
      have h3 := hfar ζ hζ
      have h4 := norm_sub_le_norm_sub_add_norm_sub ζ zm (γ τ)
      rw [hz]; linarith
    have hfp : ∀ ζ ∈ Far, 0 < ‖ζ - zp‖ := fun ζ hζ => by
      have h3 := hfar ζ hζ
      have h4 := norm_sub_le_norm_sub_add_norm_sub ζ zp (γ τ)
      linarith
    -- the curve avoids `zp` and `zm`
    have hav : ∀ s ∈ Icc t1 t2, γ s - zp ≠ 0 ∧ γ s - zm ≠ 0 := by
      intro s hs
      by_cases hsn : s ∈ Icc (τ - d) (τ + d)
      · rcases eq_or_ne s τ with rfl | hne
        · constructor <;> rw [← norm_pos_iff, norm_sub_rev]
          · rw [hzp']; exact hr
          · rw [hzm']; exact hr
        · have h3 := lt_dist_cen h hne (hnear s hsn) (r := r) (by rwa [abs_of_pos hr])
          have h4 := lt_dist_cen h hne (hnear s hsn) (r := -r) (by rwa [abs_neg, abs_of_pos hr])
          exact ⟨norm_pos_iff.1 ((abs_nonneg _).trans_lt h3),
            norm_pos_iff.1 ((abs_nonneg _).trans_lt h4)⟩
      · have hsF : γ s ∈ Far := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hsn
          rcases hsn with h3 | h3
          · exact Or.inl (Or.inl ⟨s, ⟨hs.1, h3.le⟩, rfl⟩)
          · exact Or.inl (Or.inr ⟨s, ⟨h3.le, hs.2⟩, rfl⟩)
        exact ⟨norm_pos_iff.1 (hfp _ hsF), norm_pos_iff.1 ((norm_nonneg _).trans_lt (hfm _ hsF))⟩
    have hint : ∀ z : ℂ, (∀ s ∈ Icc t1 t2, γ s - z ≠ 0) → ∀ u ∈ Icc t1 t2, ∀ v ∈ Icc t1 t2,
        IntervalIntegrable (fun s => tang θ s / (γ s - z)) MeasureTheory.volume u v := by
      intro z hz u hu v hv
      have hγ := h.cont
      exact (h.contT.continuousOn.div (by fun_prop) fun s hs =>
        hz s ((convex_Icc t1 t2).ordConnected.uIcc_subset hu hv hs)).intervalIntegrable
    have m0 : t1 ∈ Icc t1 t2 := ⟨le_rfl, by linarith⟩
    have m1 : τ - d ∈ Icc t1 t2 := ⟨hd1, by linarith⟩
    have m2 : τ ∈ Icc t1 t2 := ⟨h1.le, h2.le⟩
    have m3 : τ + d ∈ Icc t1 t2 := ⟨by linarith, hd2⟩
    have m4 : t2 ∈ Icc t1 t2 := ⟨by linarith, le_rfl⟩
    have hsplit : ∀ z : ℂ, (∀ s ∈ Icc t1 t2, γ s - z ≠ 0) →
        (∫ s in t1..t2, tang θ s / (γ s - z)) = (∫ s in t1..(τ - d), tang θ s / (γ s - z)) +
          (∫ s in (τ - d)..τ, tang θ s / (γ s - z)) + (∫ s in τ..(τ + d), tang θ s / (γ s - z)) +
          ∫ s in (τ + d)..t2, tang θ s / (γ s - z) := by
      intro z hz
      have i := hint z hz
      rw [intervalIntegral.integral_add_adjacent_intervals (i _ m0 _ m1) (i _ m1 _ m2),
        intervalIntegral.integral_add_adjacent_intervals (i _ m0 _ m2) (i _ m2 _ m3),
        intervalIntegral.integral_add_adjacent_intervals (i _ m0 _ m3) (i _ m3 _ m4)]
    -- the far pieces
    have f1 := logdiff (u := t1) (v := τ - d) h.der h.contT (z1 := zp) (z2 := zm) fun s hs =>
      hfm _ (Or.inl (Or.inl ⟨s, by rwa [uIcc_of_le hd1] at hs, rfl⟩))
    have f2 := logdiff (u := τ + d) (v := t2) h.der h.contT (z1 := zp) (z2 := zm) fun s hs =>
      hfm _ (Or.inl (Or.inr ⟨s, by rwa [uIcc_of_le hd2] at hs, rfl⟩))
    have f3 := logdiff (u := 0) (v := 1) (hasDerivAt_chord (γ t2) (γ t1)) continuous_const
      (z1 := zp) (z2 := zm) fun s hs =>
        hfm _ (Or.inr (chord_mem (by rwa [uIcc_of_le zero_le_one] at hs)))
    have c0 : chord (γ t2) (γ t1) 0 = γ t2 := by simp [chord]
    have c1 : chord (γ t2) (γ t1) 1 = γ t1 := by simp [chord]
    rw [c0, c1] at f3
    -- the near pieces
    have hT : tang θ τ ≠ 0 := tang_ne τ
    have hdisp0 : disp γ θ τ τ = 0 := by simp [disp]
    have right : ∀ ρ : ℝ, ρ ≠ 0 → ∀ s ∈ uIcc τ (τ + d),
        (γ s - cen γ θ τ ρ) / tang θ τ ∈ slitPlane := by
      intro ρ hρ s hs
      rw [uIcc_of_le (by linarith)] at hs
      rw [cen_div]
      rcases hs.1.eq_or_lt with h3 | h3
      · rw [← h3, hdisp0]; right; simpa using hρ
      · left
        have := (arc h h3.ne' (hnear s ⟨by linarith [hs.1], hs.2⟩)).1 h3
        simpa using this
    have left : ∀ ρ : ℝ, ρ ≠ 0 → ∀ s ∈ uIcc (τ - d) τ,
        (γ s - cen γ θ τ ρ) / (-tang θ τ) ∈ slitPlane := by
      intro ρ hρ s hs
      rw [uIcc_of_le (by linarith)] at hs
      rw [cen_div']
      rcases hs.2.eq_or_lt with h3 | h3
      · rw [h3, hdisp0]; right; simpa using hρ
      · left
        have := (arc h h3.ne (hnear s ⟨hs.1, by linarith [hs.2]⟩)).2.1 h3
        simpa using this
    have n1 := log_int h.der h.contT hT (right r hr.ne')
    have n2 := log_int h.der h.contT hT (right (-r) (neg_ne_zero.2 hr.ne'))
    have n3 := log_int h.der h.contT (neg_ne_zero.2 hT) (left r hr.ne')
    have n4 := log_int h.der h.contT (neg_ne_zero.2 hT) (left (-r) (neg_ne_zero.2 hr.ne'))
    have v1 : (γ τ - zp) / tang θ τ = (r : ℂ) * (-I) := by rw [hzp, cen_div, hdisp0]; ring
    have v2 : (γ τ - zm) / tang θ τ = (r : ℂ) * I := by
      rw [hzm, cen_div, hdisp0]; push_cast; ring
    have v3 : (γ τ - zp) / (-tang θ τ) = (r : ℂ) * I := by rw [hzp, cen_div', hdisp0]; ring
    have v4 : (γ τ - zm) / (-tang θ τ) = (r : ℂ) * (-I) := by
      rw [hzm, cen_div', hdisp0]; push_cast; ring
    have l1 : log ((r : ℂ) * I) = Real.log r + Real.pi / 2 * I := by
      rw [log_ofReal_mul hr I_ne_zero, log_I]
    have l2 : log ((r : ℂ) * (-I)) = Real.log r + -(Real.pi / 2) * I := by
      rw [log_ofReal_mul hr (neg_ne_zero.2 I_ne_zero), log_neg_I]
    rw [← hzp] at n1 n3
    rw [← hzm] at n2 n4
    rw [v1, l2] at n1
    rw [v2, l1] at n2
    rw [v3, l1] at n3
    rw [v4, l2] at n4
    unfold W
    rw [hsplit zp fun s hs => (hav s hs).1, hsplit zm fun s hs => (hav s hs).2, n1, n2, n3, n4]
    simp only [G]
    linear_combination f1 + f2 + f3
  -- the remaining terms tend to `0`
  have hG : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hcp : Tendsto (fun r : ℝ => cen γ θ τ r) (𝓝[>] 0) (𝓝 (γ τ)) := by
      have := (continuous_cen (γ := γ) (θ := θ) τ).tendsto 0
      rw [cen_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hcm : Tendsto (fun r : ℝ => cen γ θ τ (-r)) (𝓝[>] 0) (𝓝 (γ τ)) := by
      have := ((continuous_cen (γ := γ) (θ := θ) τ).comp continuous_neg).tendsto 0
      simp only [Function.comp_def, neg_zero, cen_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have k1 : e1 - γ τ ≠ 0 := norm_pos_iff.1 (hm.trans_le (hfar _ he1F))
    have k2 : e2 - γ τ ≠ 0 := norm_pos_iff.1 (hm.trans_le (hfar _ he2F))
    have hq : ∀ e : ℂ, e - γ τ ≠ 0 → Tendsto (fun r : ℝ =>
        log ((e - cen γ θ τ r) / (e - cen γ θ τ (-r)))) (𝓝[>] 0) (𝓝 0) := by
      intro e he
      have := ((tendsto_const_nhds (x := e)).sub hcp).div ((tendsto_const_nhds (x := e)).sub hcm) he
      rw [div_self he] at this
      have h3 := this.clog (one_mem_slitPlane)
      rwa [log_one] at h3
    have s2 : (e2 - γ τ) / tang θ τ ∈ slitPlane := by
      left
      have := (arc h (show τ + d ≠ τ by linarith) (hnear _ ⟨by linarith, le_rfl⟩)).1 (by linarith)
      have e := cen_div (γ := γ) (θ := θ) τ (τ + d) 0
      rw [cen_zero] at e
      rw [he2, e]; simpa using this
    have s1 : (e1 - γ τ) / (-tang θ τ) ∈ slitPlane := by
      left
      have := (arc h (show τ - d ≠ τ by linarith) (hnear _ ⟨le_rfl, by linarith⟩)).2.1 (by linarith)
      have e := cen_div' (γ := γ) (θ := θ) τ (τ - d) 0
      rw [cen_zero] at e
      rw [he1, e]; simpa using this
    have t2' : Tendsto (fun r : ℝ => log ((e2 - cen γ θ τ r) / tang θ τ) -
        log ((e2 - cen γ θ τ (-r)) / tang θ τ)) (𝓝[>] 0) (𝓝 0) := by
      have := (((tendsto_const_nhds (x := e2)).sub hcp).div_const (tang θ τ)).clog s2 |>.sub
        ((((tendsto_const_nhds (x := e2)).sub hcm).div_const (tang θ τ)).clog s2)
      rwa [sub_self] at this
    have t1' : Tendsto (fun r : ℝ => log ((e1 - cen γ θ τ r) / (-tang θ τ)) -
        log ((e1 - cen γ θ τ (-r)) / (-tang θ τ))) (𝓝[>] 0) (𝓝 0) := by
      have := (((tendsto_const_nhds (x := e1)).sub hcp).div_const (-tang θ τ)).clog s1 |>.sub
        ((((tendsto_const_nhds (x := e1)).sub hcm).div_const (-tang θ τ)).clog s1)
      rwa [sub_self] at this
    have := (((hq e1 k1).sub (hq e2 k2)).add t2').sub t1'
    simpa using this
  have hlim : Tendsto (fun r => 2 * Real.pi * I + G r) (𝓝[>] 0) (𝓝 (2 * Real.pi * I)) := by
    have := (tendsto_const_nhds (x := (2 * Real.pi * I : ℂ))).add hG
    rwa [add_zero] at this
  refine hlim.congr' ?_
  have e1 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have e2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / K :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  have e3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < m / 4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  filter_upwards [e1, e2, e3] with r h3 h4 h5
  exact (hform r h3 h4 (by linarith)).symm

/-! ### The region bounded by the curve -/

/-- `γ` restricted to `[0, L]` is a simple closed curve; it can have a corner at `γ(0) = γ(L)`. -/
structure IsLoop (γ : ℝ → ℂ) (L : ℝ) : Prop where
  /-- The length is positive. -/
  L_pos : 0 < L
  /-- The curve is closed. -/
  closed : γ L = γ 0
  /-- The curve is simple. -/
  inj : InjOn γ (Ico 0 L)

/-- `R` is the closed region bounded by `γ([0, L])`: it is compact, its boundary is the curve, and
its complement is connected. By the Jordan curve theorem the closed region bounded by a simple
closed curve has these properties. -/
structure IsRegion (γ : ℝ → ℂ) (L : ℝ) (R : Set ℂ) : Prop where
  /-- `R` is closed and bounded. -/
  compact : IsCompact R
  /-- The boundary of `R` is the curve. -/
  frontier_eq : frontier R = γ '' Icc 0 L
  /-- The exterior of the curve is connected. -/
  conn : IsPreconnected Rᶜ

variable {R : Set ℂ}

lemma IsLoop.ne (hl : IsLoop γ L) {s t : ℝ} (ht : t ∈ Ioo 0 L) (hs : s ∈ Icc 0 L) (hne : s ≠ t) :
    γ s ≠ γ t := by
  intro h
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1, hl.closed] at h
    have := hl.inj ⟨le_rfl, hl.L_pos⟩ ⟨ht.1.le, ht.2⟩ h
    exact ht.1.ne this
  · exact hne (hl.inj ⟨hs.1, h1⟩ ⟨ht.1.le, ht.2⟩ h)

lemma IsRegion.subset (hR : IsRegion γ L R) {s : ℝ} (hs : s ∈ Icc 0 L) : γ s ∈ R := by
  have : γ s ∈ frontier R := by rw [hR.frontier_eq]; exact ⟨s, hs, rfl⟩
  exact hR.compact.isClosed.frontier_subset this

/-- A connected set that does not meet the curve and has a point in `R` is in the interior. -/
lemma IsRegion.subset_interior (hR : IsRegion γ L R) {A : Set ℂ} (hA : IsPreconnected A)
    (hd : ∀ z ∈ A, z ∉ frontier R) {z : ℂ} (hz : z ∈ A) (hzR : z ∈ R) : A ⊆ interior R := by
  have hcl := hR.compact.isClosed
  refine hA.subset_left_of_subset_union isOpen_interior hcl.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (fun y hy => ?_) ⟨z, hz, ?_⟩
  · by_cases h : y ∈ R
    · exact Or.inl (by rw [← self_sdiff_frontier]; exact ⟨h, hd y hy⟩)
    · exact Or.inr h
  · rw [← self_sdiff_frontier]; exact ⟨hzR, hd z hz⟩

lemma not_mem_ball {c z : ℂ} {r : ℝ} (h : closedBall c r ⊆ R)
    (hz : z ∈ frontier R) : z ∉ ball c r := fun hb => by
  have : z ∈ interior R := interior_mono (ball_subset_closedBall.trans h)
    (by rwa [isOpen_ball.interior_eq])
  rw [← self_sdiff_frontier] at this
  exact this.2 hz

lemma IsRegion.unbounded (hR : IsRegion γ L R) (B : ℝ) : ∃ z ∈ Rᶜ, B < ‖z‖ := by
  obtain ⟨M, hM⟩ := hR.compact.isBounded.exists_norm_le
  refine ⟨((max B M + 1 : ℝ) : ℂ), fun h => ?_, ?_⟩
  · have := hM _ h
    rw [norm_real, Real.norm_eq_abs] at this
    have h1 := le_abs_self (max B M + 1)
    have h2 := le_max_right B M
    linarith
  · rw [norm_real, Real.norm_eq_abs]
    have h1 := le_abs_self (max B M + 1)
    have h2 := le_max_left B M
    linarith

/-- The integral vanishes outside `R` if the closed curve is in `R`. -/
lemma W_zero_of_not_mem (h : IsCurve γ θ K) (hR : IsRegion γ L R) {t1 t2 : ℝ} (h12 : t1 ≤ t2)
    (hsub : trace γ t1 t2 ⊆ R) {z : ℂ} (hz : z ∉ R) : W γ θ t1 t2 z = 0 :=
  W_zero h h12 hR.conn (fun _ hy hy' => hy (hsub hy')) hR.unbounded hz

lemma jump_contra (h : IsCurve γ θ K) {t1 t2 τ : ℝ} (h1 : t1 < τ) (h2 : τ < t2)
    (hinj : ∀ s ∈ Icc t1 t2, s ≠ τ → γ s ≠ γ τ) (hch : γ τ ∉ segment ℝ (γ t2) (γ t1))
    (h0 : ∀ᶠ r : ℝ in 𝓝[>] 0, W γ θ t1 t2 (cen γ θ τ r) = 0 ∧ W γ θ t1 t2 (cen γ θ τ (-r)) = 0) :
    False := by
  have hj := jump h h1 h2 hinj hch
  have h3 : Tendsto (fun r : ℝ => W γ θ t1 t2 (cen γ θ τ r) - W γ θ t1 t2 (cen γ θ τ (-r)))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h0] with r hr
    rw [hr.1, hr.2, sub_zero]
  exact two_pi_I_ne_zero (tendsto_nhds_unique hj h3)

/-- Short normal segments do not meet the curve, uniformly on compact arcs without the corner. -/
lemma exists_tube (h : IsCurve γ θ K) (hl : IsLoop γ L) {a b : ℝ} (ha : 0 < a) (hb : b < L) :
    ∃ r0 > 0, r0 < 1 / K ∧ ∀ t ∈ Icc a b, ∀ r : ℝ, |r| ≤ r0 → ∀ s ∈ Icc 0 L,
      |r| ≤ ‖γ s - cen γ θ t r‖ := by
  have hK := h.K_pos
  have hpi := Real.pi_pos
  have hγ := h.cont
  set P : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc 0 L) ∩ {p | Real.pi / 2 / K ≤ |p.2 - p.1|} with hP
  have hPc : IsCompact P := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by fun_prop))
  obtain ⟨m, hm, hm'⟩ := hPc.exists_forall_le' (f := fun p : ℝ × ℝ => ‖γ p.2 - γ p.1‖) (a := 0)
    (by fun_prop) (by
      rintro ⟨t, s⟩ ⟨⟨ht, hs⟩, hts⟩
      refine norm_pos_iff.2 (sub_ne_zero.2 (hl.ne ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩ hs ?_))
      intro hst
      simp only at hst
      simp only [mem_ofPred_eq, hst, sub_self, abs_zero] at hts
      have : 0 < Real.pi / 2 / K := by positivity
      linarith)
  refine ⟨min (m / 2) (1 / (2 * K)), by positivity, ?_, ?_⟩
  · refine (min_le_right _ _).trans_lt ?_
    rw [one_div_lt_one_div (by positivity) hK]; linarith
  · intro t ht r hr s hs
    rcases eq_or_ne s t with rfl | hne
    · rw [norm_sub_rev, norm_cen_sub_self]
    by_cases hst : Real.pi / 2 / K ≤ |s - t|
    · have h1 := hm' (t, s) ⟨⟨ht, hs⟩, hst⟩
      have h2 := norm_sub_le_norm_sub_add_norm_sub (γ s) (cen γ θ t r) (γ t)
      rw [norm_cen_sub_self] at h2
      have h3 := hr.trans (min_le_left _ _)
      simp only at h1
      linarith
    · refine (lt_dist_cen h hne ?_ ?_).le
      · rw [not_le, lt_div_iff₀' hK] at hst; exact hst.le
      · refine (hr.trans (min_le_right _ _)).trans_lt ?_
        rw [one_div_lt_one_div (by positivity) hK]; linarith

lemma cen_not_mem_frontier (hR : IsRegion γ L R) {t r : ℝ}
    (h : ∀ s ∈ Icc 0 L, |r| ≤ ‖γ s - cen γ θ t r‖) : ∀ z ∈ ball (cen γ θ t r) |r|,
      z ∉ frontier R := by
  intro z hz hzf
  rw [hR.frontier_eq] at hzf
  obtain ⟨s, hs, rfl⟩ := hzf
  rw [mem_ball, dist_eq_norm] at hz
  exact absurd hz (not_lt.2 (h s hs))

/-- Along an arc without the corner, the points at a small signed distance `r` are all in `R` or
all outside. -/
lemma side_const (h : IsCurve γ θ K) (hR : IsRegion γ L R) {a b r : ℝ} (hr : r ≠ 0)
    (htube : ∀ t ∈ Icc a b, ∀ s ∈ Icc 0 L, |r| ≤ ‖γ s - cen γ θ t r‖) {t t' : ℝ}
    (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) (hin : cen γ θ t r ∈ R) : cen γ θ t' r ∈ R := by
  have hγ := h.cont
  have hT := h.contT
  have hA : IsPreconnected ((fun t => cen γ θ t r) '' Icc a b) :=
    isPreconnected_Icc.image _ (by unfold cen; fun_prop)
  refine interior_subset (hR.subset_interior hA ?_ ⟨t, ht, rfl⟩ hin ⟨t', ht', rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact cen_not_mem_frontier hR (htube u hu) _ (mem_ball_self (abs_pos.2 hr))

/-- At a given point of the curve the side does not depend on the small distance. -/
lemma side_radius (hR : IsRegion γ L R) {t r r' : ℝ} (hr : r ≠ 0)
    (htube : ∀ s ∈ Icc 0 L, |r| ≤ ‖γ s - cen γ θ t r‖) (h' : |r - r'| < |r|)
    (hin : cen γ θ t r ∈ R) : cen γ θ t r' ∈ R := by
  refine interior_subset (hR.subset_interior (convex_ball _ _).isPreconnected
    (cen_not_mem_frontier hR htube) (mem_ball_self (abs_pos.2 hr)) hin ?_)
  rw [mem_ball, dist_eq_norm, norm_cen_sub, abs_sub_comm]
  exact h'

/-- There is a disc outside `R` that is tangent to the curve at a point different from the
corner. -/
lemma exists_outer (h : IsCurve γ θ K) (hl : IsLoop γ L) (hR : IsRegion γ L R) :
    ∃ t ∈ Ioo 0 L, ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ z ∈ ball (cen γ θ t ρ) |ρ|, z ∉ R := by
  have hL := hl.L_pos
  have ht0 : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  have hδ : 0 < ‖γ 0 - γ (L / 2)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (hl.ne ht0 ⟨le_rfl, hL.le⟩ (by linarith)))
  have hfr : γ (L / 2) ∈ closure Rᶜ := by
    have : γ (L / 2) ∈ frontier R := by
      rw [hR.frontier_eq]; exact ⟨_, Ioo_subset_Icc_self ht0, rfl⟩
    rw [frontier_eq_closure_inter_closure] at this
    exact this.2
  obtain ⟨z0, hz0, hdist⟩ := Metric.mem_closure_iff.1 hfr (‖γ 0 - γ (L / 2)‖ / 2) (by positivity)
  obtain ⟨q, hq, hq'⟩ := hR.compact.exists_infDist_eq_dist ⟨γ 0, hR.subset ⟨le_rfl, hL.le⟩⟩ z0
  have hmin : ∀ y ∈ R, ‖q - z0‖ ≤ ‖y - z0‖ := fun y hy => by
    have := Metric.infDist_le_dist_of_mem (x := z0) hy
    rwa [hq', dist_comm, dist_comm z0, dist_eq_norm, dist_eq_norm] at this
  have hd : 0 < ‖q - z0‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hz0 (h ▸ hq))
  have hout : ∀ z ∈ ball z0 ‖q - z0‖, z ∉ R := fun z hz hzR => by
    rw [mem_ball, dist_eq_norm] at hz
    exact absurd (hmin z hzR) (not_le.2 hz)
  have hqf : q ∈ frontier R := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hq, closure_mono (fun z hz => hout z hz) ?_⟩
    rw [closure_ball _ hd.ne', mem_closedBall, dist_eq_norm]
  rw [hR.frontier_eq] at hqf
  obtain ⟨t, ht, rfl⟩ := hqf
  have hne0 : γ t ≠ γ 0 := by
    intro h0
    have h1 := hmin _ (hR.subset (Ioo_subset_Icc_self ht0))
    have h2 := norm_sub_le_norm_sub_add_norm_sub (γ 0) z0 (γ (L / 2))
    rw [h0] at h1
    rw [dist_eq_norm] at hdist
    rw [norm_sub_rev z0] at h2
    linarith
  have ht' : t ∈ Ioo 0 L := by
    refine ⟨lt_of_le_of_ne ht.1 fun h0 => hne0 (h0 ▸ rfl), lt_of_le_of_ne ht.2 fun h0 => ?_⟩
    exact hne0 (by rw [h0, hl.closed])
  -- the radius `γ(t) - z₀` is normal to the curve
  have hder := ((h.der t).sub_const z0).norm_sq
  have hloc : IsLocalMin (fun s => ‖γ s - z0‖ ^ 2) t := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
    exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ (hR.subset (Ioo_subset_Icc_self hs))) 2
  have hzero := hloc.hasDerivAt_eq_zero hder
  rw [Complex.inner] at hzero
  have hre : ((z0 - γ t) * (starRingEnd ℂ) (tang θ t)).re = 0 := by
    have : ((z0 - γ t) * (starRingEnd ℂ) (tang θ t)).re =
        -(tang θ t * (starRingEnd ℂ) (γ t - z0)).re := by
      simp only [mul_re, conj_re, conj_im, sub_re, sub_im]; ring
    rw [this]; linarith
  set ρ := ((z0 - γ t) * (starRingEnd ℂ) (tang θ t)).im with hρ
  have hcen : cen γ θ t ρ = z0 := by
    have e1 : (z0 - γ t) * (starRingEnd ℂ) (tang θ t) = ρ * I := by
      apply Complex.ext
      · rw [hre]; simp
      · simp [hρ]
    have e2 : tang θ t * (starRingEnd ℂ) (tang θ t) = 1 := by rw [tang_mul_conj]; simp
    unfold cen
    linear_combination (-tang θ t) * e1 + (z0 - γ t) * e2
  have hρ' : |ρ| = ‖γ t - z0‖ := by
    rw [← norm_cen_sub_self (γ := γ) (θ := θ) t ρ, hcen, norm_sub_rev]
  refine ⟨t, ht', ρ, fun h0 => ?_, ?_⟩
  · rw [h0, abs_zero] at hρ'; linarith
  · rw [hcen, hρ']; exact hout

/-- One side of the curve (`σ = 1`, left, or `σ = -1`, right) is in `R` near every point different
from the corner, and the other side is outside `R`. -/
lemma exists_side (h : IsCurve γ θ K) (hl : IsLoop γ L) (hR : IsRegion γ L R) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ Ioo 0 L, ∀ᶠ r : ℝ in 𝓝[>] 0,
      cen γ θ t (σ * r) ∈ R ∧ cen γ θ t (-(σ * r)) ∉ R := by
  obtain ⟨t1, ht1, ρ, hρ, hout⟩ := exists_outer h hl hR
  -- `-σ` is the sign of `ρ`
  obtain ⟨σ, hσ, hσρ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ρ = -(σ * |ρ|) := by
    rcases lt_or_gt_of_ne hρ with h1 | h1
    · exact ⟨1, Or.inl rfl, by rw [abs_of_neg h1]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_pos h1]; ring⟩
  have hσa : ∀ r : ℝ, |σ * r| = |r| := fun r => by
    rcases hσ with rfl | rfl <;> simp
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨σ, hσ, fun t ht => ?_⟩
  obtain ⟨r0, hr0, hr0K, htube⟩ := exists_tube h hl (a := min t t1) (b := max t t1)
    (lt_min ht.1 ht1.1) (max_lt ht.2 ht1.2)
  have mt : t ∈ Icc (min t t1) (max t t1) := ⟨min_le_left _ _, le_max_left _ _⟩
  have mt1 : t1 ∈ Icc (min t t1) (max t t1) := ⟨min_le_right _ _, le_max_right _ _⟩
  -- the outer side
  have hO : ∀ r : ℝ, 0 < r → r ≤ r0 → r < |ρ| → cen γ θ t (-(σ * r)) ∉ R := by
    intro r hr hrr hrρ hin
    have habs : |-(σ * r)| = r := by rw [abs_neg, hσa, abs_of_pos hr]
    have h1 := side_const h hR (r := -(σ * r)) (neg_ne_zero.2 (mul_ne_zero hσ0 hr.ne'))
      (fun u hu s hs => htube u hu _ (by rw [habs]; exact hrr) s hs) mt mt1 hin
    refine hout _ ?_ h1
    rw [mem_ball, dist_eq_norm, norm_cen_sub]
    have : -(σ * r) - ρ = σ * (|ρ| - r) := by
      nth_rewrite 1 [hσρ]; ring
    rw [this, hσa, abs_of_pos (by linarith)]
    linarith
  have ev1 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have ev2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < r0 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr0)
  have ev3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < |ρ| :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.2 hρ))
  -- the inner side
  have hI : ∀ r : ℝ, 0 < r → r ≤ r0 → cen γ θ t (σ * r) ∈ R := by
    intro r hr hrr
    by_contra hnot
    have hall : ∀ r' : ℝ, 0 < r' → r' ≤ r → cen γ θ t (σ * r') ∉ R := by
      intro r' hr' hle hin
      -- the disc of radius `r` contains the centre of the disc of radius `r'`
      have habs : |σ * r| = r := by rw [hσa, abs_of_pos hr]
      have hd := cen_not_mem_frontier hR (t := t) (r := σ * r)
        (fun s hs => htube t mt _ (by rw [habs]; exact hrr) s hs)
      have hmem : cen γ θ t (σ * r') ∈ ball (cen γ θ t (σ * r)) |σ * r| := by
        rw [mem_ball, dist_eq_norm, norm_cen_sub, ← mul_sub, hσa, habs, abs_sub_comm,
          abs_of_nonneg (by linarith)]
        linarith
      have := hR.subset_interior (convex_ball _ _).isPreconnected hd hmem hin
        (mem_ball_self (by rw [habs]; exact hr))
      exact hnot (interior_subset this)
    have hchord : segment ℝ (γ L) (γ 0) = {γ 0} := by rw [hl.closed, segment_same]
    have htr : trace γ 0 L ⊆ R := by
      rintro z (⟨s, hs, rfl⟩ | hz)
      · exact hR.subset hs
      · rw [hchord] at hz; rw [mem_singleton_iff.1 hz]; exact hR.subset ⟨le_rfl, hl.L_pos.le⟩
    refine jump_contra h ht.1 ht.2 (fun s hs hne => hl.ne ht hs hne) ?_ ?_
    · rw [hchord, mem_singleton_iff]
      exact (hl.ne ht ⟨le_rfl, hl.L_pos.le⟩ ht.1.ne).symm
    · filter_upwards [ev1, ev2, ev3, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
        with r' h1 h2 h3 h4
      have k1 := W_zero_of_not_mem h hR hl.L_pos.le htr (hall r' h1 h4.le)
      have k2 := W_zero_of_not_mem h hR hl.L_pos.le htr (hO r' h1 h2.le h3)
      rcases hσ with rfl | rfl
      · rw [one_mul] at k1 k2; exact ⟨k1, k2⟩
      · rw [neg_one_mul] at k1 k2; rw [neg_neg] at k2; exact ⟨k2, k1⟩
  filter_upwards [ev1, ev2, ev3] with r h1 h2 h3
  exact ⟨hI r h1 h2.le, hO r h1 h2.le h3⟩

/-- **Step (2).** If `R` contains no disc of radius `1/K`, the largest disc `B_x` in `R` that is
tangent to the curve at `x = γ(t)` has radius less than `1/K` and meets the curve at another
point. -/
lemma exists_disc (h : IsCurve γ θ K) (hl : IsLoop γ L) (hR : IsRegion γ L R)
    (hno : ∀ c, ¬ closedBall c (1 / K) ⊆ R) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ}
    (ht : t ∈ Ioo 0 L) (hside : ∀ᶠ r : ℝ in 𝓝[>] 0, cen γ θ t (σ * r) ∈ R) :
    ∃ r, 0 < r ∧ r < 1 / K ∧ closedBall (cen γ θ t (σ * r)) r ⊆ R ∧
      ∃ u ∈ Icc 0 L, u ≠ t ∧ γ u ∈ closedBall (cen γ θ t (σ * r)) r := by
  have hK := h.K_pos
  have hγ := h.cont
  have hσa : ∀ r : ℝ, |σ * r| = |r| := fun r => by rcases hσ with rfl | rfl <;> simp
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set S : Set ℝ := Icc 0 (1 / K) ∩ {r | ∀ s ∈ Icc 0 L, r ≤ ‖γ s - cen γ θ t (σ * r)‖} with hS
  have hSc : IsCompact S := by
    refine isCompact_Icc.inter_right ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun _ => ?_
    have := (continuous_cen (γ := γ) (θ := θ) t).comp
      (continuous_const.mul continuous_id : Continuous fun r : ℝ => σ * r)
    exact isClosed_le continuous_id (continuous_const.sub this).norm
  obtain ⟨r0, hr0, hr0K, htube⟩ := exists_tube h hl (a := t) (b := t) ht.1 ht.2
  have hr0S : r0 ∈ S := ⟨⟨hr0.le, hr0K.le⟩, fun s hs => by
    have := htube t ⟨le_rfl, le_rfl⟩ (σ * r0) (by rw [hσa, abs_of_pos hr0]) s hs
    rwa [hσa, abs_of_pos hr0] at this⟩
  obtain ⟨r, hrS, hrmax⟩ := hSc.exists_isGreatest ⟨r0, hr0S⟩
  have hr : 0 < r := hr0.trans_le (hrmax hr0S)
  -- discs that satisfy the condition of `S` are contained in `R`
  have hsub : ∀ r ∈ S, 0 < r → closedBall (cen γ θ t (σ * r)) r ⊆ R := by
    intro r hrS hr
    have habs : |σ * r| = r := by rw [hσa, abs_of_pos hr]
    have hd := cen_not_mem_frontier hR (t := t) (r := σ * r)
      (fun s hs => by rw [habs]; exact hrS.2 s hs)
    rw [habs] at hd
    obtain ⟨r', h1, h2, h3⟩ := (hside.and ((show ∀ᶠ r' : ℝ in 𝓝[>] 0, 0 < r' from
      self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)))).exists
    have hmem : cen γ θ t (σ * r') ∈ ball (cen γ θ t (σ * r)) r := by
      have h3 : r' < r := h3
      rw [mem_ball, dist_eq_norm, norm_cen_sub, ← mul_sub, hσa, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      linarith
    have := hR.subset_interior (convex_ball _ _).isPreconnected hd hmem h1
    rw [← closure_ball _ hr.ne']
    exact closure_minimal (this.trans interior_subset) hR.compact.isClosed
  have hrK : r < 1 / K := lt_of_le_of_ne hrS.1.2 fun h0 =>
    hno _ (h0 ▸ hsub r hrS hr)
  refine ⟨r, hr, hrK, hsub r hrS hr, ?_⟩
  by_contra hcon
  push Not at hcon
  -- otherwise we can enlarge the disc
  have hF : IsCompact (Icc 0 L ∩ {u | Real.pi / 2 / K ≤ |u - t|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hpi := Real.pi_pos
  obtain ⟨m, hm, hm'⟩ := hF.exists_forall_le' (f := fun u => ‖γ u - cen γ θ t (σ * r)‖) (a := r)
    (by fun_prop) (by
      rintro u ⟨hu, hut⟩
      have hne : u ≠ t := by
        rintro rfl
        simp only [mem_ofPred_eq, sub_self, abs_zero] at hut
        have : 0 < Real.pi / 2 / K := by positivity
        linarith
      have := hcon u hu hne
      rwa [mem_closedBall, dist_eq_norm, not_le] at this)
  set ε := min ((m - r) / 2) ((1 / K - r) / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (m - r) / 2 := min_le_left _ _
  have hε2 : ε ≤ (1 / K - r) / 2 := min_le_right _ _
  have hnew : r + ε ∈ S := by
    refine ⟨⟨by linarith, by linarith⟩, fun s hs => ?_⟩
    have habs : |σ * (r + ε)| = r + ε := by rw [hσa, abs_of_pos (by linarith)]
    rcases eq_or_ne s t with rfl | hne
    · rw [norm_sub_rev, norm_cen_sub_self, habs]
    by_cases hst : Real.pi / 2 / K ≤ |s - t|
    · have h1 := hm' s ⟨hs, hst⟩
      have h2 := norm_sub_le_norm_sub_add_norm_sub (γ s) (cen γ θ t (σ * (r + ε)))
        (cen γ θ t (σ * r))
      rw [norm_cen_sub, ← mul_sub, hσa, add_sub_cancel_left, abs_of_pos hε0] at h2
      linarith
    · have := lt_dist_cen h hne (r := σ * (r + ε)) ?_ (by rw [habs]; linarith)
      · rw [habs] at this; exact this.le
      · rw [not_le, lt_div_iff₀' hK] at hst; exact hst.le
  linarith [hrmax hnew]

/-- The difference of the powers with respect to two circles is an affine function. -/
lemma power_affine (c c' p q : ℂ) (ρ r a b : ℝ) (hab : a + b = 1) :
    ‖(a • p + b • q) - c‖ ^ 2 - ρ ^ 2 - (‖(a • p + b • q) - c'‖ ^ 2 - r ^ 2) =
      a * (‖p - c‖ ^ 2 - ρ ^ 2 - (‖p - c'‖ ^ 2 - r ^ 2)) +
      b * (‖q - c‖ ^ 2 - ρ ^ 2 - (‖q - c'‖ ^ 2 - r ^ 2)) := by
  obtain rfl : b = 1 - a := by linarith
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, add_re, add_im, real_smul, mul_re,
    mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  ring

/-- **Step (4), geometric part.** Let `x, y` be two points of the closed disc `B` of centre `c`,
and let `x', y'` be two points of the closed disc `B'` of centre `c'`. If `x, y` are not in the
interior of `B'`, if `y'` is not in the interior of `B` and if `x' ∉ B`, the segments `[x, y]` and
`]x', y'[` do not meet: they are on different sides of the radical axis of the two circles. -/
lemma chords_disjoint {c c' x y x' y' : ℂ} {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hx : x ∈ closedBall c ρ) (hy : y ∈ closedBall c ρ) (hx1 : x ∉ ball c' r)
    (hy1 : y ∉ ball c' r) (hx' : x' ∈ closedBall c' r) (hy' : y' ∈ closedBall c' r)
    (hx'1 : x' ∉ closedBall c ρ) (hy'1 : y' ∉ ball c ρ) {m : ℂ} (hm : m ∈ segment ℝ y x)
    (hm' : m ∈ openSegment ℝ y' x') : False := by
  rw [mem_closedBall, dist_eq_norm] at hx hy hx' hy' hx'1
  rw [mem_ball, dist_eq_norm, not_lt] at hx1 hy1 hy'1
  rw [not_le] at hx'1
  have s1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have s3 := pow_le_pow_left₀ (norm_nonneg _) hx' 2
  have s4 := pow_le_pow_left₀ (norm_nonneg _) hy' 2
  have s5 := pow_lt_pow_left₀ hx'1 hρ two_ne_zero
  have s6 := pow_le_pow_left₀ hr hx1 2
  have s7 := pow_le_pow_left₀ hr hy1 2
  have s8 := pow_le_pow_left₀ hρ hy'1 2
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hm
  obtain ⟨a', b', ha', hb', hab', he⟩ := hm'
  have e1 := power_affine c c' y x ρ r a b hab
  have e2 := power_affine c c' y' x' ρ r a' b' hab'
  rw [he] at e2
  have k1 : a * (‖y - c‖ ^ 2 - ρ ^ 2 - (‖y - c'‖ ^ 2 - r ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
  have k2 : b * (‖x - c‖ ^ 2 - ρ ^ 2 - (‖x - c'‖ ^ 2 - r ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb (by linarith)
  have k3 : 0 ≤ a' * (‖y' - c‖ ^ 2 - ρ ^ 2 - (‖y' - c'‖ ^ 2 - r ^ 2)) :=
    mul_nonneg ha'.le (by linarith)
  have k4 : 0 < b' * (‖x' - c‖ ^ 2 - ρ ^ 2 - (‖x' - c'‖ ^ 2 - r ^ 2)) :=
    mul_pos hb' (by linarith)
  linarith

/-- **Step (4).** Let `B ⊆ R` be a closed disc that contains `γ(t₁)` and `γ(t₂)` but not `γ(τ)`,
where `t₁ < τ < t₂`. A disc in `R` tangent to the curve at `γ(τ)` cannot meet the curve outside
the arc `γ([t₁, t₂])`. -/
lemma no_crossing (h : IsCurve γ θ K) (hl : IsLoop γ L) (hR : IsRegion γ L R) {t1 t2 τ : ℝ}
    (h0 : 0 ≤ t1) (h1 : t1 < τ) (h2 : τ < t2) (h3 : t2 ≤ L) {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB : closedBall c ρ ⊆ R) (hx : γ t1 ∈ closedBall c ρ) (hy : γ t2 ∈ closedBall c ρ)
    (hτ : γ τ ∉ closedBall c ρ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {r : ℝ} (hr : 0 < r)
    (hB' : closedBall (cen γ θ τ (σ * r)) r ⊆ R) {u : ℝ} (hu : u ∈ Icc 0 L)
    (hu' : γ u ∈ closedBall (cen γ θ τ (σ * r)) r)
    (hside : ∀ᶠ r : ℝ in 𝓝[>] 0, cen γ θ τ (-(σ * r)) ∉ R) : γ u ∈ γ '' Icc t1 t2 := by
  by_contra hnot
  have h12 : t1 ≤ t2 := h1.le.trans h2.le
  have hsubI : Icc t1 t2 ⊆ Icc 0 L := Icc_subset_Icc h0 h3
  have hτ' : τ ∈ Ioo 0 L := ⟨h0.trans_lt h1, h2.trans_le h3⟩
  have fr : ∀ s ∈ Icc 0 L, γ s ∈ frontier R := fun s hs => by
    rw [hR.frontier_eq]; exact ⟨s, hs, rfl⟩
  have hσa : ∀ r : ℝ, |σ * r| = |r| := fun r => by rcases hσ with rfl | rfl <;> simp
  set c' := cen γ θ τ (σ * r) with hc'
  have hx' : γ τ ∈ closedBall c' r := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hc', norm_cen_sub_self, hσa, abs_of_pos hr]
  have hsegB : segment ℝ (γ t2) (γ t1) ⊆ closedBall c ρ :=
    (convex_closedBall c ρ).segment_subset hy hx
  have htr : trace γ t1 t2 ⊆ R := by
    rintro z (⟨s, hs, rfl⟩ | hz)
    · exact hR.subset (hsubI hs)
    · exact hB (hsegB hz)
  have hτs : γ τ ∉ segment ℝ (γ t2) (γ t1) := fun h => hτ (hsegB h)
  -- `γ(u)` is not on the closed curve
  have hu_tr : γ u ∉ trace γ t1 t2 := by
    rintro (h4 | h4)
    · exact hnot h4
    · rw [← insert_endpoints_openSegment] at h4
      rcases h4 with h4 | h4 | h4
      · exact hnot ⟨t2, ⟨h12, le_rfl⟩, h4.symm⟩
      · exact hnot ⟨t1, ⟨le_rfl, h12⟩, h4.symm⟩
      · by_cases hxy : γ t2 = γ t1
        · rw [hxy, openSegment_same, mem_singleton_iff] at h4
          exact hnot ⟨t1, ⟨le_rfl, h12⟩, h4.symm⟩
        · have h5 := (strictConvex_closedBall ℝ c ρ).openSegment_subset hy hx hxy h4
          have h6 := interior_mono hB h5
          rw [← self_sdiff_frontier] at h6
          exact h6.2 (fr u hu)
  have hcl := (isCompact_trace h t1 t2).isClosed
  -- the integral vanishes at `γ(u)`
  have hWu : W γ θ t1 t2 (γ u) = 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcl.isOpen_compl.mem_nhds hu_tr)
    have h4 : γ u ∈ closure Rᶜ := by
      have := fr u hu
      rw [frontier_eq_closure_inter_closure] at this
      exact this.2
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 h4 ε hε
    rw [W_const h h12 (convex_ball (γ u) ε).isPreconnected (fun z hz => hball hz)
      (mem_ball_self hε) (show z ∈ ball (γ u) ε by rwa [mem_ball, dist_comm])]
    exact W_zero_of_not_mem h hR h12 htr hz
  have hne : γ u ≠ γ τ := fun h4 => hnot ⟨τ, ⟨h1.le, h2.le⟩, h4.symm⟩
  have hopen : openSegment ℝ (γ u) (γ τ) ⊆ ball c' r := by
    have := (strictConvex_closedBall ℝ c' r).openSegment_subset hu' hx' hne
    rwa [interior_closedBall _ hr.ne'] at this
  -- the two chords do not meet
  have hdis : ∀ m ∈ openSegment ℝ (γ u) (γ τ), m ∉ segment ℝ (γ t2) (γ t1) := fun m hm hm' =>
    chords_disjoint hρ hr.le hx hy (not_mem_ball hB' (fr t1 (hsubI ⟨le_rfl, h12⟩)))
      (not_mem_ball hB' (fr t2 (hsubI ⟨h12, le_rfl⟩))) hx' hu' hτ
      (not_mem_ball hB (fr u hu)) hm' hm
  have hballR : ∀ z ∈ ball c' r, z ∉ γ '' Icc t1 t2 := by
    rintro _ hz ⟨s, hs, rfl⟩
    exact not_mem_ball hB' (fr s (hsubI hs)) hz
  -- a connected set that goes from `γ(u)` to the inner side of `γ(τ)` and avoids the closed curve
  have hsegc : IsClosed (segment ℝ (γ t2) (γ t1)) := by
    rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hsegc.isOpen_compl.mem_nhds hτs)
  have hA1 : IsPreconnected (insert (γ u) (openSegment ℝ (γ u) (γ τ))) := by
    refine (convex_openSegment (γ u) (γ τ)).isPreconnected.subset_closure (subset_insert _ _) ?_
    rw [closure_openSegment]
    exact insert_subset (left_mem_segment ℝ _ _) (openSegment_subset_segment ℝ _ _)
  have hA2 : IsPreconnected (ball (γ τ) ε ∩ ball c' r) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  obtain ⟨z, hz1, hz2⟩ : ∃ z ∈ openSegment ℝ (γ u) (γ τ), z ∈ ball (γ τ) ε := by
    have : γ τ ∈ closure (openSegment ℝ (γ u) (γ τ)) := by
      rw [closure_openSegment]; exact right_mem_segment ℝ _ _
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 this ε hε
    exact ⟨z, hz, by rwa [mem_ball, dist_comm]⟩
  have hA := IsPreconnected.union z (mem_insert_of_mem _ hz1) (mem_inter hz2 (hopen hz1)) hA1 hA2
  have hAd : ∀ z ∈ insert (γ u) (openSegment ℝ (γ u) (γ τ)) ∪ ball (γ τ) ε ∩ ball c' r,
      z ∉ trace γ t1 t2 := by
    rintro z ((rfl | hz) | ⟨hz, hz'⟩)
    · exact hu_tr
    · rintro (h4 | h4)
      · exact hballR z (hopen hz) h4
      · exact hdis z hz h4
    · rintro (h4 | h4)
      · exact hballR z hz' h4
      · exact hball hz h4
  refine jump_contra h h1 h2 (fun s hs hne => hl.ne hτ' (hsubI hs) hne) hτs ?_
  filter_upwards [hside, show ∀ᶠ r1 : ℝ in 𝓝[>] 0, 0 < r1 from self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε), mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with r1 g1 g2 g3 g4
  have g3 : r1 < ε := g3
  have g4 : r1 < r := g4
  have k1 : W γ θ t1 t2 (cen γ θ τ (σ * r1)) = 0 := by
    rw [← hWu]
    refine W_const h h12 hA hAd (Or.inr ⟨?_, ?_⟩) (Or.inl (mem_insert _ _))
    · rw [mem_ball, dist_eq_norm, norm_cen_sub_self, hσa, abs_of_pos g2]; exact g3
    · rw [mem_ball, dist_eq_norm, hc', norm_cen_sub, ← mul_sub, hσa, abs_sub_comm,
        abs_of_pos (by linarith)]
      linarith
  have k2 := W_zero_of_not_mem h hR h12 htr g1
  rcases hσ with rfl | rfl
  · rw [one_mul] at k1 k2; exact ⟨k1, k2⟩
  · rw [neg_one_mul] at k1 k2; rw [neg_neg] at k2; exact ⟨k2, k1⟩

/-- The lemma, for a curve given by its tangent angle. Steps (3) and (5) of the proof. -/
theorem exists_disc_radius (h : IsCurve γ θ K) (hl : IsLoop γ L) (hR : IsRegion γ L R) :
    ∃ c, closedBall c (1 / K) ⊆ R := by
  by_contra hno
  push Not at hno
  have hK := h.K_pos
  have hpi := Real.pi_pos
  have hγ := h.cont
  obtain ⟨σ, hσ, hside⟩ := exists_side h hl hR
  have hdisc := fun t (ht : t ∈ Ioo 0 L) => exists_disc h hl hR hno hσ ht
    ((hside t ht).mono fun _ h => h.1)
  choose! ρ hρ0 hρK hρR hρu using hdisc
  have hσa : ∀ r : ℝ, |σ * r| = |r| := fun r => by rcases hσ with rfl | rfl <;> simp
  -- by step (1), a point of the curve in `B_t` is far from `t` along the curve
  have hfar : ∀ t ∈ Ioo 0 L, ∀ s, s ≠ t → γ s ∈ closedBall (cen γ θ t (σ * ρ t)) (ρ t) →
      Real.pi / 2 / K < |s - t| := by
    intro t ht s hne hs
    by_contra hle
    have hp := hρ0 t ht
    have habs : |σ * ρ t| = ρ t := by rw [hσa, abs_of_pos hp]
    have h1 := lt_dist_cen h hne (r := σ * ρ t)
      (by rwa [not_lt, le_div_iff₀' hK] at hle) (by rw [habs]; exact hρK t ht)
    rw [habs] at h1
    rw [mem_closedBall, dist_eq_norm] at hs
    linarith
  -- step (3): the first point of `B_t` on the way from `t` to `s`
  have hfirst : ∀ t ∈ Ioo 0 L, ∀ s ∈ Icc 0 L, s ≠ t →
      γ s ∈ closedBall (cen γ θ t (σ * ρ t)) (ρ t) →
      ∃ v ∈ uIcc t s, v ≠ t ∧ γ v ∈ closedBall (cen γ θ t (σ * ρ t)) (ρ t) ∧
        ∀ w ∈ uIcc t v, w ≠ t → w ≠ v → γ w ∉ closedBall (cen γ θ t (σ * ρ t)) (ρ t) := by
    intro t ht s hs hne hsB
    have hcomp : IsCompact (uIcc t s ∩ ({v | Real.pi / 2 / K ≤ |v - t|} ∩
        γ ⁻¹' closedBall (cen γ θ t (σ * ρ t)) (ρ t))) :=
      isCompact_uIcc.inter_right ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_closedBall.preimage hγ))
    obtain ⟨v, ⟨hv1, hv2, hv3⟩, hvmin⟩ := hcomp.exists_isMinOn
      ⟨s, right_mem_uIcc, (hfar t ht s hne hsB).le, hsB⟩
      (f := fun v => |v - t|) (by fun_prop)
    have hvt : v ≠ t := by
      rintro rfl
      simp only [mem_ofPred_eq, sub_self, abs_zero] at hv2
      have : 0 < Real.pi / 2 / K := by positivity
      linarith
    refine ⟨v, hv1, hvt, hv3, fun w hw hwt hwv hwB => ?_⟩
    have h1 : w ∈ uIcc t s := uIcc_subset_uIcc left_mem_uIcc hv1 hw
    have h2 := isMinOn_iff.1 hvmin w ⟨h1, (hfar t ht w hwt hwB).le, hwB⟩
    rcases le_total t v with h3 | h3
    · rw [uIcc_of_le h3] at hw
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hw.1])] at h2
      exact hwv (le_antisymm hw.2 (by linarith))
    · rw [uIcc_of_ge h3] at hw
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hw.2])] at h2
      exact hwv (le_antisymm (by linarith) hw.1)
  -- a pair `(t, s)`: the arc from `t` to `s` stops at the first point of `B_t`
  let Good : ℝ → ℝ → Prop := fun t s => t ∈ Ioo 0 L ∧ s ∈ Icc 0 L ∧ s ≠ t ∧
    γ s ∈ closedBall (cen γ θ t (σ * ρ t)) (ρ t) ∧
      ∀ w ∈ uIcc t s, w ≠ t → w ≠ s → γ w ∉ closedBall (cen γ θ t (σ * ρ t)) (ρ t)
  -- steps (4) and (5): there is a pair at half the distance
  have hhalf : ∀ t s, Good t s → ∃ t' s', Good t' s' ∧ |s' - t'| ≤ |s - t| / 2 := by
    rintro t s ⟨ht, hs, hne, hsB, hbet⟩
    set τ := (t + s) / 2 with hτ
    have htI : t ∈ Icc 0 L := Ioo_subset_Icc_self ht
    have hmin : min t s < τ ∧ τ < max t s := by
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [min_eq_right h1.le, max_eq_left h1.le]; constructor <;> linarith
      · rw [min_eq_left h1.le, max_eq_right h1.le]; constructor <;> linarith
    have hτI : τ ∈ Ioo 0 L :=
      ⟨(le_min htI.1 hs.1).trans_lt hmin.1, hmin.2.trans_le (max_le htI.2 hs.2)⟩
    have hτB : γ τ ∉ closedBall (cen γ θ t (σ * ρ t)) (ρ t) := by
      refine hbet τ ⟨hmin.1.le, hmin.2.le⟩ (fun h1 => hne ?_) (fun h1 => hne ?_)
      · linarith
      · linarith
    have htB : γ t ∈ closedBall (cen γ θ t (σ * ρ t)) (ρ t) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev, norm_cen_sub_self, hσa,
        abs_of_pos (hρ0 t ht)]
    obtain ⟨u, hu, hut, huB⟩ := hρu τ hτI
    have hends : γ (min t s) ∈ closedBall (cen γ θ t (σ * ρ t)) (ρ t) ∧
        γ (max t s) ∈ closedBall (cen γ θ t (σ * ρ t)) (ρ t) := by
      rcases le_total t s with h1 | h1
      · rw [min_eq_left h1, max_eq_right h1]; exact ⟨htB, hsB⟩
      · rw [min_eq_right h1, max_eq_left h1]; exact ⟨hsB, htB⟩
    obtain ⟨u', hu', hu'u⟩ := no_crossing h hl hR (le_min htI.1 hs.1) hmin.1 hmin.2
      (max_le htI.2 hs.2) (hρ0 t ht).le (hρR t ht) hends.1 hends.2 hτB hσ (hρ0 τ hτI) (hρR τ hτI)
      hu huB ((hside τ hτI).mono fun _ h => h.2)
    have hu'I : u' ∈ Icc 0 L :=
      ⟨(le_min htI.1 hs.1).trans hu'.1, hu'.2.trans (max_le htI.2 hs.2)⟩
    have hu'τ : u' ≠ τ := by
      rintro rfl
      exact hl.ne hτI hu hut hu'u.symm
    rw [← hu'u] at huB
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := hfirst τ hτI u' hu'I hu'τ huB
    have hvI : v ∈ Icc 0 L :=
      (convex_Icc 0 L).ordConnected.uIcc_subset (Ioo_subset_Icc_self hτI) hu'I hv1
    refine ⟨τ, v, ⟨hτI, hvI, hv2, hv3, hv4⟩, ?_⟩
    have h1 : |v - τ| ≤ |u' - τ| := abs_sub_left_of_mem_uIcc hv1
    refine h1.trans ?_
    rcases le_total t s with h2 | h2
    · rw [min_eq_left h2, max_eq_right h2] at hu'
      rw [abs_of_nonneg (sub_nonneg.2 h2), abs_le]
      constructor <;> linarith [hu'.1, hu'.2]
    · rw [min_eq_right h2, max_eq_left h2] at hu'
      rw [abs_of_nonpos (sub_nonpos.2 h2), abs_le]
      constructor <;> linarith [hu'.1, hu'.2]
  -- "The lengths tend to 0, but they are all larger than `π/(2K)`, a contradiction."
  have hstart : ∃ t s, Good t s := by
    have hL := hl.L_pos
    have ht : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
    obtain ⟨u, hu, hut, huB⟩ := hρu _ ht
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := hfirst _ ht u hu hut huB
    exact ⟨_, v, ht, (convex_Icc 0 L).ordConnected.uIcc_subset (Ioo_subset_Icc_self ht) hu hv1,
      hv2, hv3, hv4⟩
  obtain ⟨t0, s0, hg0⟩ := hstart
  have hiter : ∀ n : ℕ, ∃ t s, Good t s ∧ |s - t| ≤ |s0 - t0| / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨t0, s0, hg0, by simp⟩
    | succ n ih =>
      obtain ⟨t, s, hg, hle⟩ := ih
      obtain ⟨t', s', hg', hle'⟩ := hhalf t s hg
      refine ⟨t', s', hg', hle'.trans ?_⟩
      rw [pow_succ, ← div_div]
      linarith
  have hδ : 0 < Real.pi / 2 / K := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|s0 - t0| / (Real.pi / 2 / K)) one_lt_two
  obtain ⟨t, s, ⟨ht, -, hne, hsB, -⟩, hle⟩ := hiter n
  have h1 := hfar t ht s hne hsB
  rw [div_lt_iff₀ hδ] at hn
  have h2 : |s0 - t0| / 2 ^ n < Real.pi / 2 / K := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- **Lemma A.1** (label `le:loop`). Let `γ` be a simple closed plane curve that is `C²` up to its
ends, except for a corner of arbitrary angle at one point `γ(0) = γ(L)`. If its curvature is at
most `K`, the closed region `R` bounded by `γ` contains a disc of radius `1/K`.

The curve is parametrised by arc length, `T` is its unit tangent vector, and `T'` its derivative,
so `‖T' t‖` is the curvature. The three hypotheses on `R` say that `R` is the closed region bounded
by the curve; the Jordan curve theorem provides such a region. -/
theorem loop_contains_disc {γ T T' : ℝ → ℂ} {K L : ℝ} {R : Set ℂ} (hK : 0 < K) (hL : 0 < L)
    (hγ : ∀ t ∈ Icc 0 L, HasDerivWithinAt γ (T t) (Icc 0 L) t)
    (hT : ∀ t ∈ Icc 0 L, HasDerivWithinAt T (T' t) (Icc 0 L) t)
    (hT' : ContinuousOn T' (Icc 0 L)) (hunit : ∀ t ∈ Icc 0 L, ‖T t‖ = 1)
    (hcurv : ∀ t ∈ Icc 0 L, ‖T' t‖ ≤ K) (hclosed : γ L = γ 0) (hsimple : InjOn γ (Ico 0 L))
    (hR : IsCompact R) (hbound : frontier R = γ '' Icc 0 L) (hext : IsPreconnected Rᶜ) :
    ∃ c, closedBall c (1 / K) ⊆ R := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hTc : ContinuousOn T (Icc 0 L) := fun t ht => (hT t ht).continuousWithinAt
  -- the signed curvature
  let κ : ℝ → ℝ := fun t => (T' t * (starRingEnd ℂ) (T t)).im
  have hκc : ContinuousOn κ (Icc 0 L) :=
    continuous_im.comp_continuousOn (hT'.mul (continuous_conj.comp_continuousOn hTc))
  have hκ : ∀ t ∈ Icc 0 L, T' t = κ t * I * T t := by
    intro t ht
    have h1 := (hT t ht).norm_sq
    have h2 : HasDerivWithinAt (fun s => ‖T s‖ ^ 2) 0 (Icc 0 L) t :=
      (hasDerivWithinAt_const t (Icc 0 L) (1 : ℝ)).congr (fun s hs => by rw [hunit s hs, one_pow])
        (by rw [hunit t ht, one_pow])
    have h3 := (uniqueDiffOn_Icc hL t ht).eq_deriv _ h1 h2
    rw [Complex.inner] at h3
    have h4 : T' t * (starRingEnd ℂ) (T t) = κ t * I := by
      apply Complex.ext
      · simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self]
        simp only [mul_re] at h3
        linarith
      · simp [κ]
    have h5 : (starRingEnd ℂ) (T t) * T t = 1 := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, hunit t ht]; simp
    calc T' t = T' t * ((starRingEnd ℂ) (T t) * T t) := by rw [h5, mul_one]
      _ = κ t * I * T t := by rw [← mul_assoc, h4]
  let κ' : ℝ → ℝ := fun t => κ (projIcc 0 L hL.le t)
  have hκ'c : Continuous κ' :=
    hκc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun t => (projIcc 0 L hL.le t).property
  have hκ'e : ∀ t ∈ Icc 0 L, κ' t = κ t := fun t ht => by
    simp only [κ', projIcc_of_mem hL.le ht]
  have hκ'K : ∀ t, |κ' t| ≤ K := fun t => by
    have h1 := (projIcc 0 L hL.le t).property
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, hunit _ h1, mul_one]
    exact hcurv _ h1
  -- the tangent angle and the extended curve
  let θ : ℝ → ℝ := fun t => arg (T 0) + ∫ s in (0 : ℝ)..t, κ' s
  have hθ : ∀ t, HasDerivAt θ (κ' t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hκ'c.intervalIntegrable _ _)
      hκ'c.aestronglyMeasurable.stronglyMeasurableAtFilter hκ'c.continuousAt).const_add _
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  have htc : Continuous (tang θ) := by unfold tang; fun_prop
  let γ' : ℝ → ℂ := fun t => γ 0 + ∫ s in (0 : ℝ)..t, tang θ s
  have hcurve : IsCurve γ' θ K := by
    refine ⟨hK, fun t => (intervalIntegral.integral_hasDerivAt_right (htc.intervalIntegrable _ _)
      htc.aestronglyMeasurable.stronglyMeasurableAtFilter htc.continuousAt).const_add _,
      fun s t => ?_⟩
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := θ) (C := K) (x := t)
      (y := s) (fun x _ => (hθ x).hasDerivWithinAt) (fun x _ => hκ'K x) (mem_univ _) (mem_univ _)
    simpa [Real.norm_eq_abs] using this
  have hθ0 : θ 0 = arg (T 0) := by simp [θ]
  have hTeq : ∀ t ∈ Icc 0 L, T t = tang θ t := by
    have hexp : ∀ t, HasDerivAt (fun t => cexp (-(θ t * I))) (-(κ' t * I) * cexp (-(θ t * I))) t :=
      fun t => (((hθ t).ofReal_comp.mul_const I).neg.cexp).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
    have hconst := constant_of_has_deriv_right_zero (a := 0) (b := L)
      (f := fun t => T t * cexp (-(θ t * I)))
      (hTc.mul (by fun_prop)) (fun t ht => by
        have h1 := ((hT t (Ico_subset_Icc_self ht)).mul (hexp t).hasDerivWithinAt)
        have h2 : HasDerivWithinAt (fun t => T t * cexp (-(θ t * I))) 0 (Icc 0 L) t := by
          refine h1.congr_deriv ?_
          rw [hκ t (Ico_subset_Icc_self ht), hκ'e t (Ico_subset_Icc_self ht)]; ring
        exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    intro t ht
    have h1 := hconst t ht
    have h2 : T 0 * cexp (-(θ 0 * I)) = 1 := by
      have h3 := norm_mul_exp_arg_mul_I (T 0)
      rw [hunit 0 h0L, ofReal_one, one_mul] at h3
      rw [hθ0]
      nth_rewrite 1 [← h3]
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [h2] at h1
    unfold tang
    calc T t = T t * (cexp (-(θ t * I)) * cexp (θ t * I)) := by
          rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ = cexp (θ t * I) := by rw [← mul_assoc, h1, one_mul]
  have hγeq : ∀ t ∈ Icc 0 L, γ t = γ' t := by
    have hγ'0 : γ' 0 = γ 0 := by simp [γ']
    have hconst := constant_of_has_deriv_right_zero (a := 0) (b := L) (f := fun t => γ t - γ' t)
      (fun t ht => ((hγ t ht).continuousWithinAt).sub (hcurve.cont.continuousWithinAt))
      (fun t ht => by
        have h1 := (hγ t (Ico_subset_Icc_self ht)).sub (hcurve.der t).hasDerivWithinAt
        rw [hTeq t (Ico_subset_Icc_self ht), sub_self] at h1
        exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    intro t ht
    have h1 := hconst t ht
    rw [hγ'0, sub_self] at h1
    exact sub_eq_zero.1 h1
  have hloop : IsLoop γ' L := by
    refine ⟨hL, ?_, fun s hs t ht hst => ?_⟩
    · rw [← hγeq L ⟨hL.le, le_rfl⟩, ← hγeq 0 h0L, hclosed]
    · rw [← hγeq s (Ico_subset_Icc_self hs), ← hγeq t (Ico_subset_Icc_self ht)] at hst
      exact hsimple hs ht hst
  exact exists_disc_radius hcurve hloop ⟨hR, by rw [hbound]; exact image_congr hγeq, hext⟩

end HenonNewhouse.Loop
