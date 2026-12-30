import Mathlib

/-!
# Two elementary lemmas on functions of one variable

* `growth`: a lower bound for the derivative gives a quadratic lower bound for the function.
* `convex_min`: a function whose second derivative is between two constants, the first one
  positive, and whose first derivative at `0` is small, has an interior minimum and is quadratic
  there. This is the sentence "Since `Δ'' > 0`, this critical point is the minimum" in the proof of
  Lemma `le:M`(a).
-/

open Set

namespace RosslerNewhouse.Convex

lemma mono_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) (h : ∀ t ∈ Icc a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b)
    (fun t ht => (hf t ht).continuousWithinAt) (fun t ht => ?_)
    (fun t ht => h t (interior_subset ht))
  exact (hf t (interior_subset ht)).mono interior_subset

/-- If `f'(t) - m (t - c)` has the sign of `t - c`, then `f(t) - f(c) ≥ (m/2) (t - c)²`. The number
`m` can be negative. -/
lemma growth {f f' : ℝ → ℝ} {a b c m : ℝ} (hc : c ∈ Icc a b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (h1 : ∀ t ∈ Icc a b, c ≤ t → m * (t - c) ≤ f' t)
    (h2 : ∀ t ∈ Icc a b, t ≤ c → f' t ≤ m * (t - c)) {t : ℝ} (ht : t ∈ Icc a b) :
    m / 2 * (t - c) ^ 2 ≤ f t - f c := by
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t => f t - m / 2 * (t - c) ^ 2)
      (f' x - m * (x - c)) (Icc a b) x := by
    intro x hx
    have h3 : HasDerivAt (fun t : ℝ => m / 2 * (t - c) ^ 2) (m * (x - c)) x := by
      have := (((hasDerivAt_id x).sub_const c).pow 2).const_mul (m / 2)
      exact this.congr_deriv (by simp only [id]; ring)
    exact (hf x hx).sub h3.hasDerivWithinAt
  rcases le_total c t with hct | hct
  · have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
    have h3 := mono_of_deriv (fun x hx => (hd x (hsub hx)).mono hsub)
      (fun x hx => sub_nonneg.2 (h1 x (hsub hx) hx.1))
    have h4 := h3 ⟨le_rfl, hc.2⟩ ⟨hct, ht.2⟩ hct
    simp only [sub_self] at h4
    linarith
  · have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
    have h3 := mono_of_deriv (fun x hx => ((hd x (hsub hx)).mono hsub).neg)
      (fun x hx => by have := h2 x (hsub hx) hx.2; linarith)
    have h4 := h3 ⟨ht.1, hct⟩ ⟨hc.1, le_rfl⟩ hct
    simp only [Pi.neg_apply, sub_self] at h4
    linarith

/-- If `f'' ∈ [m₁, m₂]` on `[-ρ, ρ]`, `m₁ > 0`, and `|f'(0)| < d ≤ m₁ ρ`, then `f` has its minimum
at a point `c` with `|c| < d/m₁`, where `f'(c) = 0`, and `f` is quadratic at `c`. -/
theorem convex_min {f f' f'' : ℝ → ℝ} {ρ m₁ m₂ d : ℝ} (hm : 0 < m₁) (hd : 0 < d) (hdρ : d ≤ m₁ * ρ)
    (hf : ∀ t ∈ Icc (-ρ) ρ, HasDerivWithinAt f (f' t) (Icc (-ρ) ρ) t)
    (hf' : ∀ t ∈ Icc (-ρ) ρ, HasDerivWithinAt f' (f'' t) (Icc (-ρ) ρ) t)
    (h1 : ∀ t ∈ Icc (-ρ) ρ, m₁ ≤ f'' t) (h2 : ∀ t ∈ Icc (-ρ) ρ, f'' t ≤ m₂) (h0 : |f' 0| < d) :
    ∃ c, |c| < d / m₁ ∧ f' c = 0 ∧ ∀ t ∈ Icc (-ρ) ρ,
      m₁ / 2 * (t - c) ^ 2 ≤ f t - f c ∧ f t - f c ≤ m₂ / 2 * (t - c) ^ 2 := by
  have hq : 0 < d / m₁ := div_pos hd hm
  have hqρ : d / m₁ ≤ ρ := by rw [div_le_iff₀ hm]; linarith
  have mono1 : MonotoneOn (fun t => f' t - m₁ * t) (Icc (-ρ) ρ) := by
    refine mono_of_deriv (f' := fun t => f'' t - m₁) (fun t ht => ?_)
      fun t ht => sub_nonneg.2 (h1 t ht)
    have h3 : HasDerivAt (fun t : ℝ => m₁ * t) m₁ t := by
      simpa using (hasDerivAt_id t).const_mul m₁
    exact (hf' t ht).sub h3.hasDerivWithinAt
  have mono2 : MonotoneOn (fun t => m₂ * t - f' t) (Icc (-ρ) ρ) := by
    refine mono_of_deriv (f' := fun t => m₂ - f'' t) (fun t ht => ?_)
      fun t ht => sub_nonneg.2 (h2 t ht)
    have h3 : HasDerivAt (fun t : ℝ => m₂ * t) m₂ t := by
      simpa using (hasDerivAt_id t).const_mul m₂
    exact h3.hasDerivWithinAt.sub (hf' t ht)
  have i0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, by linarith⟩
  have i1 : d / m₁ ∈ Icc (-ρ) ρ := ⟨by linarith, hqρ⟩
  have i2 : -(d / m₁) ∈ Icc (-ρ) ρ := ⟨by linarith, by linarith⟩
  rw [abs_lt] at h0
  have e : m₁ * (d / m₁) = d := by field_simp
  have p1 : 0 < f' (d / m₁) := by
    have := mono1 i0 i1 hq.le
    simp only at this
    rw [e] at this; linarith
  have p2 : f' (-(d / m₁)) < 0 := by
    have := mono1 i2 i0 (by linarith)
    simp only [mul_neg] at this
    rw [e] at this; linarith
  have hsub : Icc (-(d / m₁)) (d / m₁) ⊆ Icc (-ρ) ρ := Icc_subset_Icc (by linarith) hqρ
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (by linarith)
    (fun t ht => ((hf' t (hsub ht)).continuousWithinAt).mono hsub) ⟨p2.le, p1.le⟩
  have hcI := hsub hc
  have hc1 : c ≠ d / m₁ := by rintro rfl; linarith
  have hc2 : c ≠ -(d / m₁) := by rintro rfl; linarith
  refine ⟨c, abs_lt.2 ⟨lt_of_le_of_ne hc.1 (Ne.symm hc2), lt_of_le_of_ne hc.2 hc1⟩, hc0,
    fun t ht => ⟨?_, ?_⟩⟩
  · refine growth hcI hf (fun x hx hcx => ?_) (fun x hx hcx => ?_) ht
    · have := mono1 hcI hx hcx; simp only at this; linarith
    · have := mono1 hx hcI hcx; simp only at this; linarith
  · have h3 := growth (f := fun t => -f t) (f' := fun t => -f' t) (m := -m₂) hcI
      (fun x hx => (hf x hx).neg) (fun x hx hcx => ?_) (fun x hx hcx => ?_) ht
    · linarith
    · have := mono2 hcI hx hcx; simp only at this; linarith
    · have := mono2 hx hcI hcx; simp only at this; linarith

end RosslerNewhouse.Convex
