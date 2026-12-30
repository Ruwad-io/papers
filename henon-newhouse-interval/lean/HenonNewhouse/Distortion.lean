import HenonNewhouse.Parabola
import HenonNewhouse.Recursion

/-!
# Distortion estimates

This file proves the analytic parts of Section 8, "Distortion" (label `sec:dist`): equation (7)
(label `eq:len`), Lemma 8.2 (`le:between`), equation (9) (`eq:Lk`), the consequences of Lemma 8.4
(`le:A`), the length estimates in Steps 2 and 3 of the proof of Lemma 8.7 (`le:Gamma`), Lemma 8.8
(`le:alpha`), Lemma 8.9 (`le:gamma`), the assembly of Proposition 8.10 (`pr:rec`), and equation (10)
(`eq:old`). The "window case" and the "far case" are the two cases of Lemma 8.6 (`le:cases`).

*Setting.* An arc of a leaf is parametrised by the length `t` at the later time `m_{k-1}`, on an
interval `[a, b]`. For the point with parameter `t`, `s t` is its distance to the fold `c_k` at the
earlier time `m_k`, `z t = s · (stretch)`, and `A t` is the derivative of the logarithm of the
stretch with respect to `t`. The definitions give `ds/dt = s/z` and `dz/dt = 1 + zA`, and the
stretch is `z/s`.
-/

open Set MeasureTheory intervalIntegral

namespace HenonNewhouse.Distortion

open Recursion Parabola

/-! ### Monotone functions -/

lemma mono_of_deriv {F F' : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc a b) t)
    (h : ∀ t ∈ Icc a b, 0 ≤ F' t) : MonotoneOn F (Icc a b) := by
  have hd : ∀ t ∈ interior (Icc a b), HasDerivAt F (F' t) t := fun t ht =>
    (hF t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t ht => (hF t ht).continuousWithinAt)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(hd t ht).deriv]
  exact h t (interior_subset ht)

/-! ### Lengths -/

/-- **Equation (7)** (label `eq:len`). "By (C8) the stretch from `m_k` to `m_{k-1}` of the point at
distance `s` from `c_k` is at least `2.8 s Θ`. Hence
`|W_{m_{k-1}}| ≥ 1.4 Θ (β_k² - α_k²) ≥ 1.4 Θ |W_{m_k}|²`." Here `T x` is the abscissa at time
`m_{k-1}` of the point at distance `x`, and `g` the stretch. -/
theorem length_ge {T g : ℝ → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hT : ∀ x ∈ Icc α β, HasDerivWithinAt T (g x) (Icc α β) x)
    (hg : ∀ x ∈ Icc α β, 2.8 * x * Theta ≤ g x) :
    1.4 * Theta * (β ^ 2 - α ^ 2) ≤ T β - T α ∧
      1.4 * Theta * (β - α) ^ 2 ≤ 1.4 * Theta * (β ^ 2 - α ^ 2) := by
  have h := mono_of_deriv (F := fun x => T x - 1.4 * Theta * x ^ 2)
    (F' := fun x => g x - 1.4 * Theta * (2 * x)) (a := α) (b := β)
    (fun x hx => ((hT x hx).sub (((hasDerivAt_pow 2 x).hasDerivWithinAt).const_mul
      (1.4 * Theta))).congr_deriv (by norm_num))
    (fun x hx => by have := hg x hx; linarith)
    (left_mem_Icc.2 hαβ) (right_mem_Icc.2 hαβ) hαβ
  simp only at h
  have hE : (0 : ℝ) < 1.4 * Theta := by norm_num [Theta]
  refine ⟨by linarith, mul_le_mul_of_nonneg_left ?_ hE.le⟩
  nlinarith

/-- **Lemma 8.2** (label `le:between`). The arc `W_m` is the interval `[α, β]` of distances to the
fold of a line. "As `W` is not at a passage, some points of `W_m` are at distance larger than `d₀`
from the fold. Let `W'` be the part of `W_m` at a distance in `[1.7e-4, 2.995e-4]`. ... By (C3)
their vectors grow by a factor at least 5 ... Hence `|W'| ≤ w/5`." The conclusion is that all points
are at distance at least `2.76e-4`, and `|D| ≥ 0.933 · 2.76e-4 ≥ 2.57e-4`. -/
theorem between {α β : ℝ} (hβ : d0 < β)
    (hW' : min β 2.995e-4 - max α 1.7e-4 ≤ w / 5) :
    2.76e-4 ≤ α ∧ ∀ d ∈ Icc α β, ∀ D : ℝ, 0.933 * d ≤ D → 2.57e-4 ≤ D := by
  have h1 : 2.76e-4 ≤ α := by
    rw [min_eq_right (by unfold d0 at hβ; norm_num at hβ ⊢; linarith)] at hW'
    rcases le_total α 1.7e-4 with h | h
    · rw [max_eq_right h] at hW'
      norm_num [w] at hW'
    · rw [max_eq_left h] at hW'
      norm_num [w] at hW' ⊢
      linarith
  refine ⟨h1, fun d hd D hD => ?_⟩
  have := hd.1
  norm_num at h1 hD ⊢
  linarith

/-- The other numbers in the proof of Lemma 8.2 (`le:between`): "There `1.58e-4 ≤ |D| ≤ 3.2e-4`,
because `1.067 · 2.995e-4 < 3.2e-4`", "`w/5 ≤ 2.31e-5`", "`1.295e-4`" and
"`2.995e-4 - 2.31e-5 ≥ 2.76e-4`". -/
theorem between_numbers : (1.58e-4 : ℝ) ≤ 0.933 * 1.7e-4 ∧ (1.067 * 2.995e-4 : ℝ) < 3.2e-4 ∧
    w / 5 ≤ 2.31e-5 ∧ (2.995e-4 - 1.7e-4 : ℝ) = 1.295e-4 ∧
    (2.76e-4 : ℝ) ≤ 2.995e-4 - 2.31e-5 ∧ (2.57e-4 : ℝ) ≤ 0.933 * 2.76e-4 := by
  norm_num [w]

/-! ### The derivative of the stretch -/

/-- The setting described at the top of the file, on the interval `[a, b]`. -/
structure Step (a b : ℝ) (s z A : ℝ → ℝ) : Prop where
  /-- Distances to the fold are positive. -/
  s_pos : ∀ t ∈ Icc a b, 0 < s t
  /-- The stretch is positive. -/
  z_pos : ∀ t ∈ Icc a b, 0 < z t
  /-- "`ds/s = dt/z`". -/
  ds : ∀ t ∈ Icc a b, HasDerivWithinAt s (s t / z t) (Icc a b) t
  /-- "`dz = (1 + zA) dt`". -/
  dz : ∀ t ∈ Icc a b, HasDerivWithinAt z (1 + z t * A t) (Icc a b) t

/-- The conclusion of Lemma 8.4 (label `le:A`), equation (8) (label `eq:A`): "`A = A₁ + R`,
`|z A₁ - 1| ≤ 0.3`, `|R| ≤ r`", with `r = 80` or `r = 96`. It is a hypothesis here. -/
def BoundA (r z A : ℝ) : Prop := ∃ A₁ R, A = A₁ + R ∧ |z * A₁ - 1| ≤ 0.3 ∧ |R| ≤ r

lemma BoundA.abs_A_le {r z A : ℝ} (hz : 0 < z) (h : BoundA r z A) : |A| ≤ 1.3 / z + r := by
  obtain ⟨A₁, R, rfl, h1, h2⟩ := h
  have h3 : |A₁| ≤ 1.3 / z := by
    rw [le_div_iff₀ hz]
    obtain ⟨h4, h5⟩ := abs_le.1 h1
    rcases abs_cases A₁ with ⟨h6, -⟩ | ⟨h6, h7⟩
    · rw [h6]; norm_num at h5 ⊢; linarith
    · rw [h6]; norm_num at h4 ⊢; nlinarith
  exact (abs_add_le _ _).trans (add_le_add h3 h2)

/-- "`1 + zA ≤ 2.3 + r z`" and "`1 + zA ≥ 1.7 - r z`". -/
lemma BoundA.dz {r z A : ℝ} (hz : 0 < z) (h : BoundA r z A) :
    1.7 - r * z ≤ 1 + z * A ∧ 1 + z * A ≤ 2.3 + r * z := by
  obtain ⟨A₁, R, rfl, h1, h2⟩ := h
  obtain ⟨h4, h5⟩ := abs_le.1 h1
  obtain ⟨h6, h7⟩ := abs_le.1 h2
  norm_num at h4 h5 ⊢
  constructor <;> nlinarith

section step

variable {a b : ℝ} {s z A : ℝ → ℝ}

lemma Step.dlog_s (h : Step a b s z A) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => Real.log (s t)) (1 / z t) (Icc a b) t :=
  ((h.ds t ht).log (h.s_pos t ht).ne').congr_deriv (by
    have := h.s_pos t ht
    field_simp)

lemma Step.dlog_z (h : Step a b s z A) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => Real.log (z t)) (1 / z t + A t) (Icc a b) t :=
  ((h.dz t ht).log (h.z_pos t ht).ne').congr_deriv (by
    have := h.z_pos t ht
    field_simp)

lemma Step.sub (h : Step a b s z A) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    Step a' b' s z A := by
  have hs : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact ⟨fun t ht => h.s_pos t (hs ht), fun t ht => h.z_pos t (hs ht),
    fun t ht => (h.ds t (hs ht)).mono hs, fun t ht => (h.dz t (hs ht)).mono hs⟩

/-- **Equation (9)** (label `eq:Lk`): `L_k = ∫ dt/z`. -/
theorem Lk_eq_integral (h : Step a b s z A) (hab : a ≤ b) (hz : ContinuousOn z (Icc a b)) :
    Real.log (s b / s a) = ∫ t in a..b, 1 / z t := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  rw [integral_eq_sub_of_hasDerivAt_of_le hab (f := fun t => Real.log (s t))
    (fun t ht => (h.dlog_s ht).continuousWithinAt)
    (fun t ht => (h.dlog_s (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)),
    Real.log_div (h.s_pos b (right_mem_Icc.2 hab)).ne' (h.s_pos a (left_mem_Icc.2 hab)).ne']
  refine ContinuousOn.intervalIntegrable ?_
  rw [hu]
  exact continuousOn_const.div hz fun t ht => (h.z_pos t ht).ne'

/-- "`L_k ≤ w'/1.084e-3`": if `z ≥ z₀` on the arc, then `L_k ≤ (b - a)/z₀`. -/
theorem Lk_le (h : Step a b s z A) (hab : a ≤ b) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hz : ∀ t ∈ Icc a b, z₀ ≤ z t) : Real.log (s b / s a) ≤ (b - a) / z₀ := by
  have h1 := mono_of_deriv (F := fun t => t / z₀ - Real.log (s t))
    (F' := fun t => 1 / z₀ - 1 / z t) (a := a) (b := b)
    (fun t ht => ((hasDerivWithinAt_id t _).div_const z₀).sub (h.dlog_s ht))
    (fun t ht => sub_nonneg.2 (one_div_le_one_div_of_le hz₀ (hz t ht)))
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only at h1
  rw [Real.log_div (h.s_pos b (right_mem_Icc.2 hab)).ne' (h.s_pos a (left_mem_Icc.2 hab)).ne',
    sub_div]
  linarith

lemma Lk_nonneg (h : Step a b s z A) (hab : a ≤ b) : 0 ≤ Real.log (s b / s a) := by
  have h1 := mono_of_deriv (F := fun t => Real.log (s t)) (F' := fun t => 1 / z t)
    (a := a) (b := b) (fun t ht => h.dlog_s ht)
    (fun t ht => (one_div_pos.2 (h.z_pos t ht)).le)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  rw [Real.log_div (h.s_pos b (right_mem_Icc.2 hab)).ne' (h.s_pos a (left_mem_Icc.2 hab)).ne']
  exact sub_nonneg.2 h1

/-- **Equation (10)** (label `eq:old`). "By Lemma `le:A`, applied to the points of `W`, and `eq:Lk`,
the loss of the step `k` is at most `∫ |A| dt ≤ 1.3 L_k + 80 |W_{m_{k-1}}|`." The loss is the
variation of the logarithm of the stretch `z/s`. -/
theorem loss_le (h : Step a b s z A) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ t ∈ Icc a b, BoundA r (z t) (A t)) {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
    |Real.log (z t / s t) - Real.log (z t' / s t')| ≤
      1.3 * Real.log (s b / s a) + r * (b - a) := by
  wlog htt : t' ≤ t generalizing t t'
  · rw [abs_sub_comm]
    exact this ht' ht (le_of_not_ge htt)
  have hab : a ≤ b := ht.1.trans ht.2
  have key : ∀ σ : ℝ, |σ| ≤ 1 → MonotoneOn (fun t => 1.3 * Real.log (s t) + r * t +
      σ * (Real.log (z t) - Real.log (s t))) (Icc a b) := by
    intro σ hσ
    refine mono_of_deriv (F' := fun t => 1.3 * (1 / z t) + r * 1 + σ * (1 / z t + A t - 1 / z t))
      (fun t ht => ((((h.dlog_s ht).const_mul 1.3).add
        ((hasDerivWithinAt_id t _).const_mul r))).add
        (((h.dlog_z ht).sub (h.dlog_s ht)).const_mul σ)) fun t ht => ?_
    have h1 := (hA t ht).abs_A_le (h.z_pos t ht)
    have h2 : -|A t| ≤ σ * A t := by
      have h3 : |σ * A t| ≤ |A t| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hσ
      linarith [neg_abs_le (σ * A t)]
    have e : 1 / z t + A t - 1 / z t = A t := by ring
    have e' : 1.3 * (1 / z t) = 1.3 / z t := by ring
    simp only [e, e']
    linarith
  have hlog : ∀ u ∈ Icc a b, Real.log (z u / s u) = Real.log (z u) - Real.log (s u) := fun u hu =>
    Real.log_div (h.z_pos u hu).ne' (h.s_pos u hu).ne'
  have hs := mono_of_deriv (F := fun t => Real.log (s t)) (F' := fun t => 1 / z t)
    (a := a) (b := b) (fun t ht => h.dlog_s ht) (fun t ht => (one_div_pos.2 (h.z_pos t ht)).le)
  have h1 := key 1 (by simp) ht' ht htt
  have h2 := key (-1) (by simp) ht' ht htt
  have h3 := hs ht (right_mem_Icc.2 hab) ht.2
  have h4 := hs (left_mem_Icc.2 hab) ht' ht'.1
  simp only at h1 h2 h3 h4
  have h5 : r * (t - t') ≤ r * (b - a) :=
    mul_le_mul_of_nonneg_left (by linarith [ht.2, ht'.1]) hr
  rw [hlog t ht, hlog t' ht',
    Real.log_div (h.s_pos b (right_mem_Icc.2 hab)).ne' (h.s_pos a (left_mem_Icc.2 hab)).ne',
    abs_le]
  constructor <;> linarith

/-- **Proof of `(B_k)` in the far case.** "By Lemma `le:A` the loss is at most
`∫_W |A| dt ≤ w'(1.3/1.084e-3 + 80) ≤ 0.148 ≤ R_k`." -/
theorem loss_far (h : Step a b s z A) {k : ℕ} (hk : k ∈ Finset.Icc 1 3) (hw : b - a ≤ w)
    (hz : ∀ t ∈ Icc a b, 1.084e-3 ≤ z t) (hA : ∀ t ∈ Icc a b, BoundA 80 (z t) (A t)) {t t' : ℝ}
    (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
    |Real.log (z t / s t) - Real.log (z t' / s t')| ≤ R k := by
  have hab : a ≤ b := ht.1.trans ht.2
  have h1 := loss_le h (by norm_num) hA ht ht'
  have h2 := Lk_le h hab (by norm_num) hz
  obtain ⟨h3, h4⟩ := loss_far_le hk hw
  refine h1.trans (le_trans ?_ (h3.trans h4))
  have e : (b - a) * (1.3 / 1.084e-3 + 80) = 1.3 * ((b - a) / 1.084e-3) + 80 * (b - a) := by ring
  rw [e]
  gcongr

end step

/-! ### Lemma 8.7 (label `le:Gamma`): the length estimates of Steps 2 and 3 -/

/-- "At time `m_{k-1}` we have `|D| ≤ 1.067 d₀ + 1.10 · 3.7 w < 8.4e-4` on the healthy part of `Γ`
next to `W`." -/
theorem D_lt_on_Gamma : 1.067 * d0 + 1.10 * (3.7 * w) < 8.4e-4 := by norm_num [d0, w]

/-- The remark after (C3), the arithmetic: a block starts at `1.5e-4 ≤ |D| ≤ 1e-3` and no later
block starts at `|D| < 1.5e-4`. "Then at each later arrival at `|D| < 1e-3` the vector is at least 9
times the one at the start. Indeed, the factor is at least 20 if the arrival is in the same block.
Otherwise it is at least 5 when the point leaves `Z`, and at least `1.89` on the trip, by (C2)(2).
The later blocks and trips do not shorten the vector." -/
theorem nine_le {g : ℝ}
    (h : 20 ≤ g ∨ ∃ g₁ g₂ g₃ : ℝ, 5 ≤ g₁ ∧ 1.89 ≤ g₂ ∧ 1 ≤ g₃ ∧ g = g₁ * g₂ * g₃) : 9 ≤ g := by
  rcases h with h | ⟨g₁, g₂, g₃, h1, h2, h3, rfl⟩
  · linarith
  · have h4 : 5 * 1.89 ≤ g₁ * g₂ := mul_le_mul h1 h2 (by norm_num) (by linarith)
    norm_num at h4
    nlinarith

/-- **Lemma 8.7** (label `le:Gamma`), **Step 2**: there is no cut. The arc `[0, l]` is parametrised
by the length at the time `m'` of the last cut. "The remaining arc contains an arc on which `|D|`
goes from `1.77e-4` to `2.57e-4`. Its length is at least `0.80e-4/1.10 ≥ 7.2e-5`. By the remark
after (C3) all its vectors are at least 9 times longer at time `m_{k-1}`. So its length at this time
is at least `6.4e-4`. This is a contradiction, because `3.75 w ≤ 4.4e-4`." Here `D` stands for
`|D|`, `hD'` is the bound for `dD/dx` on an arc of healthy points, `T` is the length at time
`m_{k-1}`, `g` the stretch, and `hg` is the remark after (C3), see `nine_le`. -/
theorem no_cut {l w' : ℝ} {D D' T g : ℝ → ℝ} (hl : 0 ≤ l) (hw : w' ≤ w)
    (hD : ∀ x ∈ Icc 0 l, HasDerivWithinAt D (D' x) (Icc 0 l) x) (hD' : ∀ x ∈ Icc 0 l, D' x ≤ 1.10)
    (h0 : D 0 = 1.77e-4) (h1 : 2.57e-4 ≤ D l)
    (hT : ∀ x ∈ Icc 0 l, HasDerivWithinAt T (g x) (Icc 0 l) x) (hg : ∀ x ∈ Icc 0 l, 9 ≤ g x) :
    7.2e-5 ≤ l ∧ 6.4e-4 ≤ T l - T 0 ∧ 3.75 * w ≤ 4.4e-4 ∧ ¬ T l - T 0 ≤ 3.75 * w' := by
  have a1 := mono_of_deriv (F := fun x => 1.10 * x - D x) (F' := fun x => 1.10 * 1 - D' x)
    (fun x hx => ((hasDerivWithinAt_id x _).const_mul (1.10 : ℝ)).sub (hD x hx))
    (fun x hx => by have := hD' x hx; linarith) (left_mem_Icc.2 hl) (right_mem_Icc.2 hl) hl
  have a2 := mono_of_deriv (F := fun x => T x - 9 * x) (F' := fun x => g x - 9 * 1)
    (fun x hx => (hT x hx).sub ((hasDerivWithinAt_id x _).const_mul (9 : ℝ)))
    (fun x hx => by have := hg x hx; linarith) (left_mem_Icc.2 hl) (right_mem_Icc.2 hl) hl
  simp only at a1 a2
  have b1 : 7.2e-5 ≤ l := by rw [h0] at a1; norm_num at a1 h1 ⊢; linarith
  have b2 : 6.4e-4 ≤ T l - T 0 := by norm_num at b1 ⊢; linarith
  have b3 : 3.75 * w ≤ 4.4e-4 := by norm_num [w]
  refine ⟨b1, b2, b3, fun h => ?_⟩
  norm_num at b2 b3 h
  linarith

/-- **Lemma 8.7** (label `le:Gamma`), **Step 3**: the distance to `c_k`. "The points of `Γ'` at a
distance larger than `3.01e-4` from `c_k` start at `|D| ≥ 2.8e-4`. As long as `|D| ≤ 1e-3`, their
vectors are at least 9 times longer at time `m_{k-1}`. So these points form an arc of length at most
`4.4e-4/9 < 4.9e-5`, and the distance to `c_k` is at most `3.5e-4` on `Γ'`." These points are at the
distances `3.01e-4 ≤ x ≤ β`; `T` is the length at time `m_{k-1}` and `g` the stretch. The relation
`0.933 x ≤ |D| ≤ 1.067 x` is the one of Section 3.5 (label `ss:folds`). -/
theorem dist_le {β w' : ℝ} {T g : ℝ → ℝ} (hβ : 3.01e-4 ≤ β) (hw : w' ≤ w)
    (hT : ∀ x ∈ Icc 3.01e-4 β, HasDerivWithinAt T (g x) (Icc 3.01e-4 β) x)
    (hg0 : ∀ x ∈ Icc 3.01e-4 β, 0 ≤ g x)
    (hg : ∀ x ∈ Icc 3.01e-4 β, 1.067 * x ≤ 1e-3 → 9 ≤ g x)
    (hlen : T β - T 3.01e-4 ≤ 3.75 * w') :
    (2.8e-4 : ℝ) ≤ 0.933 * 3.01e-4 ∧ β - 3.01e-4 < 4.9e-5 ∧ β ≤ 3.5e-4 := by
  refine ⟨by norm_num, ?_⟩
  -- the part of the arc at distance at most `9e-4`
  set γ := min β 9e-4 with hγ
  have h1 : 3.01e-4 ≤ γ := le_min hβ (by norm_num)
  have h2 : γ ≤ β := min_le_left _ _
  have hsub : Icc 3.01e-4 γ ⊆ Icc 3.01e-4 β := Icc_subset_Icc le_rfl h2
  have a1 := mono_of_deriv (F := fun x => T x - 9 * x) (F' := fun x => g x - 9 * 1)
    (fun x hx => ((hT x (hsub hx)).mono hsub).sub ((hasDerivWithinAt_id x _).const_mul (9 : ℝ)))
    (fun x hx => by
      have h3 : x ≤ 9e-4 := hx.2.trans (min_le_right _ _)
      have := hg x (hsub hx) (by norm_num at h3 ⊢; linarith)
      linarith) (left_mem_Icc.2 h1) (right_mem_Icc.2 h1) h1
  have a2 := mono_of_deriv hT hg0 ⟨h1, h2⟩ (right_mem_Icc.2 hβ) h2
  simp only at a1
  have h4 : 3.75 * w ≤ 4.4e-4 := by norm_num [w]
  have h5 : γ - 3.01e-4 < 4.9e-5 := by norm_num at a1 a2 hlen h4 ⊢; linarith
  have h6 : β ≤ 9e-4 := by
    by_contra h
    have h7 : γ = 9e-4 := min_eq_right (not_le.1 h).le
    rw [h7] at h5
    norm_num at h5
  have h8 : γ = β := min_eq_left h6
  rw [h8] at h5
  exact ⟨h5, by norm_num at h5 ⊢; linarith⟩

/-! ### Integrals over two intervals -/

/-- Integration of an inequality `H₁(u) ≤ H₂(v) + k (v - u) + r` over `u ∈ [a, b]` and
`v ∈ [c, d]`. -/
lemma integral_two {H₁ H₂ : ℝ → ℝ} {a b c d k r : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h₁ : ContinuousOn H₁ (Icc a b)) (h₂ : ContinuousOn H₂ (Icc c d))
    (h : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d, H₁ u ≤ H₂ v + (k * (v - u) + r)) :
    (d - c) * ∫ u in a..b, H₁ u ≤ (b - a) * (∫ v in c..d, H₂ v) +
      (k * ((b - a) * ((d ^ 2 - c ^ 2) / 2) - (d - c) * ((b ^ 2 - a ^ 2) / 2)) +
        r * ((b - a) * (d - c))) := by
  have i₁ : IntervalIntegrable H₁ volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hab]
  have i₂ : IntervalIntegrable H₂ volume c d := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hcd]
  -- integration in `u`
  have hu : ∀ v ∈ Icc c d, ∫ u in a..b, H₁ u ≤
      (b - a) * H₂ v + ((b - a) * (k * v + r) - k * ((b ^ 2 - a ^ 2) / 2)) := by
    intro v hv
    have h3 : ∫ u in a..b, H₁ u ≤ ∫ u in a..b, ((H₂ v + (k * v + r)) - k * u) := by
      refine integral_mono_on hab i₁ (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun u hu => ?_
      have := h u hu v hv
      linarith
    refine h3.trans (le_of_eq ?_)
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  -- integration in `v`
  have h4 : ∫ _ in c..d, (∫ u in a..b, H₁ u) ≤ ∫ v in c..d,
      ((b - a) * H₂ v + ((b - a) * k * v + ((b - a) * r - k * ((b ^ 2 - a ^ 2) / 2)))) := by
    refine integral_mono_on hcd (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((i₂.const_mul _).add (Continuous.intervalIntegrable (by fun_prop) _ _)) fun v hv => ?_
    refine (hu v hv).trans (le_of_eq (by ring))
  rw [intervalIntegral.integral_const, smul_eq_mul,
    integral_add (i₂.const_mul _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul] at h4
  refine h4.trans (le_of_eq (by ring))

/-! ### Lemma 8.8 (label `le:alpha`) -/

/-- "As `√f ≤ f + 1/4` for `f ∈ [0, 1]`". -/
lemma sqrt_le_add {f : ℝ} (hf : 0 ≤ f) : √f ≤ f + 1 / 4 := by
  have h1 := Real.sq_sqrt hf
  nlinarith [sq_nonneg (√f - 1 / 2)]

/-- "If `|u - v| = x w'`, we cut the arc between `u` and `v` into at most `x + 1` arcs of length at
most `w'`, all but one of length `w'`." The result is
`|h(u) - h(v)| ≤ (x + 1/4) p + (x + 1) q`. -/
lemma chain_h {h : ℝ → ℝ} {w' p q l : ℝ} (hw : 0 < w') (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hloc : ∀ u ∈ Icc 0 l, ∀ v ∈ Icc 0 l, u ≤ v → v - u ≤ w' →
      |h u - h v| ≤ p * √((v - u) / w') + q) {u v : ℝ} (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l)
    (huv : u ≤ v) :
    |h u - h v| ≤ ((v - u) / w' + 1 / 4) * p + ((v - u) / w' + 1) * q := by
  have key : ∀ n : ℕ, ∀ u ∈ Icc 0 l, u ≤ v → v - u ≤ (n + 1) * w' →
      |h u - h v| ≤ ((v - u) / w' + 1 / 4) * p + ((v - u) / w' + 1) * q := by
    intro n
    induction n with
    | zero =>
      intro u hu huv hn
      have hx : 0 ≤ (v - u) / w' := div_nonneg (sub_nonneg.2 huv) hw.le
      refine (hloc u hu v hv huv (by simpa using hn)).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (sqrt_le_add hx) hp
      nlinarith [mul_nonneg hx hq]
    | succ n ih =>
      intro u hu huv hn
      rcases le_total (v - u) w' with h1 | h1
      · have hx : 0 ≤ (v - u) / w' := div_nonneg (sub_nonneg.2 huv) hw.le
        refine (hloc u hu v hv huv h1).trans ?_
        have h1 := mul_le_mul_of_nonneg_left (sqrt_le_add hx) hp
        nlinarith [mul_nonneg hx hq]
      · have hu' : u + w' ∈ Icc 0 l := ⟨by linarith [hu.1], by linarith [hv.2]⟩
        have h2 := ih (u + w') hu' (by linarith) (by push_cast at hn; linarith)
        have h3 := hloc u hu (u + w') hu' (by linarith) (by linarith)
        rw [add_sub_cancel_left, div_self hw.ne', Real.sqrt_one, mul_one] at h3
        have e : (v - (u + w')) / w' = (v - u) / w' - 1 := by field_simp; ring
        rw [e] at h2
        have h4 := abs_sub_le (h u) (h (u + w')) (h v)
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((v - u) / w')
  refine key n u hu huv ?_
  rw [div_le_iff₀ hw] at hn
  linarith

lemma exp_sub_exp_le {x y M : ℝ} (hx : Real.exp (-x) ≤ M) :
    Real.exp (-x) ≤ Real.exp (-y) + M * |x - y| := by
  have hM : 0 < M := (Real.exp_pos _).trans_le hx
  have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by
    rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (x - y)
  have h3 := Real.exp_pos (-x)
  have h4 : Real.exp (-x) * (x - y + 1) ≤ Real.exp (-y) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left h2 h3.le
  have h5 : -(M * |x - y|) ≤ Real.exp (-x) * (x - y) := by
    have h6 : Real.exp (-x) * |x - y| ≤ M * |x - y| := by gcongr
    have h7 : -(Real.exp (-x) * |x - y|) ≤ Real.exp (-x) * (x - y) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) h3.le
    linarith
  linarith

/-- The bracket of Lemma 8.8 (label `le:alpha`). -/
noncomputable def bracket (μ p q : ℝ) : ℝ := (μ / 2 + 3 / 4) * p + (μ / 2 + 3 / 2) * q

/-- The analytic core of Lemma 8.8 (label `le:alpha`). The arc `W` is `[0, w']`, the arc `G` between
`W` and `ê` is `[w', (1+μ) w']`. "The lengths for the exact map are proportional to the integrals of
`e^{-h}` with respect to `t`", so `1 + ρ* = 1 + ∫_W e^{-h} / ∫_G e^{-h}`, and `1 + ρ' = 1 + 1/μ`.
The hypothesis `hloc` is equation (5) (label `eq:eta`) with `p = 0.012 √(w'/w)` and `q = 1.2e-4`,
and `hglob` the bound `0.06` for the variation of `h` on the whole image. -/
theorem alpha_core {h : ℝ → ℝ} {w' μ p q : ℝ} (hw : 0 < w') (hm : 0 < μ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : ContinuousOn h (Icc 0 ((1 + μ) * w')))
    (hloc : ∀ u ∈ Icc 0 ((1 + μ) * w'), ∀ v ∈ Icc 0 ((1 + μ) * w'), u ≤ v → v - u ≤ w' →
      |h u - h v| ≤ p * √((v - u) / w') + q)
    (hglob : ∀ u ∈ Icc 0 ((1 + μ) * w'), ∀ v ∈ Icc 0 ((1 + μ) * w'), |h u - h v| ≤ 0.06) :
    (0 < ∫ t in (0 : ℝ)..w', Real.exp (-h t)) ∧
    (0 < ∫ t in w'..((1 + μ) * w'), Real.exp (-h t)) ∧
    |Real.log (1 + (∫ t in (0 : ℝ)..w', Real.exp (-h t)) /
        ∫ t in w'..((1 + μ) * w'), Real.exp (-h t)) - Real.log (1 + 1 / μ)| ≤
      Real.exp 0.06 / (μ + 1) * bracket μ p q := by
  set l := (1 + μ) * w' with hl
  have hl0 : 0 ≤ l := by positivity
  have hwl : w' ≤ l := by rw [hl]; nlinarith
  have hWsub : Icc 0 w' ⊆ Icc 0 l := Icc_subset_Icc le_rfl hwl
  have hGsub : Icc w' l ⊆ Icc 0 l := Icc_subset_Icc hw.le le_rfl
  have hEc : ContinuousOn (fun t => Real.exp (-h t)) (Icc 0 l) := hc.neg.rexp
  -- the maximum of `e^{-h}`
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hl0) hEc
  set M := Real.exp (-h t₀) with hM
  have hM0 : 0 < M := Real.exp_pos _
  have hleM : ∀ t ∈ Icc 0 l, Real.exp (-h t) ≤ M := fun t ht => hmax ht
  have hgeM : ∀ t ∈ Icc 0 l, M * Real.exp (-0.06) ≤ Real.exp (-h t) := by
    intro t ht
    rw [hM, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 (hglob t ht t₀ ht₀)).2
    linarith
  set IW := ∫ t in (0 : ℝ)..w', Real.exp (-h t) with hIW
  set IG := ∫ t in w'..l, Real.exp (-h t) with hIG
  have iW : IntervalIntegrable (fun t => Real.exp (-h t)) volume 0 w' := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hw.le]; exact hEc.mono hWsub
  have iG : IntervalIntegrable (fun t => Real.exp (-h t)) volume w' l := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hwl]; exact hEc.mono hGsub
  have hIW' : w' * (M * Real.exp (-0.06)) ≤ IW := by
    have h1 := integral_mono_on hw.le (intervalIntegrable_const (c := M * Real.exp (-0.06))) iW
      fun t ht => hgeM t (hWsub ht)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have hlw : l - w' = μ * w' := by rw [hl]; ring
  have hIG' : μ * w' * (M * Real.exp (-0.06)) ≤ IG := by
    have h1 := integral_mono_on hwl (intervalIntegrable_const (c := M * Real.exp (-0.06))) iG
      fun t ht => hgeM t (hGsub ht)
    rwa [intervalIntegral.integral_const, smul_eq_mul, hlw] at h1
  have he : 0 < Real.exp (-0.06) := Real.exp_pos _
  have pW : 0 < IW := lt_of_lt_of_le (by positivity) hIW'
  have pG : 0 < IG := lt_of_lt_of_le (by positivity) hIG'
  -- the variation of `h`
  have hvar : ∀ u ∈ Icc 0 w', ∀ v ∈ Icc w' l, |h u - h v| ≤
      (p + q) / w' * (v - u) + (p / 4 + q) := by
    intro u hu v hv
    refine (chain_h hw hp hq hloc (hWsub hu) (hGsub hv) (hu.2.trans hv.1)).trans (le_of_eq ?_)
    field_simp
    ring
  have hpoly : ((p + q) / w' * M) * ((w' - 0) * ((l ^ 2 - w' ^ 2) / 2) -
      (l - w') * ((w' ^ 2 - 0 ^ 2) / 2)) + (p / 4 + q) * M * ((w' - 0) * (l - w')) =
      w' * (μ * w' * (M * bracket μ p q)) := by
    rw [hl, bracket]; field_simp; ring
  have h1 : μ * w' * IW ≤ w' * IG + w' * (μ * w' * (M * bracket μ p q)) := by
    have := integral_two (H₁ := fun t => Real.exp (-h t)) (H₂ := fun t => Real.exp (-h t))
      (k := (p + q) / w' * M) (r := (p / 4 + q) * M) hw.le hwl (hEc.mono hWsub) (hEc.mono hGsub)
      (fun u hu v hv => by
        refine (exp_sub_exp_le (y := h v) (hleM u (hWsub hu))).trans ?_
        have := mul_le_mul_of_nonneg_left (hvar u hu v hv) hM0.le
        linarith)
    rw [hpoly, hlw, sub_zero] at this
    exact this
  have h2 : w' * IG ≤ μ * w' * IW + w' * (μ * w' * (M * bracket μ p q)) := by
    have := integral_two (H₁ := fun t => -Real.exp (-h t)) (H₂ := fun t => -Real.exp (-h t))
      (k := (p + q) / w' * M) (r := (p / 4 + q) * M) hw.le hwl (hEc.mono hWsub).neg
      (hEc.mono hGsub).neg
      (fun u hu v hv => by
        have h3 := exp_sub_exp_le (y := h u) (hleM v (hGsub hv))
        have := mul_le_mul_of_nonneg_left (hvar u hu v hv) hM0.le
        rw [abs_sub_comm] at h3
        linarith)
    rw [hpoly, hlw, sub_zero, intervalIntegral.integral_neg, intervalIntegral.integral_neg] at this
    linarith
  have h1' : μ * IW - IG ≤ μ * w' * (M * bracket μ p q) := by
    have : w' * (μ * IW - IG) ≤ w' * (μ * w' * (M * bracket μ p q)) := by linarith
    exact le_of_mul_le_mul_left this hw
  have h2' : IG - μ * IW ≤ μ * w' * (M * bracket μ p q) := by
    have : w' * (IG - μ * IW) ≤ w' * (μ * w' * (M * bracket μ p q)) := by linarith
    exact le_of_mul_le_mul_left this hw
  have hb0 : 0 ≤ bracket μ p q := by unfold bracket; positivity
  have hee : Real.exp 0.06 * Real.exp (-0.06) = 1 := by rw [← Real.exp_add]; simp
  refine ⟨pW, pG, ?_⟩
  set B := Real.exp 0.06 / (μ + 1) * bracket μ p q with hB
  have q1 : 0 < 1 + IW / IG := by positivity
  have q2 : 0 < 1 + 1 / μ := by positivity
  have hBM : μ * w' * (M * bracket μ p q) = B * ((μ + 1) * (μ * w' * (M * Real.exp (-0.06)))) := by
    have : B * ((μ + 1) * (μ * w' * (M * Real.exp (-0.06)))) =
        (Real.exp 0.06 * Real.exp (-0.06)) * (μ * w' * (M * bracket μ p q)) := by
      rw [hB]; field_simp
    rw [this, hee, one_mul]
  have hB0 : 0 ≤ B := by positivity
  have r1 : (1 + IW / IG) / (1 + 1 / μ) - 1 ≤ B := by
    have e : (1 + IW / IG) / (1 + 1 / μ) - 1 = (μ * IW - IG) / ((μ + 1) * IG) := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    refine h1'.trans ?_
    rw [hBM]
    gcongr
  have r2 : (1 + 1 / μ) / (1 + IW / IG) - 1 ≤ B := by
    have e : (1 + 1 / μ) / (1 + IW / IG) - 1 = (IG - μ * IW) / (μ * (IG + IW)) := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    refine h2'.trans ?_
    rw [hBM]
    have : (μ + 1) * (μ * w' * (M * Real.exp (-0.06))) ≤ μ * (IG + IW) := by nlinarith
    exact mul_le_mul_of_nonneg_left this hB0
  rw [abs_le]
  constructor
  · have := Real.log_le_sub_one_of_pos (div_pos q2 q1)
    rw [Real.log_div q2.ne' q1.ne'] at this
    linarith
  · have := Real.log_le_sub_one_of_pos (div_pos q1 q2)
    rw [Real.log_div q1.ne' q2.ne'] at this
    linarith

/-! ### Lemma 8.8 (label `le:alpha`) in terms of the distances to the fold -/

section alpha

variable {s z A : ℝ → ℝ}

/-- "`h(s) = ln g(s) - ln s`", with `g = z/s` the stretch. -/
noncomputable def hFun (s z : ℝ → ℝ) (t : ℝ) : ℝ := Real.log (z t / s t) - Real.log (s t)

lemma exp_neg_hFun {t : ℝ} (hs : 0 < s t) (hz : 0 < z t) :
    Real.exp (-hFun s z t) = s t ^ 2 / z t := by
  unfold hFun
  rw [neg_sub, Real.exp_sub, Real.exp_log hs, Real.exp_log (div_pos hz hs)]
  field_simp

lemma Step.cont_h {a b : ℝ} (h : Step a b s z A) : ContinuousOn (hFun s z) (Icc a b) := by
  have h1 : ContinuousOn s (Icc a b) := fun t ht => (h.ds t ht).continuousWithinAt
  have h2 : ContinuousOn z (Icc a b) := fun t ht => (h.dz t ht).continuousWithinAt
  unfold hFun
  exact ((h2.div h1 fun t ht => (h.s_pos t ht).ne').log fun t ht =>
    (div_pos (h.z_pos t ht) (h.s_pos t ht)).ne').sub (h1.log fun t ht => (h.s_pos t ht).ne')

/-- "We have `dt = s e^h ds` up to a constant factor, so the lengths for the exact map are
proportional to the integrals of `e^{-h}` with respect to `t`." -/
theorem integral_exp_neg_h {a b : ℝ} (h : Step a b s z A) {t₁ t₂ : ℝ} (h1 : a ≤ t₁) (h12 : t₁ ≤ t₂)
    (h2 : t₂ ≤ b) : ∫ t in t₁..t₂, Real.exp (-hFun s z t) = (s t₂ ^ 2 - s t₁ ^ 2) / 2 := by
  have h' := h.sub h1 h2
  rw [integral_eq_sub_of_hasDerivAt_of_le h12 (f := fun t => s t ^ 2 / 2)]
  · ring
  · intro t ht
    exact ((h'.ds t ht).continuousWithinAt.pow 2).div_const 2
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h3 := ((h'.ds t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)).pow 2
    refine (h3.div_const 2).congr_deriv ?_
    rw [exp_neg_hFun (h'.s_pos t ht') (h'.z_pos t ht')]
    norm_num
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h12]
    exact h'.cont_h.neg.rexp

lemma etaFun_eq {l w' : ℝ} (hw : 0 < w') :
    etaFun l = 0.012 * √(w' / w) * √(l / w') + 1.2e-4 := by
  have hw0 : (0 : ℝ) < w := by norm_num [w]
  rw [etaFun, mul_assoc, ← Real.sqrt_mul (by positivity)]
  congr 4
  field_simp

lemma alphaBound_eq (μ w' : ℝ) :
    alphaBound μ w' = Real.exp 0.06 / (μ + 1) * bracket μ (0.012 * √(w' / w)) 1.2e-4 + 1e-8 := by
  unfold alphaBound bracket; ring

/-- The hypotheses of the window case of Lemma 8.6 (label `le:cases`) on an arc: fact (C9)(2) for
the function `h`. "On its part `s ≥ s_min`, `h` varies by at most `η(l)` on each arc of length
`l ≤ w`, and by at most `0.06` in total." -/
structure Window (a b : ℝ) (s z : ℝ → ℝ) : Prop where
  /-- "`h` varies by at most `η(l)` on every arc of length `l ≤ w` of this image". -/
  loc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → v - u ≤ w → |hFun s z u - hFun s z v| ≤ etaFun (v - u)
  /-- "and by at most `0.06` on the whole image". -/
  glob : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |hFun s z u - hFun s z v| ≤ 0.06

/-- **Lemma 8.8** (label `le:alpha`), when `W` is between `c_k` and `ê`. Here `s` increases with
`t`, `W` is `[0, w']` and `ê` has the parameter `(1+μ) w'`. The value `ρ*` is obtained from the
abscissas `s` of `ê` and `W` by the exact map `s ↦ s²`. -/
theorem alpha_beyond {w' μ : ℝ} (hw : 0 < w') (hww : w' ≤ w) (hm : 0 < μ)
    (h : Step 0 ((1 + μ) * w') s z A) (hα : Window 0 ((1 + μ) * w') s z) :
    |Real.log (1 + rho (s 0 ^ 2) (s w' ^ 2) (s ((1 + μ) * w') ^ 2)) - Real.log (1 + 1 / μ)| ≤
      alphaBound μ w' := by
  have hl : w' ≤ (1 + μ) * w' := by nlinarith
  obtain ⟨h1, h2, h3⟩ := alpha_core (h := hFun s z) (p := 0.012 * √(w' / w)) (q := 1.2e-4) hw hm
    (by positivity) (by norm_num) h.cont_h
    (fun u hu v hv huv hvu => by
      rw [← etaFun_eq hw]
      exact hα.loc u hu v hv huv (hvu.trans hww)) hα.glob
  rw [integral_exp_neg_h h le_rfl hw.le hl] at h1 h3
  rw [integral_exp_neg_h h hw.le hl le_rfl] at h2 h3
  have e : rho (s 0 ^ 2) (s w' ^ 2) (s ((1 + μ) * w') ^ 2) =
      (s w' ^ 2 - s 0 ^ 2) / 2 / ((s ((1 + μ) * w') ^ 2 - s w' ^ 2) / 2) := by
    rw [rho_right (by linarith) (by linarith)]
    field_simp
  rw [e, alphaBound_eq]
  linarith

/-- **Lemma 8.8** (label `le:alpha`), when `ê` is between `c_k` and `W`. Here `s` increases with
`t`, `ê` has the parameter `0` and `W` is `[μ w', (1+μ) w']`. The estimate holds without the term
`1e-8`, because the arc contains no point with `s < s_min`: in the paper (C9)(2) is used only on
this part. -/
theorem alpha_between {w' μ : ℝ} (hw : 0 < w') (hww : w' ≤ w) (hm : 0 < μ)
    (h : Step 0 ((1 + μ) * w') s z A) (hα : Window 0 ((1 + μ) * w') s z) :
    |Real.log (1 + rho (s (μ * w') ^ 2) (s ((1 + μ) * w') ^ 2) (s 0 ^ 2)) -
      Real.log (1 + 1 / μ)| ≤ alphaBound μ w' - 1e-8 := by
  set l := (1 + μ) * w' with hl
  have hl1 : l - w' = μ * w' := by rw [hl]; ring
  have hmw : 0 < μ * w' := by positivity
  have hwl : w' ≤ l := by linarith
  have hrev : ∀ u ∈ Icc 0 l, l - u ∈ Icc 0 l := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨h1, h2, h3⟩ := alpha_core (h := fun t => hFun s z (l - t)) (p := 0.012 * √(w' / w))
    (q := 1.2e-4) hw hm (by positivity) (by norm_num)
    (h.cont_h.comp (by fun_prop) fun u hu => hrev u hu)
    (fun u hu v hv huv hvu => by
      have h4 := hα.loc (l - v) (hrev v hv) (l - u) (hrev u hu) (by linarith) (by linarith)
      rw [abs_sub_comm, show l - u - (l - v) = v - u by ring] at h4
      rw [← etaFun_eq hw]
      exact h4)
    (fun u hu v hv => hα.glob _ (hrev u hu) _ (hrev v hv))
  rw [intervalIntegral.integral_comp_sub_left (fun t => Real.exp (-hFun s z t)) l, sub_zero, hl1,
    integral_exp_neg_h h hmw.le (by linarith) le_rfl] at h1 h3
  rw [intervalIntegral.integral_comp_sub_left (fun t => Real.exp (-hFun s z t)) l, ← hl, sub_self,
    hl1, integral_exp_neg_h h le_rfl hmw.le (by linarith)] at h2 h3
  have e : rho (s (μ * w') ^ 2) (s l ^ 2) (s 0 ^ 2) =
      (s l ^ 2 - s (μ * w') ^ 2) / 2 / ((s (μ * w') ^ 2 - s 0 ^ 2) / 2) := by
    rw [rho_left (by linarith) (by linarith)]
    field_simp
  rw [e, alphaBound_eq]
  linarith

/-- "`G'` has length at least `e^{-0.06} · 1.4 Θ (s₀² - s_min²) ≥ 5.7e-11`", because "the stretch at
`s₀` is at least `2.8 s₀ Θ` ..., and `h` varies by at most `0.06` on `G'`"; `s₀ ≥ δ = 2e-8`. -/
lemma length_G' {a b : ℝ} (hab : a ≤ b) (h : Step a b s z A)
    (hglob : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |hFun s z u - hFun s z v| ≤ 0.06)
    (hgain : 2.8 * s b * Theta ≤ z b / s b) (hs0 : 2e-8 ≤ s b) (hsa : s a = 6.3e-13) :
    5.7e-11 ≤ b - a := by
  have hbm := right_mem_Icc.2 hab
  have pb := h.s_pos b hbm
  have hE : (0 : ℝ) < 2.8 * Theta := by norm_num [Theta]
  have h1 : ∀ t ∈ Icc a b, Real.exp (-hFun s z t) ≤ Real.exp 0.06 / (2.8 * Theta) := by
    intro t ht
    have h2 : Real.exp (-hFun s z b) ≤ 1 / (2.8 * Theta) := by
      rw [exp_neg_hFun pb (h.z_pos b hbm), div_le_div_iff₀ (h.z_pos b hbm) hE, one_mul]
      rw [le_div_iff₀ pb] at hgain
      linarith
    have h3 : -hFun s z t ≤ 0.06 + -hFun s z b := by
      have := (abs_le.1 (hglob t ht b hbm)).1
      linarith
    calc Real.exp (-hFun s z t) ≤ Real.exp (0.06 + -hFun s z b) := Real.exp_le_exp.2 h3
      _ = Real.exp 0.06 * Real.exp (-hFun s z b) := Real.exp_add _ _
      _ ≤ Real.exp 0.06 * (1 / (2.8 * Theta)) := by gcongr
      _ = _ := by ring
  have h4 := integral_exp_neg_h h le_rfl hab le_rfl
  have h5 : ∫ t in a..b, Real.exp (-hFun s z t) ≤ (b - a) * (Real.exp 0.06 / (2.8 * Theta)) := by
    have := integral_mono_on (μ := volume) hab (g := fun _ => Real.exp 0.06 / (2.8 * Theta)) (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact h.cont_h.neg.rexp) (continuous_const.intervalIntegrable _ _) h1
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  rw [h4, hsa] at h5
  have h6 := exp_six_le
  have h7 : (b - a) * (Real.exp 0.06 / (2.8 * Theta)) ≤ (b - a) * (1.06184 / (2.8 * Theta)) :=
    mul_le_mul_of_nonneg_left (by gcongr) (sub_nonneg.2 hab)
  have h8 := h5.trans h7
  have h9 : (2e-8 : ℝ) ^ 2 ≤ s b ^ 2 := by gcongr
  norm_num [Theta] at h8 h9 ⊢
  linarith

/-- **Lemma 8.8** (label `le:alpha`), when the arc between `ê` and `W` contains points with
`s < s_min`, `s_min = 6.3e-13`. The part `s ≥ s_min` of the arc is parametrised by `[0, (1+μ') w']`,
with `W` at the end, and the rest has length `τ ≤ 1.7e-19` at time `m_{k-1}`, by (C9)(2); so
`μ w' = μ' w' + τ`. The abscissa of `ê` is `q ≤ s_min`. This is the second part of the proof in the
paper, with the correction `1e-8`. -/
theorem alpha_tail {w' μ μ' τ q : ℝ} (hw : 0 < w') (hww : w' ≤ w) (hm' : 0 < μ') (hm : μ ≤ 2.7)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1.7e-19) (hmm : μ * w' = μ' * w' + τ)
    (h : Step 0 ((1 + μ') * w') s z A) (hα : Window 0 ((1 + μ') * w') s z)
    (hs0 : s 0 = 6.3e-13) (hsW : 2e-8 ≤ s (μ' * w'))
    (hgain : 2.8 * s (μ' * w') * Theta ≤ z (μ' * w') / s (μ' * w')) (hq0 : 0 ≤ q)
    (hq : q ≤ 6.3e-13) :
    |Real.log (1 + rho (s (μ' * w') ^ 2) (s ((1 + μ') * w') ^ 2) (q ^ 2)) -
      Real.log (1 + 1 / μ)| ≤ alphaBound μ w' := by
  have h1 := alpha_between hw hww hm' h hα
  have hmw : 0 < μ' * w' := by positivity
  have hle : μ' * w' ≤ (1 + μ') * w' := by nlinarith
  have h2 := length_G' hmw.le (h.sub le_rfl hle)
    (fun u hu v hv => hα.glob u ⟨hu.1, hu.2.trans hle⟩ v ⟨hv.1, hv.2.trans hle⟩) hgain hsW hs0
  rw [sub_zero] at h2
  -- `μ' ≤ μ` and `μ - μ' ≤ 3e-9 μ'`
  have hmm1 : μ' ≤ μ := by
    have : μ' * w' ≤ μ * w' := by linarith
    exact le_of_mul_le_mul_right this hw
  have hmm2 : μ - μ' ≤ 3e-9 * μ' := by
    have : (μ - μ') * w' ≤ 3e-9 * μ' * w' := by
      norm_num at hτ h2 ⊢
      linarith
    exact le_of_mul_le_mul_right this hw
  have hm0 : 0 < μ := hm'.trans_le hmm1
  set α := s (μ' * w') with hαd
  set β := s ((1 + μ') * w') with hβd
  have hαβ : α ≤ β := by
    have := integral_exp_neg_h h hmw.le hle le_rfl
    have h3 : 0 ≤ ∫ t in (μ' * w')..((1 + μ') * w'), Real.exp (-hFun s z t) :=
      integral_nonneg hle fun _ _ => (Real.exp_pos _).le
    rw [this] at h3
    have pα := h.s_pos (μ' * w') ⟨hmw.le, hle⟩
    have pβ := h.s_pos ((1 + μ') * w') ⟨by positivity, le_rfl⟩
    exact le_of_sq_le_sq (by linarith) pβ.le
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) hsW
  have hαβ2 : α ^ 2 ≤ β ^ 2 := by gcongr
  have hα2 : (4e-16 : ℝ) ≤ α ^ 2 := by
    have : (2e-8 : ℝ) ^ 2 ≤ α ^ 2 := by gcongr
    norm_num at this ⊢; linarith
  have hq2 : q ^ 2 ≤ 3.97e-25 := by
    have : q ^ 2 ≤ (6.3e-13 : ℝ) ^ 2 := by gcongr
    norm_num at this ⊢; linarith
  -- change of `ln (1 + ρ*)`
  have e1 : 1 + rho (α ^ 2) (β ^ 2) (q ^ 2) = (β ^ 2 - q ^ 2) / (α ^ 2 - q ^ 2) := by
    have : 0 < α ^ 2 - q ^ 2 := by norm_num at hα2 hq2 ⊢; linarith
    rw [rho_left hαβ2 (by linarith)]
    field_simp
    ring
  have e2 : 1 + rho (α ^ 2) (β ^ 2) (s 0 ^ 2) = (β ^ 2 - s 0 ^ 2) / (α ^ 2 - s 0 ^ 2) := by
    have : 0 < α ^ 2 - s 0 ^ 2 := by rw [hs0]; norm_num at hα2 ⊢; linarith
    rw [rho_left hαβ2 (by linarith)]
    field_simp
    ring
  have hsq : s 0 ^ 2 ≤ 3.97e-25 := by rw [hs0]; norm_num
  have hqs : q ^ 2 ≤ s 0 ^ 2 := by rw [hs0]; gcongr
  have a1 : 0 < α ^ 2 - s 0 ^ 2 := by norm_num at hα2 hsq ⊢; linarith
  have a2 : 0 < α ^ 2 - q ^ 2 := by linarith
  have a3 : 0 < β ^ 2 - s 0 ^ 2 := by linarith
  have a4 : 0 < β ^ 2 - q ^ 2 := by linarith
  have d1 : |Real.log (1 + rho (α ^ 2) (β ^ 2) (q ^ 2)) -
      Real.log (1 + rho (α ^ 2) (β ^ 2) (s 0 ^ 2))| ≤ 1.1e-9 := by
    rw [e1, e2, Real.log_div a4.ne' a2.ne', Real.log_div a3.ne' a1.ne']
    have b1 : Real.log (α ^ 2 - q ^ 2) - Real.log (α ^ 2 - s 0 ^ 2) ≤ 1.1e-9 := by
      rw [← Real.log_div a2.ne' a1.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos a2 a1)).trans ?_
      rw [div_sub_one a1.ne', div_le_iff₀ a1]
      have := sq_nonneg q
      norm_num at hα2 hsq ⊢
      linarith
    have b2 : Real.log (β ^ 2 - q ^ 2) - Real.log (β ^ 2 - s 0 ^ 2) ≤ 1.1e-9 := by
      rw [← Real.log_div a4.ne' a3.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos a4 a3)).trans ?_
      rw [div_sub_one a3.ne', div_le_iff₀ a3]
      have := sq_nonneg q
      norm_num at hα2 hsq ⊢
      linarith
    have b3 := Real.log_le_log a1 (by linarith : α ^ 2 - s 0 ^ 2 ≤ α ^ 2 - q ^ 2)
    have b4 := Real.log_le_log a3 (by linarith : β ^ 2 - s 0 ^ 2 ≤ β ^ 2 - q ^ 2)
    rw [abs_le]
    constructor <;> linarith
  -- change of `ln (1 + 1/μ)`
  have d2 : |Real.log (1 + 1 / μ') - Real.log (1 + 1 / μ)| ≤ 3e-9 := by
    have c1 : 1 + 1 / μ ≤ 1 + 1 / μ' := by
      have := one_div_le_one_div_of_le hm' hmm1
      linarith
    have c2 : 0 < 1 + 1 / μ := by positivity
    have c3 : 0 < 1 + 1 / μ' := by positivity
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log c2 c1)), ← Real.log_div c3.ne' c2.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos c3 c2)).trans ?_
    have e : (1 + 1 / μ') / (1 + 1 / μ) - 1 = (μ - μ') / (μ' * (μ + 1)) := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have : 0 ≤ 3e-9 * (μ' * μ) := by positivity
    linarith
  -- change of the bound
  have d3 : alphaBound μ' w' ≤ alphaBound μ w' + 1e-9 := by
    have hsqrt : √(w' / w) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact (div_le_one (by norm_num [w])).2 hww
    have hsqrt0 := Real.sqrt_nonneg (w' / w)
    have he := exp_six_le
    have he0 := Real.exp_pos 0.06
    have form : ∀ x : ℝ, 0 < x → alphaBound x w' = Real.exp 0.06 *
        ((0.012 * √(w' / w) + 1.2e-4) / 2 +
          (0.012 * √(w' / w) / 4 + 1.2e-4) / (x + 1)) + 1e-8 := by
      intro x hx
      unfold alphaBound
      field_simp
      ring
    rw [form μ' hm', form μ hm0]
    have c1 : (0.012 * √(w' / w) / 4 + 1.2e-4) / (μ' + 1) -
        (0.012 * √(w' / w) / 4 + 1.2e-4) / (μ + 1) ≤ 0.00312 * 8.1e-9 := by
      have e : (0.012 * √(w' / w) / 4 + 1.2e-4) / (μ' + 1) -
          (0.012 * √(w' / w) / 4 + 1.2e-4) / (μ + 1) =
          (0.012 * √(w' / w) / 4 + 1.2e-4) * ((μ - μ') / ((μ' + 1) * (μ + 1))) := by
        field_simp; ring
      rw [e]
      have c2 : 0.012 * √(w' / w) / 4 + 1.2e-4 ≤ 0.00312 := by
        generalize √(w' / w) = S at hsqrt ⊢
        norm_num at hsqrt ⊢; linarith
      have c3 : (μ - μ') / ((μ' + 1) * (μ + 1)) ≤ 8.1e-9 := by
        rw [div_le_iff₀ (by positivity)]
        have c4 : μ - μ' ≤ 8.1e-9 := by norm_num at hmm2 hm ⊢; linarith
        have c5 : 1 ≤ (μ' + 1) * (μ + 1) := by nlinarith
        refine c4.trans ?_
        exact le_mul_of_one_le_right (by norm_num) c5
      have c6 : 0 ≤ (μ - μ') / ((μ' + 1) * (μ + 1)) :=
        div_nonneg (by linarith) (by positivity)
      exact mul_le_mul c2 c3 c6 (by norm_num)
    have c7 : Real.exp 0.06 * ((0.012 * √(w' / w) / 4 + 1.2e-4) / (μ' + 1) -
        (0.012 * √(w' / w) / 4 + 1.2e-4) / (μ + 1)) ≤ 1.06184 * (0.00312 * 8.1e-9) := by
      refine mul_le_mul he c1 ?_ (by norm_num)
      have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 0.012 * √(w' / w) / 4 + 1.2e-4)
        (by positivity) (by linarith : μ' + 1 ≤ μ + 1)
      linarith
    norm_num at c7 ⊢
    linarith
  have t1 := abs_sub_le (Real.log (1 + rho (α ^ 2) (β ^ 2) (q ^ 2)))
    (Real.log (1 + rho (α ^ 2) (β ^ 2) (s 0 ^ 2))) (Real.log (1 + 1 / μ))
  have t2 := abs_sub_le (Real.log (1 + rho (α ^ 2) (β ^ 2) (s 0 ^ 2)))
    (Real.log (1 + 1 / μ')) (Real.log (1 + 1 / μ))
  norm_num at h1 d1 d2 d3 t1 t2 ⊢
  linarith

end alpha

/-! ### Lemma 8.9 (label `le:gamma`) -/

section gamma

variable {s z A : ℝ → ℝ}

/-- Comparison of `z/s` with a bound of `A` from below: "`A ≥ -96` on `Γ~`, so
`g(u) ≥ g(v) e^{-96·3.7w'}`". -/
lemma stretch_ge {a b r : ℝ} (h : Step a b s z A) (hA : ∀ t ∈ Icc a b, -r ≤ A t) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    Real.log (z u / s u) - r * (v - u) ≤ Real.log (z v / s v) := by
  have h1 := mono_of_deriv (F := fun t => Real.log (z t) - Real.log (s t) + r * t)
    (F' := fun t => 1 / z t + A t - 1 / z t + r * 1) (a := a) (b := b)
    (fun t ht => ((h.dlog_z ht).sub (h.dlog_s ht)).add ((hasDerivWithinAt_id t _).const_mul r))
    (fun t ht => by have := hA t ht; linarith) hu hv huv
  simp only at h1
  rw [Real.log_div (h.z_pos u hu).ne' (h.s_pos u hu).ne',
    Real.log_div (h.z_pos v hv).ne' (h.s_pos v hv).ne']
  linarith

/-- `ds/dt = 1/g`: if `1/g ≤ κ` on an arc, its length at time `m_k` is at most `κ` times its length
at time `m_{k-1}`. -/
lemma ds_le {a b κ : ℝ} (h : Step a b s z A) (hab : a ≤ b)
    (hκ : ∀ t ∈ Icc a b, s t / z t ≤ κ) : s b - s a ≤ κ * (b - a) := by
  have h1 := mono_of_deriv (F := fun t => κ * t - s t) (F' := fun t => κ * 1 - s t / z t)
    (fun t ht => ((hasDerivWithinAt_id t _).const_mul κ).sub (h.ds t ht))
    (fun t ht => by have := hκ t ht; linarith) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only at h1
  linarith

lemma le_ds {a b κ : ℝ} (h : Step a b s z A) (hab : a ≤ b)
    (hκ : ∀ t ∈ Icc a b, κ ≤ s t / z t) : κ * (b - a) ≤ s b - s a := by
  have h1 := mono_of_deriv (F := fun t => s t - κ * t) (F' := fun t => s t / z t - κ * 1)
    (fun t ht => (h.ds t ht).sub ((hasDerivWithinAt_id t _).const_mul κ))
    (fun t ht => by have := hκ t ht; linarith) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only at h1
  linarith

/-- **Lemma 8.9** (label `le:gamma`), (1). "If `c_k` is virtual and `ê` is between `c_k` and `W`,
then `ln(1+ρ) ≤ ln(1+ρ') + 100·3.7w'`." Here `ê` has the parameter `0`, `W` is `[μ w', (1+μ) w']`,
and the proof gives `96·3.7w'`. -/
theorem gamma_one {w' μ : ℝ} (hw : 0 < w') (hm : 0 < μ) (hm' : μ ≤ 2.7)
    (h : Step 0 ((1 + μ) * w') s z A)
    (hA : ∀ t ∈ Icc 0 ((1 + μ) * w'), BoundA 96 (z t) (A t)) :
    Real.log (1 + rho (s (μ * w')) (s ((1 + μ) * w')) (s 0)) ≤
      Real.log (1 + 1 / μ) + 100 * (3.7 * w') := by
  set l := (1 + μ) * w' with hl
  set c := μ * w' with hc
  have hc0 : 0 < c := by positivity
  have hcl : c < l := by rw [hc, hl]; linarith
  have hlc : l - c = w' := by rw [hc, hl]; ring
  have hcm : c ∈ Icc 0 l := ⟨hc0.le, hcl.le⟩
  have hA' : ∀ t ∈ Icc 0 l, -96 ≤ A t := by
    intro t ht
    have h1 := ((hA t ht).dz (h.z_pos t ht)).1
    have h2 := h.z_pos t ht
    by_contra h3
    push Not at h3
    nlinarith
  have hg : ∀ t ∈ Icc 0 l, 0 < z t / s t := fun t ht => div_pos (h.z_pos t ht) (h.s_pos t ht)
  set g₀ := z c / s c with hg₀
  have hg0 : 0 < g₀ := hg c hcm
  have hinv : ∀ t, s t / z t = 1 / (z t / s t) := fun t => by rw [one_div_div]
  -- `W`
  have h1 : s l - s c ≤ Real.exp (96 * w') / g₀ * (l - c) := by
    refine ds_le (h.sub hc0.le le_rfl) hcl.le fun t ht => ?_
    have ht' : t ∈ Icc 0 l := ⟨hc0.le.trans ht.1, ht.2⟩
    have h2 := stretch_ge h hA' hcm ht' ht.1
    have h3 : g₀ ≤ Real.exp (96 * w') * (z t / s t) := by
      rw [← Real.exp_log (hg t ht'), ← Real.exp_add, ← Real.exp_log hg0]
      refine Real.exp_le_exp.2 ?_
      have : t - c ≤ w' := by linarith [ht.2]
      linarith
    rw [hinv, div_le_div_iff₀ (hg t ht') hg0, one_mul]
    exact h3
  -- `G`
  have h2 : Real.exp (-(96 * (μ * w'))) / g₀ * (c - 0) ≤ s c - s 0 := by
    refine le_ds (h.sub le_rfl hcl.le) hc0.le fun t ht => ?_
    have ht' : t ∈ Icc 0 l := ⟨ht.1, ht.2.trans hcl.le⟩
    have h2 := stretch_ge h hA' ht' hcm ht.2
    have h3 : Real.exp (-(96 * (μ * w'))) * (z t / s t) ≤ g₀ := by
      rw [← Real.exp_log (hg t ht'), ← Real.exp_add, ← Real.exp_log hg0]
      refine Real.exp_le_exp.2 ?_
      have : c - t ≤ μ * w' := by linarith [ht.1]
      linarith
    rw [hinv, div_le_div_iff₀ hg0 (hg t ht'), one_mul]
    exact h3
  rw [hlc] at h1
  rw [sub_zero, hc] at h2
  have h3 : 0 < s c - s 0 := lt_of_lt_of_le (by positivity) h2
  have h4 : 0 ≤ s l - s c := by
    have := le_ds (κ := 0) (h.sub hc0.le le_rfl) hcl.le fun t ht => by
      have ht' : t ∈ Icc 0 l := ⟨hc0.le.trans ht.1, ht.2⟩
      exact (div_pos (h.s_pos t ht') (h.z_pos t ht')).le
    linarith
  have h5 : rho (s c) (s l) (s 0) ≤ 1 / μ * Real.exp (96 * ((1 + μ) * w')) := by
    rw [rho_left (by linarith) (by linarith)]
    calc (s l - s c) / (s c - s 0) ≤
        (Real.exp (96 * w') / g₀ * w') / (Real.exp (-(96 * (μ * w'))) / g₀ * (μ * w')) := by
          gcongr
      _ = 1 / μ * (Real.exp (96 * w') / Real.exp (-(96 * (μ * w')))) := by field_simp
      _ = _ := by rw [← Real.exp_sub]; ring_nf
  have h6 : 0 ≤ rho (s c) (s l) (s 0) := rho_nonneg (by linarith)
  have h7 : 1 + rho (s c) (s l) (s 0) ≤ (1 + 1 / μ) * Real.exp (96 * ((1 + μ) * w')) := by
    have : 1 ≤ Real.exp (96 * ((1 + μ) * w')) := Real.one_le_exp (by positivity)
    linarith
  have h8 := Real.log_le_log (by linarith) h7
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h8
  refine h8.trans ?_
  have : (1 + μ) * w' ≤ 3.7 * w' := by norm_num at hm' ⊢; nlinarith
  linarith

/-- `1.084e-3`: "minimum of `z = s · (stretch)` in the far case". -/
noncomputable def z0 : ℝ := 1.084e-3

/-- `ζ(t) = 0.017 - (0.017 - 1.084e-3) e^{-100t}`. -/
noncomputable def zeta (t : ℝ) : ℝ := 0.017 - (0.017 - z0) * Real.exp (-100 * t)

/-- "We have `z ≥ 1.084e-3` at `t = 0`, and `dz/dt = 1 + zA ≥ 1.7 - 96 z`, so `z ≥ ζ(t)`." The
restriction "as long as `z ≤ 0.017`" of the paper is not necessary. -/
theorem zeta_le {b : ℝ} (h : Step 0 b s z A) (hA : ∀ t ∈ Icc 0 b, BoundA 96 (z t) (A t))
    (hz : z0 ≤ z 0) {t : ℝ} (ht : t ∈ Icc 0 b) : zeta t ≤ z t := by
  have hb : 0 ≤ b := ht.1.trans ht.2
  have h1 := mono_of_deriv (F := fun t => (z t - 0.017) * Real.exp (100 * t))
    (F' := fun t => (1 + z t * A t) * Real.exp (100 * t) +
      (z t - 0.017) * (Real.exp (100 * t) * (100 * 1))) (a := 0) (b := b)
    (fun t ht => ((h.dz t ht).sub_const _).mul
      (((hasDerivWithinAt_id t _).const_mul 100).exp))
    (fun t ht => by
      have h2 := ((hA t ht).dz (h.z_pos t ht)).1
      have h3 := Real.exp_pos (100 * t)
      have h4 := h.z_pos t ht
      have e : (1 + z t * A t) * Real.exp (100 * t) +
          (z t - 0.017) * (Real.exp (100 * t) * (100 * 1)) =
          (1 + z t * A t + 100 * z t - 1.7) * Real.exp (100 * t) := by ring
      simp only [e]
      exact mul_nonneg (by linarith) h3.le)
    (left_mem_Icc.2 hb) ht ht.1
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  have h5 : (z0 - 0.017) * Real.exp (-100 * t) ≤ z t - 0.017 := by
    have h6 := mul_le_mul_of_nonneg_right ((sub_le_sub_right hz 0.017).trans h1)
      (Real.exp_pos (-100 * t)).le
    rwa [mul_assoc, ← Real.exp_add, show 100 * t + -100 * t = 0 by ring, Real.exp_zero,
      mul_one] at h6
  unfold zeta
  linarith

lemma zeta_pos {t : ℝ} (ht : 0 ≤ t) : 0 < zeta t := by
  have h1 : Real.exp (-100 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold zeta z0
  generalize Real.exp (-100 * t) = y at h1 ⊢
  norm_num
  linarith

/-- "`A ≤ 1.3/ζ(t) + 100 =: B(t)`". -/
noncomputable def B (t : ℝ) : ℝ := 1.3 / zeta t + 100

lemma cont_B : ContinuousOn B (Ici 0) := by
  unfold B
  refine (continuousOn_const.div ?_ fun t ht => (zeta_pos ht).ne').add continuousOn_const
  unfold zeta
  fun_prop

/-- `∫_0^t B`. -/
noncomputable def Phi (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, B u

lemma deriv_Phi {b t : ℝ} (ht : t ∈ Icc 0 b) : HasDerivWithinAt Phi (B t) (Icc 0 b) t := by
  have hb : 0 ≤ b := ht.1.trans ht.2
  have hB : ContinuousOn B (Icc 0 b) := cont_B.mono Icc_subset_Ici_self
  -- extend `B` to a continuous function on the line
  let B' : ℝ → ℝ := fun t => B (max 0 t)
  have hB' : Continuous B' := cont_B.comp_continuous (by fun_prop) fun t => le_max_left 0 t
  have h1 : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, B' u) (B' t) t :=
    integral_hasDerivAt_right (hB'.intervalIntegrable _ _)
      hB'.aestronglyMeasurable.stronglyMeasurableAtFilter hB'.continuousAt
  have e : ∀ x ∈ Icc 0 b, Phi x = ∫ u in (0 : ℝ)..x, B' u := by
    intro x hx
    unfold Phi
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le hx.1] at hu
    simp only [B', max_eq_right hu.1]
  have e2 : B' t = B t := by simp only [B', max_eq_right ht.1]
  rw [← e2]
  exact h1.hasDerivWithinAt.congr e (e t ht)

/-- The quotient of the two explicit integrals in the proof of Lemma 8.9 (label `le:gamma`), (2). -/
noncomputable def explicit (μ w' : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..w', Real.exp (-Phi t)) / ∫ t in w'..((1 + μ) * w'), Real.exp (-Phi t)

/-- **Lemma 8.9** (label `le:gamma`), (2), the reduction to an explicit integral. "We write
`1 + ρ = 1 + ∫_W e^{-ln g}/∫_G e^{-ln g}` and bound the quotient of the integrals from above by
replacing `(ln g)'` by its upper bound `B`." Here `t` is the distance to the end of `W` closest to
`c_k`, `W` is `[0, w']` and `ê` has the parameter `(1+μ) w'`. The bounds `0.0675` and `0.018` for
`ln(1 + explicit μ w') - ln(1 + 1/μ)` are proved in `explicit_le_w` and `explicit_le_short`. "For
points that start at `s > 3.01e-4` this is true by the last part of Lemma `le:A`, because
`s ≤ 3.5e-4`": there `|A| ≤ 96`. -/
theorem gamma_two {w' μ : ℝ} (hw : 0 < w') (hm : 0 < μ) (h : Step 0 ((1 + μ) * w') s z A)
    (hA : ∀ t ∈ Icc 0 ((1 + μ) * w'), (s t ≤ 3.01e-4 → BoundA 96 (z t) (A t)) ∧
      (3.01e-4 < s t → |A t| ≤ 96)) (hz : z0 ≤ z 0) :
    Real.log (1 + rho (s 0) (s w') (s ((1 + μ) * w'))) ≤ Real.log (1 + explicit μ w') := by
  set l := (1 + μ) * w' with hl
  have hwl : w' < l := by rw [hl]; nlinarith
  have hl0 : 0 ≤ l := hw.le.trans hwl.le
  have hwm : w' ∈ Icc 0 l := ⟨hw.le, hwl.le⟩
  have hg : ∀ t ∈ Icc 0 l, 0 < z t / s t := fun t ht => div_pos (h.z_pos t ht) (h.s_pos t ht)
  have hinv : ∀ t, s t / z t = 1 / (z t / s t) := fun t => by rw [one_div_div]
  -- `Φ - ln g` is nondecreasing
  have hmono := mono_of_deriv (F := fun t => Phi t - (Real.log (z t) - Real.log (s t)))
    (F' := fun t => B t - (1 / z t + A t - 1 / z t)) (a := 0) (b := l)
    (fun t ht => (deriv_Phi ht).sub ((h.dlog_z ht).sub (h.dlog_s ht)))
    (fun t ht => by
      have h3 : A t ≤ B t := by
        unfold B
        rcases le_or_gt (s t) 3.01e-4 with hs | hs
        · -- the points between `0` and `t` start closer to the fold
          have hA' : ∀ u ∈ Icc 0 t, BoundA 96 (z u) (A u) := fun u hu => by
            have hu' : u ∈ Icc 0 l := ⟨hu.1, hu.2.trans ht.2⟩
            refine (hA u hu').1 (le_trans ?_ hs)
            have := le_ds (κ := 0) (h.sub hu.1 ht.2) hu.2 fun v hv => by
              have hv' : v ∈ Icc 0 l := ⟨hu.1.trans hv.1, hv.2.trans ht.2⟩
              exact (div_pos (h.s_pos v hv') (h.z_pos v hv')).le
            linarith
          have h1 := (abs_le.1 (((hA t ht).1 hs).abs_A_le (h.z_pos t ht))).2
          have h2 : 1.3 / z t ≤ 1.3 / zeta t :=
            div_le_div_of_nonneg_left (by norm_num) (zeta_pos ht.1)
              (zeta_le (h.sub le_rfl ht.2) hA' hz (right_mem_Icc.2 ht.1))
          linarith
        · have h1 := (abs_le.1 ((hA t ht).2 hs)).2
          have h2 : 0 ≤ 1.3 / zeta t := div_nonneg (by norm_num) (zeta_pos ht.1).le
          linarith
      linarith)
  have hlog : ∀ t ∈ Icc 0 l, Real.log (z t / s t) = Real.log (z t) - Real.log (s t) := fun t ht =>
    Real.log_div (h.z_pos t ht).ne' (h.s_pos t ht).ne'
  set κ := Real.exp (Phi w' - Real.log (z w' / s w')) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  have hs : ∀ t ∈ Icc 0 l, s t / z t = Real.exp (-Real.log (z t / s t)) := fun t ht => by
    rw [Real.exp_neg, Real.exp_log (hg t ht), hinv, one_div]
  have hW : ∀ t ∈ Icc 0 w', s t / z t ≤ κ * Real.exp (-Phi t) := by
    intro t ht
    have ht' : t ∈ Icc 0 l := ⟨ht.1, ht.2.trans hwl.le⟩
    have h1 := hmono ht' hwm ht.2
    simp only [← hlog t ht', ← hlog w' hwm] at h1
    rw [hs t ht', hκ, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hG : ∀ t ∈ Icc w' l, κ * Real.exp (-Phi t) ≤ s t / z t := by
    intro t ht
    have ht' : t ∈ Icc 0 l := ⟨hw.le.trans ht.1, ht.2⟩
    have h1 := hmono hwm ht' ht.1
    simp only [← hlog t ht', ← hlog w' hwm] at h1
    rw [hs t ht', hκ, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  -- lengths as integrals
  have hcs : ContinuousOn (fun t => s t / z t) (Icc 0 l) :=
    ContinuousOn.div (fun t ht => (h.ds t ht).continuousWithinAt)
      (fun t ht => (h.dz t ht).continuousWithinAt) fun t ht => (h.z_pos t ht).ne'
  have hcP : ContinuousOn (fun t => Real.exp (-Phi t)) (Icc 0 l) :=
    ContinuousOn.rexp (ContinuousOn.neg fun t ht => (deriv_Phi ht).continuousWithinAt)
  have hint : ∀ {F : ℝ → ℝ} {c d : ℝ}, ContinuousOn F (Icc 0 l) → 0 ≤ c → c ≤ d → d ≤ l →
      IntervalIntegrable F volume c d := by
    intro F c d hF h1 h2 h3
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h2]
    exact hF.mono (Icc_subset_Icc h1 h3)
  have hlen : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → d ≤ l → ∫ t in c..d, s t / z t = s d - s c := by
    intro c d h1 h2 h3
    have h' := h.sub h1 h3
    exact integral_eq_sub_of_hasDerivAt_of_le h2 (fun t ht => (h'.ds t ht).continuousWithinAt)
      (fun t ht => (h'.ds t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hint hcs h1 h2 h3)
  have h1 : s w' - s 0 ≤ κ * ∫ t in (0 : ℝ)..w', Real.exp (-Phi t) := by
    rw [← hlen le_rfl hw.le hwl.le, ← intervalIntegral.integral_const_mul]
    exact integral_mono_on hw.le (hint hcs le_rfl hw.le hwl.le)
      ((hint hcP le_rfl hw.le hwl.le).const_mul κ) hW
  have h2 : κ * ∫ t in w'..l, Real.exp (-Phi t) ≤ s l - s w' := by
    rw [← hlen hw.le hwl.le le_rfl, ← intervalIntegral.integral_const_mul]
    exact integral_mono_on hwl.le ((hint hcP hw.le hwl.le le_rfl).const_mul κ)
      (hint hcs hw.le hwl.le le_rfl) hG
  have h3 : 0 < ∫ t in w'..l, Real.exp (-Phi t) :=
    intervalIntegral_pos_of_pos (hint hcP hw.le hwl.le le_rfl) (fun _ => Real.exp_pos _) hwl
  have h4 : 0 ≤ s w' - s 0 := by
    rw [← hlen le_rfl hw.le hwl.le]
    exact integral_nonneg hw.le fun t ht =>
      (div_pos (h.s_pos t ⟨ht.1, ht.2.trans hwl.le⟩) (h.z_pos t ⟨ht.1, ht.2.trans hwl.le⟩)).le
  have h5 : 0 < s l - s w' := lt_of_lt_of_le (by positivity) h2
  have h6 : rho (s 0) (s w') (s l) ≤ explicit μ w' := by
    rw [rho_right (by linarith) (by linarith), explicit, ← hl]
    calc (s w' - s 0) / (s l - s w') ≤ (κ * ∫ t in (0 : ℝ)..w', Real.exp (-Phi t)) /
          (κ * ∫ t in w'..l, Real.exp (-Phi t)) := div_le_div₀ (h4.trans h1) h1 (by positivity) h2
      _ = _ := mul_div_mul_left _ _ hκ0.ne'
  have h7 : 0 ≤ rho (s 0) (s w') (s l) := rho_nonneg (by linarith)
  exact Real.log_le_log (by linarith) (by linarith)

/-! The explicit quotient is bounded without a computer: `e^{-Φ}` is compared with `1/(1+λt)`. -/

/-- If `B(t) ≤ λ/(1+λt)` on `[0, (1+μ)w']`, then `e^{-Φ(t)}(1+λt)` is nondecreasing, and the
quotient of the integrals is at most the one for `1/(1+λt)`. -/
lemma explicit_le {μ w' lam : ℝ} (hw : 0 < w') (hm : 0 < μ) (hlam : 0 < lam)
    (hB : ∀ t ∈ Icc 0 ((1 + μ) * w'), B t * (1 + lam * t) ≤ lam) :
    explicit μ w' ≤ Real.log (1 + lam * w') /
      (Real.log (1 + (1 + μ) * (lam * w')) - Real.log (1 + lam * w')) := by
  set l := (1 + μ) * w' with hl
  have hwl : w' < l := by rw [hl]; nlinarith
  have hl0 : 0 ≤ l := hw.le.trans hwl.le
  have hwm : w' ∈ Icc 0 l := ⟨hw.le, hwl.le⟩
  have hpos : ∀ t ∈ Icc 0 l, 0 < 1 + lam * t := fun t ht => by
    have := mul_nonneg hlam.le ht.1; linarith
  have hlin : ∀ t, HasDerivWithinAt (fun t => 1 + lam * t) (lam * 1) (Icc 0 l) t := fun t =>
    ((hasDerivWithinAt_id t _).const_mul lam).const_add 1
  have hmono := mono_of_deriv (F := fun t => Real.exp (-Phi t) * (1 + lam * t))
    (F' := fun t => Real.exp (-Phi t) * (-B t) * (1 + lam * t) + Real.exp (-Phi t) * (lam * 1))
    (a := 0) (b := l) (fun t ht => ((deriv_Phi ht).neg.exp).mul (hlin t))
    (fun t ht => by
      have h1 := hB t ht
      have e : Real.exp (-Phi t) * (-B t) * (1 + lam * t) + Real.exp (-Phi t) * (lam * 1) =
          Real.exp (-Phi t) * (lam - B t * (1 + lam * t)) := by ring
      simp only [e]
      exact mul_nonneg (Real.exp_pos _).le (by linarith))
  set c := Real.exp (-Phi w') * (1 + lam * w') with hc
  have hc0 : 0 < c := mul_pos (Real.exp_pos _) (hpos w' hwm)
  have hcP : ContinuousOn (fun t => Real.exp (-Phi t)) (Icc 0 l) :=
    ContinuousOn.rexp (ContinuousOn.neg fun t ht => (deriv_Phi ht).continuousWithinAt)
  have hcG : ContinuousOn (fun t => c * (lam / (1 + lam * t)) / lam) (Icc 0 l) := by
    refine ContinuousOn.div_const (continuousOn_const.mul (continuousOn_const.div ?_
      fun t ht => (hpos t ht).ne')) _
    fun_prop
  have hint : ∀ {F : ℝ → ℝ} {c d : ℝ}, ContinuousOn F (Icc 0 l) → 0 ≤ c → c ≤ d → d ≤ l →
      IntervalIntegrable F volume c d := by
    intro F c d hF h1 h2 h3
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h2]
    exact hF.mono (Icc_subset_Icc h1 h3)
  have hG : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ l → ∫ t in u..v, c * (lam / (1 + lam * t)) / lam =
      c * Real.log (1 + lam * v) / lam - c * Real.log (1 + lam * u) / lam := by
    intro u v h1 h2 h3
    have hd : ∀ t ∈ Icc 0 l, HasDerivWithinAt (fun t => c * Real.log (1 + lam * t) / lam)
        (c * (lam / (1 + lam * t)) / lam) (Icc 0 l) t := fun t ht => by
      have := (((hlin t).log (hpos t ht).ne').const_mul c).div_const lam
      simpa only [mul_one] using this
    refine integral_eq_sub_of_hasDerivAt_of_le h2
      (fun t ht => ((hd t ⟨h1.trans ht.1, ht.2.trans h3⟩).continuousWithinAt).mono
        (Icc_subset_Icc h1 h3)) (fun t ht => ?_) (hint hcG h1 h2 h3)
    exact (hd t ⟨h1.trans ht.1.le, ht.2.le.trans h3⟩).hasDerivAt
      (Icc_mem_nhds (h1.trans_lt ht.1) (ht.2.trans_le h3))
  have hGe : ∀ t ∈ Icc 0 l, c * (lam / (1 + lam * t)) / lam = c / (1 + lam * t) := fun t ht => by
    have := (hpos t ht).ne'
    field_simp
  have h1 : ∫ t in (0 : ℝ)..w', Real.exp (-Phi t) ≤ c * Real.log (1 + lam * w') / lam := by
    have h2 := integral_mono_on (μ := volume) hw.le (hint hcP le_rfl hw.le hwl.le)
      (hint hcG le_rfl hw.le hwl.le) (fun t ht => by
        have ht' : t ∈ Icc 0 l := ⟨ht.1, ht.2.trans hwl.le⟩
        rw [hGe t ht', le_div_iff₀ (hpos t ht')]
        exact hmono ht' hwm ht.2)
    rw [hG le_rfl hw.le hwl.le] at h2
    simpa using h2
  have h2 : c * Real.log (1 + lam * l) / lam - c * Real.log (1 + lam * w') / lam ≤
      ∫ t in w'..l, Real.exp (-Phi t) := by
    rw [← hG hw.le hwl.le le_rfl]
    refine integral_mono_on (μ := volume) hwl.le (hint hcG hw.le hwl.le le_rfl)
      (hint hcP hw.le hwl.le le_rfl) (fun t ht => ?_)
    have ht' : t ∈ Icc 0 l := ⟨hw.le.trans ht.1, ht.2⟩
    rw [hGe t ht', div_le_iff₀ (hpos t ht')]
    exact hmono hwm ht' ht.1
  have h3 : 0 < Real.log (1 + lam * l) - Real.log (1 + lam * w') :=
    sub_pos.2 (Real.log_lt_log (hpos w' hwm) (by nlinarith))
  have h4 : 0 ≤ Real.log (1 + lam * w') := Real.log_nonneg (by nlinarith)
  have e1 : (1 + μ) * (lam * w') = lam * l := by rw [hl]; ring
  rw [e1]
  unfold explicit
  calc _ ≤ (c * Real.log (1 + lam * w') / lam) /
        (c * Real.log (1 + lam * l) / lam - c * Real.log (1 + lam * w') / lam) :=
        div_le_div₀ (by positivity) h1 (by
          rw [← sub_div, ← mul_sub]; positivity) h2
    _ = _ := by
        rw [← sub_div, ← mul_sub, div_div_div_cancel_right₀ hlam.ne', mul_div_mul_left _ _ hc0.ne']

/-- The function `(M(E-1)+1) ln(1+My) - ME ln(1+y)` is nonnegative for `M ≥ M₀` and `0 ≤ y ≤ y₀`, if
it and its derivative with respect to `M` are nonnegative at `(M₀, y₀)`. -/
lemma psi_nonneg {E M₀ y₀ M y : ℝ} (hE : 1 < E) (hM₀ : 1 < M₀) (hM : M₀ ≤ M) (hy : 0 ≤ y)
    (hyy : y ≤ y₀)
    (h0 : 0 ≤ (M₀ * (E - 1) + 1) * Real.log (1 + M₀ * y₀) - M₀ * E * Real.log (1 + y₀))
    (h1 : 0 ≤ (E - 1) * Real.log (1 + M₀ * y₀) + (M₀ * (E - 1) + 1) * (y₀ / (1 + M₀ * y₀)) -
      E * Real.log (1 + y₀))
    (h2 : y₀ ≤ 2 * (E - 1) + M₀ * y₀ * (E - 1)) :
    0 ≤ (M * (E - 1) + 1) * Real.log (1 + M * y) - M * E * Real.log (1 + y) := by
  have hy₀ : 0 ≤ y₀ := hy.trans hyy
  have hE' : 0 < E - 1 := by linarith
  have hpos : ∀ x ∈ Icc M₀ M, 0 < 1 + x * y₀ := fun x hx => by
    have := mul_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x) hy₀; linarith
  have d0 : ∀ x, HasDerivWithinAt (fun x => 1 + x * y₀) (1 * y₀) (Icc M₀ M) x := fun x =>
    ((hasDerivWithinAt_id x _).mul_const y₀).const_add 1
  have d1 : ∀ x, HasDerivWithinAt (fun x => x * (E - 1) + 1) (1 * (E - 1)) (Icc M₀ M) x := fun x =>
    ((hasDerivWithinAt_id x _).mul_const (E - 1)).add_const 1
  have d2 : ∀ x ∈ Icc M₀ M, HasDerivWithinAt (fun x => Real.log (1 + x * y₀))
      (1 * y₀ / (1 + x * y₀)) (Icc M₀ M) x := fun x hx => (d0 x).log (hpos x hx).ne'
  have hM' : M₀ ∈ Icc M₀ M := left_mem_Icc.2 hM
  -- the derivative with respect to `M` is nondecreasing
  have m1 := mono_of_deriv
    (F := fun x => (E - 1) * Real.log (1 + x * y₀) + (x * (E - 1) + 1) * (y₀ / (1 + x * y₀)) -
      E * Real.log (1 + y₀))
    (F' := fun x => (E - 1) * (1 * y₀ / (1 + x * y₀)) + (1 * (E - 1) * (y₀ / (1 + x * y₀)) +
      (x * (E - 1) + 1) * ((0 * (1 + x * y₀) - y₀ * (1 * y₀)) / (1 + x * y₀) ^ 2)))
    (a := M₀) (b := M)
    (fun x hx => (((d2 x hx).const_mul (E - 1)).add ((d1 x).mul
      ((hasDerivWithinAt_const x _ y₀).div (d0 x) (hpos x hx).ne'))).sub_const _)
    (fun x hx => by
      have h3 := hpos x hx
      have e : (E - 1) * (1 * y₀ / (1 + x * y₀)) + (1 * (E - 1) * (y₀ / (1 + x * y₀)) +
          (x * (E - 1) + 1) * ((0 * (1 + x * y₀) - y₀ * (1 * y₀)) / (1 + x * y₀) ^ 2)) =
          y₀ * (2 * (E - 1) + x * y₀ * (E - 1) - y₀) / (1 + x * y₀) ^ 2 := by
        field_simp
        ring
      simp only [e]
      have h4 : M₀ * y₀ * (E - 1) ≤ x * y₀ * (E - 1) := by gcongr; exact hx.1
      exact div_nonneg (mul_nonneg hy₀ (by linarith)) (by positivity))
  -- so the function is nondecreasing in `M`
  have m2 := mono_of_deriv
    (F := fun x => (x * (E - 1) + 1) * Real.log (1 + x * y₀) - x * (E * Real.log (1 + y₀)))
    (F' := fun x => 1 * (E - 1) * Real.log (1 + x * y₀) +
      (x * (E - 1) + 1) * (1 * y₀ / (1 + x * y₀)) - 1 * (E * Real.log (1 + y₀)))
    (a := M₀) (b := M)
    (fun x hx => ((d1 x).mul (d2 x hx)).sub ((hasDerivWithinAt_id x _).mul_const _))
    (fun x hx => by
      have h3 := h1.trans (m1 hM' hx hx.1)
      simp only [one_mul]
      exact h3)
  have h5 : 0 ≤ (M * (E - 1) + 1) * Real.log (1 + M * y₀) - M * (E * Real.log (1 + y₀)) := by
    refine le_trans ?_ (m2 hM' (right_mem_Icc.2 hM) hM)
    simp only
    linarith
  -- in `y` the function increases up to `E - 1` and then decreases
  have hM1 : 1 < M := by linarith
  have q1 : ∀ t ∈ Icc 0 y₀, 0 < 1 + t := fun t ht => by linarith [ht.1]
  have q2 : ∀ t ∈ Icc 0 y₀, 0 < 1 + M * t := fun t ht => by nlinarith [ht.1]
  have e1 : ∀ (S : Set ℝ) (t : ℝ), 0 < 1 + t → 0 < 1 + M * t → HasDerivWithinAt
      (fun t => (M * (E - 1) + 1) * Real.log (1 + M * t) - M * E * Real.log (1 + t))
      ((M * (E - 1) + 1) * (M * 1 / (1 + M * t)) - M * E * (1 / (1 + t))) S t := fun S t k1 k2 =>
    ((((hasDerivWithinAt_id t S).const_mul M).const_add 1).log k2.ne' |>.const_mul _).sub
      ((((hasDerivWithinAt_id t S).const_add 1).log k1.ne').const_mul _)
  have e2 : ∀ t, 0 < 1 + t → 0 < 1 + M * t →
      (M * (E - 1) + 1) * (M * 1 / (1 + M * t)) - M * E * (1 / (1 + t)) =
        M * (M - 1) * (E - 1 - t) / ((1 + M * t) * (1 + t)) := fun t k1 k2 => by
    field_simp
    ring
  rcases le_total y (E - 1) with hc | hc
  · have m3 := mono_of_deriv (a := 0) (b := y)
      (fun t ht => e1 (Icc 0 y) t (q1 t ⟨ht.1, ht.2.trans hyy⟩) (q2 t ⟨ht.1, ht.2.trans hyy⟩))
      (fun t ht => by
        have k1 := q1 t ⟨ht.1, ht.2.trans hyy⟩
        have k2 := q2 t ⟨ht.1, ht.2.trans hyy⟩
        rw [e2 t k1 k2]
        exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (by linarith [ht.2])) (by positivity))
      (left_mem_Icc.2 hy) (right_mem_Icc.2 hy) hy
    simpa using m3
  · have m3 := mono_of_deriv (a := y) (b := y₀)
      (fun t ht => (e1 (Icc y y₀) t (q1 t ⟨hy.trans ht.1, ht.2⟩) (q2 t ⟨hy.trans ht.1, ht.2⟩)).neg)
      (fun t ht => by
        have k1 := q1 t ⟨hy.trans ht.1, ht.2⟩
        have k2 := q2 t ⟨hy.trans ht.1, ht.2⟩
        rw [e2 t k1 k2, neg_nonneg]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by linarith) (by linarith)) (by linarith [ht.1])) (by positivity))
      (left_mem_Icc.2 hyy) (right_mem_Icc.2 hyy) hyy
    simp only [Pi.neg_apply] at m3
    linarith

/-- The bound `ln(1 + quotient) ≤ ln(1+1/μ) + κ`, from numbers at one point. -/
lemma explicit_bound {μ w' lam W κ E M₀ a b : ℝ} (hw : 0 < w') (hwW : w' ≤ W) (hlam : 0 < lam)
    (hm : 0 < μ) (hM₀ : 1 < M₀) (hM : M₀ ≤ 1 + μ)
    (hB : ∀ t ∈ Icc 0 ((1 + μ) * w'), B t * (1 + lam * t) ≤ lam) (hE : 1 < E)
    (hEκ : E ≤ Real.exp κ) (ha : Real.exp a ≤ 1 + M₀ * (lam * W)) (hb : 1 + lam * W ≤ Real.exp b)
    (h0 : 0 ≤ (M₀ * (E - 1) + 1) * a - M₀ * E * b)
    (h1 : 0 ≤ (E - 1) * a + (M₀ * (E - 1) + 1) * (lam * W / (1 + M₀ * (lam * W))) - E * b)
    (h2 : lam * W ≤ 2 * (E - 1) + M₀ * (lam * W) * (E - 1)) :
    Real.log (1 + explicit μ w') ≤ Real.log (1 + 1 / μ) + κ := by
  have hW : 0 < W := hw.trans_le hwW
  have hy : 0 < lam * w' := mul_pos hlam hw
  have hyy : lam * w' ≤ lam * W := by gcongr
  have ha' : a ≤ Real.log (1 + M₀ * (lam * W)) := (Real.le_log_iff_exp_le (by positivity)).2 ha
  have hb' : Real.log (1 + lam * W) ≤ b := (Real.log_le_iff_le_exp (by positivity)).2 hb
  have hE0 : 0 < E - 1 := by linarith
  have k1 : (M₀ * (E - 1) + 1) * a ≤ (M₀ * (E - 1) + 1) * Real.log (1 + M₀ * (lam * W)) := by
    gcongr
  have k2 : M₀ * E * Real.log (1 + lam * W) ≤ M₀ * E * b := by gcongr
  have k3 : (E - 1) * a ≤ (E - 1) * Real.log (1 + M₀ * (lam * W)) := by gcongr
  have k4 : E * Real.log (1 + lam * W) ≤ E * b := by gcongr
  have h3 := psi_nonneg hE hM₀ hM hy.le hyy (by linarith) (by linarith) h2
  have h4 := explicit_le hw hm hlam hB
  set La := Real.log (1 + (1 + μ) * (lam * w'))
  set Lb := Real.log (1 + lam * w')
  have h5 : 0 < Lb := Real.log_pos (by linarith)
  have h6 : 0 < La - Lb := sub_pos.2 (Real.log_lt_log (by linarith) (by nlinarith))
  have h7 : 0 ≤ explicit μ w' := by
    have hwl : w' ≤ (1 + μ) * w' := by nlinarith
    exact div_nonneg (integral_nonneg hw.le fun _ _ => (Real.exp_pos _).le)
      (integral_nonneg hwl fun _ _ => (Real.exp_pos _).le)
  have h8 : 1 + explicit μ w' ≤ (1 + 1 / μ) * Real.exp κ := by
    calc 1 + explicit μ w' ≤ 1 + Lb / (La - Lb) := by linarith
      _ = La / (La - Lb) := by field_simp; ring
      _ ≤ (1 + 1 / μ) * E := by
        rw [div_le_iff₀ h6, one_add_div hm.ne', div_mul_eq_mul_div, div_mul_eq_mul_div,
          le_div_iff₀ hm]
        nlinarith
      _ ≤ _ := by gcongr
  have h9 := Real.log_le_log (by linarith) h8
  rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h9

/-- A polynomial condition that gives `B(t)(1+λt) ≤ λ`. -/
lemma B_le {lam t : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ lam - 100 * (1 + lam * t))
    (h : 1.3 * (1 + lam * t) ≤
      (lam - 100 * (1 + lam * t)) * (0.001084 + 0.015916 * (100 * t - 5000 * t ^ 2))) :
    B t * (1 + lam * t) ≤ lam := by
  have h1 : Real.exp (-100 * t) ≤ 1 - 100 * t + 5000 * t ^ 2 := by
    have h2 := Real.quadratic_le_exp_of_nonneg (x := 100 * t) (by positivity)
    have h3 : Real.exp (-100 * t) * Real.exp (100 * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-100 * t)
    have h5 : Real.exp (-100 * t) * (1 + 100 * t + (100 * t) ^ 2 / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h2 h4.le).trans_eq h3
    have h6 : 0 < 1 + 100 * t + (100 * t) ^ 2 / 2 := by positivity
    rw [← le_div_iff₀ h6] at h5
    refine h5.trans ?_
    rw [div_le_iff₀ h6]
    have : 0 ≤ t ^ 4 := by positivity
    nlinarith
  have h2 : 0.001084 + 0.015916 * (100 * t - 5000 * t ^ 2) ≤ zeta t := by
    unfold zeta z0
    generalize Real.exp (-100 * t) = y at h1 ⊢
    norm_num at h1 ⊢
    linarith
  have h3 := h.trans (mul_le_mul_of_nonneg_left h2 hq)
  have h4 := zeta_pos ht
  unfold B
  have e : (1.3 / zeta t + 100) * (1 + lam * t) = 1.3 * (1 + lam * t) / zeta t +
      100 * (1 + lam * t) := by ring
  rw [e, ← le_sub_iff_add_le, div_le_iff₀ h4]
  exact h3

/-- The explicit bound is "at most `0.0675`" if `w' ≤ w`, for the range of `μ` that occurs. -/
theorem explicit_le_w {μ w' : ℝ} (hw : 0 < w') (hww : w' ≤ w) (hm : 1.41 ≤ μ) (hm' : μ ≤ 2.7) :
    Real.log (1 + explicit μ w') ≤ Real.log (1 + 1 / μ) + 0.0675 := by
  have hm0 : 0 < μ := by norm_num at hm; linarith
  have hEκ : (1.06983 : ℝ) ≤ Real.exp 0.0675 :=
    le_exp_of_series (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  unfold w at hww
  rcases le_total μ 1.9 with hc | hc
  · refine explicit_bound (lam := 1307) (W := 1.153e-4) (E := 1.06983) (M₀ := 2.41) (a := 0.30982)
      (b := 0.140368) hw hww (by norm_num) hm0 (by norm_num) (by norm_num at hm ⊢; linarith) ?_
      (by norm_num) hEκ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · intro t ht
      have h1 : t ≤ 3.3437e-4 := by
        refine ht.2.trans ?_
        calc (1 + μ) * w' ≤ (1 + 1.9) * 1.153e-4 := by gcongr
          _ ≤ _ := by norm_num
      have h0 := ht.1
      norm_num at h1
      refine B_le h0 (by linarith) ?_
      norm_num
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) h0]
    · exact exp_le_of_series (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    · exact le_exp_of_series (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine explicit_bound (lam := 1320) (W := 1.153e-4) (E := 1.06983) (M₀ := 2.9) (a := 0.365592)
      (b := 0.14167) hw hww (by norm_num) hm0 (by norm_num) (by norm_num at hc ⊢; linarith) ?_
      (by norm_num) hEκ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · intro t ht
      have h1 : t ≤ 4.2661e-4 := by
        refine ht.2.trans ?_
        calc (1 + μ) * w' ≤ (1 + 2.7) * 1.153e-4 := by gcongr
          _ ≤ _ := by norm_num
      have h0 := ht.1
      norm_num at h1
      refine B_le h0 (by linarith) ?_
      norm_num
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) h0]
    · exact exp_le_of_series (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    · exact le_exp_of_series (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- The explicit bound is "at most `0.018` if `w' ≤ 2.74e-5`". -/
theorem explicit_le_short {μ w' : ℝ} (hw : 0 < w') (hww : w' ≤ 2.74e-5) (hm : 1.41 ≤ μ)
    (hm' : μ ≤ 2.7) : Real.log (1 + explicit μ w') ≤ Real.log (1 + 1 / μ) + 0.018 := by
  have hm0 : 0 < μ := by norm_num at hm; linarith
  refine explicit_bound (lam := 1300) (W := 2.74e-5) (E := 1.018162) (M₀ := 2.41) (a := 0.082357)
    (b := 0.0350004) hw hww (by norm_num) hm0 (by norm_num) (by norm_num at hm ⊢; linarith) ?_
    (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · intro t ht
    have h1 : t ≤ 1.0138e-4 := by
      refine ht.2.trans ?_
      calc (1 + μ) * w' ≤ (1 + 2.7) * 2.74e-5 := by gcongr
        _ ≤ _ := by norm_num
    have h0 := ht.1
    norm_num at h1
    refine B_le h0 (by linarith) ?_
    norm_num
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) h0]
  · exact le_exp_of_series (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact exp_le_of_series (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact le_exp_of_series (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- **Lemma 8.9** (label `le:gamma`), (2). "If `W` is between `c_k` and `ê`, and if
`1.41 ≤ μ ≤ 2.7`, then `ln(1+ρ) - ln(1+ρ')` is at most `0.0675`, and at most `0.018` if
`w' ≤ 2.74e-5`." -/
theorem gamma_beyond {w' μ : ℝ} (hw : 0 < w') (hww : w' ≤ w) (hm : 1.41 ≤ μ) (hm' : μ ≤ 2.7)
    (h : Step 0 ((1 + μ) * w') s z A)
    (hA : ∀ t ∈ Icc 0 ((1 + μ) * w'), (s t ≤ 3.01e-4 → BoundA 96 (z t) (A t)) ∧
      (3.01e-4 < s t → |A t| ≤ 96)) (hz : z0 ≤ z 0) :
    Real.log (1 + rho (s 0) (s w') (s ((1 + μ) * w'))) - Real.log (1 + 1 / μ) ≤ 0.0675 ∧
      (w' ≤ 2.74e-5 →
        Real.log (1 + rho (s 0) (s w') (s ((1 + μ) * w'))) - Real.log (1 + 1 / μ) ≤ 0.018) := by
  have hm0 : 0 < μ := by norm_num at hm; linarith
  have h1 := gamma_two hw hm0 h hA hz
  refine ⟨?_, fun h2 => ?_⟩
  · linarith [explicit_le_w hw hww hm hm']
  · linarith [explicit_le_short hw h2 hm hm']

end gamma

/-! ### The induction of Proposition 8.10 (label `pr:rec`) -/

section assembly

variable {s z A : ℝ → ℝ}

lemma alphaBound_mono {m w' : ℝ} {k : ℕ} (hm : 0 < m) (hw : w' ≤ wk k) :
    alphaBound m w' ≤ alphaBound m (wk k) := by
  have : (0 : ℝ) < w := by norm_num [w]
  unfold alphaBound
  gcongr

lemma log_n_eq {k : ℕ} (hk : k ∈ Finset.Icc 1 3) :
    Real.log (1 + 1 / n k) = Pi (k - 1) := by
  have hPi : 0 < Pi (k - 1) := Pi_pos _ (by simp only [Finset.mem_Icc] at hk ⊢; omega)
  have hexp : 1 < Real.exp (Pi (k - 1)) := Real.one_lt_exp_iff.2 hPi
  rw [n, one_div_one_div, add_sub_cancel, Real.log_exp]

/-- **Proof of `(B_k)` in the window case.** The point `e` is between the image of `c_k` and `W`, at
distance `n_k w'` from `W`; it exists by `(A_{k-1})`. Let `q` be its distance to `c_k` at time `m_k`
and `W_{m_k} = [α, β]`. The estimate of Lemma `le:alpha` is the hypothesis `h1`, see `alpha_between`
and `alpha_tail`. "By (a) in Section `ss:para`, `2 L_k ≤ ln(1+ρ*) ≤ Π_{k-1} + η_k = 2 R_k`."
"Between `m_k` and `m_{k-1}` the logarithm of the stretch is `ln s + h` up to a constant, so the
loss is at most `L_k + η(w') ≤ R_k + η_k`." -/
theorem B_window {k : ℕ} (hk : k ∈ Finset.Icc 1 3) {α β q w' : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hq0 : 0 ≤ q) (hq : q < α) (hw : w' ≤ wk k)
    (h1 : |Real.log (1 + rho (α ^ 2) (β ^ 2) (q ^ 2)) - Real.log (1 + 1 / n k)| ≤
      alphaBound (n k) w')
    {gs gt ss st hs ht : ℝ} (hss : ss ∈ Icc α β) (hst : st ∈ Icc α β)
    (hgs : gs = Real.log ss + hs) (hgt : gt = Real.log st + ht) (hvar : |hs - ht| ≤ etaFun w') :
    Real.log (β / α) ≤ R k ∧ |gs - gt| ≤ R k + eta k := by
  have h2 := (two_log_le hα hαβ hq0 hq).2.2
  have h3 := (alphaBound_mono (n_pos hk) hw).trans (alphaBound_le hk).1
  have h4 := (abs_le.1 h1).2
  rw [log_n_eq hk] at h4
  have h5 : etaFun w' ≤ eta k := by
    have : (0 : ℝ) < w := by norm_num [w]
    unfold eta etaFun
    gcongr
  have hR : R k = 1 / 2 * (Pi (k - 1) + eta k) := rfl
  have h6 : Real.log (β / α) ≤ R k := by rw [hR]; linarith
  refine ⟨h6, ?_⟩
  have h7 : |Real.log ss - Real.log st| ≤ Real.log (β / α) := by
    have hs0 : 0 < ss := hα.trans_le hss.1
    have ht0 : 0 < st := hα.trans_le hst.1
    rw [Real.log_div (hα.trans_le hαβ).ne' hα.ne', abs_le]
    have := Real.log_le_log hα hss.1
    have := Real.log_le_log hα hst.1
    have := Real.log_le_log hs0 hss.2
    have := Real.log_le_log ht0 hst.2
    constructor <;> linarith
  have e : gs - gt = (Real.log ss - Real.log st) + (hs - ht) := by rw [hgs, hgt]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **Proof of `(A_k)`, window case, when `W` is between `c_k` and `ê`**, and `ê` is at distance
`0.99 n_k w'` from `W`. "By (b) in Section `ss:para` and by Lemma `le:alpha` we have
`ln(1+ρ) ≤ Π_{k-1} + ζ₀ + η_k + L_k/2 ≤ Π_k`." The hypothesis `h1` is the estimate of Lemma
`le:alpha`, see `alpha_beyond`, and `hL` comes from the proof of `(B_k)`. -/
theorem A_window {k : ℕ} (hk : k ∈ Finset.Icc 1 3) {α β q w' : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hq : β < q) (hw : w' ≤ wk k)
    (h1 : |Real.log (1 + rho (α ^ 2) (β ^ 2) (q ^ 2)) - Real.log (1 + 1 / (0.99 * n k))| ≤
      alphaBound (0.99 * n k) w')
    (hL : Real.log (β / α) ≤ R k) : Real.log (1 + rho α β q) ≤ Pi k := by
  have h2 := (log_le_right hα hαβ hq).2
  have h3 := (alphaBound_mono (mul_pos (by norm_num) (n_pos hk)) hw).trans (alphaBound_le hk).2
  have h4 := (abs_le.1 h1).2
  have h5 := log_n_le hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩
  have h6 := (Pi_step j hL).1
  rw [Nat.add_sub_cancel] at h5
  linarith

/-- **Proof of `(A_k)`, far case.** The hypothesis `h1` is the conclusion of Lemma `le:gamma`: the
effect of the step is at most `370 w'`, or `0.0675` for `k = 1` and `0.018` for `k = 2, 3`. "So
`ln(1+ρ) ≤ Π_{k-1} + ζ₀ + R_k/2 ≤ Π_k`." -/
theorem A_far {k : ℕ} (hk : k ∈ Finset.Icc 1 3) {ρ w' : ℝ} (hw : w' ≤ w)
    (h1 : Real.log (1 + ρ) - Real.log (1 + 1 / (0.99 * n k)) ≤
      max (370 * w') (if k = 1 then 0.0675 else 0.018)) : Real.log (1 + ρ) ≤ Pi k := by
  obtain ⟨a1, a2, a3, a4⟩ := effect_gamma_le
  have h2 : max (370 * w') (if k = 1 then 0.0675 else 0.018) ≤ 1 / 2 * R k := by
    refine max_le (a4 k hk w' hw) ?_
    simp only [Finset.mem_Icc] at hk
    obtain ⟨b1, b2⟩ := hk
    interval_cases k
    · simpa using a1
    · simpa using a2
    · simpa using a3
  have h5 := log_n_le hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩
  have h6 := (Pi_step j le_rfl).2
  rw [Nat.add_sub_cancel] at h5
  linarith

/-- **Proof of `(A_k)` if `c_k` is between `e` and `W`.** "By (c), `ln(1+ρ(e)) ≤ L_k`." Then
`L_k ≤ R_k ≤ Π_k` in the window case, and `L_k ≤ w'/1.084e-3 ≤ 0.107 ≤ Π_k` in the far
case. -/
theorem A_opposite {k : ℕ} (hk : k ∈ Finset.Icc 1 3) {α β q w' : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hq : q ≤ 0) (hw : w' ≤ w)
    (hL : Real.log (β / α) ≤ R k ∨ Real.log (β / α) ≤ w' / 1.084e-3) :
    Real.log (1 + rho α β q) ≤ Pi k := by
  have h1 := (log_le_opposite hα hαβ hq).2
  obtain ⟨h2, h3, h4⟩ := L_le hk hw
  rcases hL with h | h
  · linarith
  · linarith

end assembly

/-! ### Older passages, Section 8.8 (label `ss:old`) -/

/-- **Section 8.8** (label `ss:old`). Let `T x` be the abscissa at time `n` of the point at distance
`x` from `c_k`, and `g` the stretch from `m_k` to `n`. By (C8) `x g(x) ≥ Y̲_k`. "Therefore
`L_k = ∫ ds/s ≤ (1/Y̲_k) ∫ g(s) ds = |W_n|/Y̲_k ≤ w/Y̲_k`." -/
theorem older_L {T g : ℝ → ℝ} {α β y : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hy : 0 < y)
    (hT : ∀ x ∈ Icc α β, HasDerivWithinAt T (g x) (Icc α β) x)
    (hg : ∀ x ∈ Icc α β, y ≤ x * g x) (hw : T β - T α ≤ w) : Real.log (β / α) ≤ w / y := by
  have h1 := mono_of_deriv (F := fun x => T x / y - Real.log x)
    (F' := fun x => g x / y - 1 / x) (a := α) (b := β)
    (fun x hx => ((hT x hx).div_const y).sub
      ((hasDerivWithinAt_id x _).log (hα.trans_le hx.1).ne'))
    (fun x hx => by
      have hx0 : 0 < x := hα.trans_le hx.1
      rw [sub_nonneg, div_le_div_iff₀ hx0 hy, one_mul, mul_comm (g x)]
      exact hg x hx)
    (left_mem_Icc.2 hαβ) (right_mem_Icc.2 hαβ) hαβ
  simp only at h1
  rw [Real.log_div (hα.trans_le hαβ).ne' hα.ne']
  have h2 : T β / y - T α / y ≤ w / y := by rw [← sub_div]; gcongr
  linarith

/-- "For the second inequality we use that the stretch from `m_{k-1}` to `n` is at least
`Y̲_{k-1}/d₀`": `|W_{m_{k-1}}| ≤ w d₀/Y̲_{k-1}`. -/
theorem older_len {T g : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b) (hy : 0 < y)
    (hT : ∀ x ∈ Icc a b, HasDerivWithinAt T (g x) (Icc a b) x)
    (hg : ∀ x ∈ Icc a b, y / d0 ≤ g x) (hw : T b - T a ≤ w) : b - a ≤ w * d0 / y := by
  have h1 := mono_of_deriv (F := fun x => T x - y / d0 * x) (F' := fun x => g x - y / d0 * 1)
    (a := a) (b := b)
    (fun x hx => (hT x hx).sub ((hasDerivWithinAt_id x _).const_mul _))
    (fun x hx => by have := hg x hx; linarith)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only at h1
  have hd : (0 : ℝ) < d0 := by norm_num [d0]
  have h2 : y / d0 * (b - a) ≤ w := by linarith
  rw [le_div_iff₀ hy]
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at h2
  linarith

end HenonNewhouse.Distortion
