import Mathlib

/-!
# The distance of two graphs and the distortion estimate

* `LogLip.integral`, `Images.logLip`, `Images.logLip_dist`: Lemma `le:logdist`. The logarithm of the
  distance of two graphs is Lipschitz, and one step replaces the constant `Λ` by `(Λ + L)/A₋`.
* `strip_recursion`, `strip_slope`: the last part of the proof of Lemma `le:strip` (seven steps).
* `thin_recursion`: Step 2 of the proof of Lemma `le:thin` (all times).
* `outside_sum`, `variation_between`: the variation of `ln |T^y|` between two arrivals in the
  proof of Lemma `le:dist`.
* `Passages.length_le`, `Passages.variation_le`: the backward induction of Lemma `le:dist`: the
  lengths satisfy `L_i ≤ 40^{-i} · 1.01w` and the total variation is at most `0.06`.
* `bootstrap`, `other_lengths`: the continuity argument at the beginning of the proof of Lemma
  `le:dist` and the bounds for the lengths at the other times.

The last sentence of Lemma `le:dist`, "So in `S` `|Û \ U| ≥ N |U|`, `N = 3.8e32`", is
`Tangency.Model.length_ratio` in the file `Tangency.lean`.
-/

open Finset Set MeasureTheory

namespace RosslerNewhouse.Distortion

/-! ### Lemma `le:logdist` -/

/-- `ln |f|` is Lipschitz with constant `K` on `s`. -/
def LogLip (K : ℝ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, |Real.log (|f x|) - Real.log (|f y|)| ≤ K * |x - y|

/-- A function that is continuous and not zero on `[0, 1]` has a constant sign. So the modulus of
its integral is the integral of its modulus, and it is positive. -/
lemma abs_integral {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 1))
    (h0 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, f θ ≠ 0) :
    |∫ θ in (0 : ℝ)..1, f θ| = ∫ θ in (0 : ℝ)..1, |f θ| ∧ 0 < ∫ θ in (0 : ℝ)..1, |f θ| := by
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hpos : 0 < ∫ θ in (0 : ℝ)..1, |f θ| :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hc.abs.intervalIntegrable_of_Icc zero_le_one)
      (fun θ hθ => abs_pos.2 (h0 θ (Set.Ioo_subset_Icc_self hθ))) one_pos
  refine ⟨?_, hpos⟩
  have hsign : (∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f θ) ∨ ∀ θ ∈ Set.Icc (0 : ℝ) 1, f θ ≤ 0 := by
    by_contra h
    push Not at h
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := h
    obtain ⟨z, hz, h⟩ := isPreconnected_Icc.intermediate_value hx hy hc
      (show (0 : ℝ) ∈ Set.Icc (f x) (f y) from ⟨hx'.le, hy'.le⟩)
    exact h0 z hz h
  rcases hsign with h | h
  · have e : ∫ θ in (0 : ℝ)..1, |f θ| = ∫ θ in (0 : ℝ)..1, f θ :=
      intervalIntegral.integral_congr fun θ hθ => abs_of_nonneg (h θ (hu ▸ hθ))
    rw [e] at hpos ⊢
    exact abs_of_pos hpos
  · have e : ∫ θ in (0 : ℝ)..1, |f θ| = -∫ θ in (0 : ℝ)..1, f θ := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ hθ => abs_of_nonpos (h θ (hu ▸ hθ))
    rw [e] at hpos ⊢
    exact abs_of_neg (by linarith)

/-- "The number `∂_θ Φ_θ` has a constant sign." "There we can integrate the inequality over `θ` and
obtain the statement on `Φ_1 - Φ_0`": if `ln |f_θ|` is Lipschitz with constant `K` for every `θ`,
then so is `ln |∫ f_θ dθ|`. -/
theorem LogLip.integral {f : ℝ → ℝ → ℝ} {K : ℝ} {s : Set ℝ}
    (hc : ∀ Y ∈ s, ContinuousOn (fun θ => f θ Y) (Set.Icc 0 1))
    (h0 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ Y ∈ s, f θ Y ≠ 0)
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) 1, LogLip K (f θ) s) :
    LogLip K (fun Y => ∫ θ in (0 : ℝ)..1, f θ Y) s := by
  have key : ∀ x ∈ s, ∀ y ∈ s, Real.log (|∫ θ in (0 : ℝ)..1, f θ x|) -
      Real.log (|∫ θ in (0 : ℝ)..1, f θ y|) ≤ K * |x - y| := by
    intro x hx y hy
    obtain ⟨e1, p1⟩ := abs_integral (hc x hx) fun θ hθ => h0 θ hθ x hx
    obtain ⟨e2, p2⟩ := abs_integral (hc y hy) fun θ hθ => h0 θ hθ y hy
    rw [e1, e2, ← Real.log_div p1.ne' p2.ne', Real.log_le_iff_le_exp (div_pos p1 p2),
      div_le_iff₀ p2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hc x hx).abs.intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul (hc y hy).abs).intervalIntegrable_of_Icc zero_le_one) fun θ hθ => ?_
    have q1 := abs_pos.2 (h0 θ hθ x hx)
    have q2 := abs_pos.2 (h0 θ hθ y hy)
    have h1 := (abs_le.1 (h θ hθ x hx y hy)).2
    rwa [← Real.log_div q1.ne' q2.ne', Real.log_le_iff_le_exp (div_pos q1 q2),
      div_le_iff₀ q2] at h1
  intro x hx y hy
  have h1 := key y hy x hx
  rw [abs_sub_comm y x] at h1
  exact abs_le.2 ⟨by linarith, key x hx y hy⟩

/-- If `ln |d|` is Lipschitz with constant `K`, then `|d'| ≤ K |d|`. For the distance `d` of two
graphs, `d'` is the difference of their slopes at the same abscissa. -/
lemma LogLip.slope_le {d : ℝ → ℝ} {d' K x : ℝ} {s : Set ℝ} (h : LogLip K d s) (hK : 0 ≤ K)
    (hs : s ∈ nhds x) (hd : HasDerivAt d d' x) (h0 : d x ≠ 0) : |d'| ≤ K * |d x| := by
  have h1 : ‖d' / d x‖ ≤ K := by
    refine (hd.log h0).le_of_lip' hK ?_
    filter_upwards [hs] with y hy
    have := h y hy x (mem_of_mem_nhds hs)
    rwa [Real.log_abs, Real.log_abs] at this
  rwa [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 h0)] at h1

/-- The hypotheses of Lemma `le:logdist`: "Let `φ_θ`, `0 ≤ θ ≤ 1`, be a smooth family of graphs
[...] and let `Φ_θ` be their images." Here `g θ` is `∂_θ φ_θ`, `y θ Y` is the abscissa of the
point of the graph of `φ_θ` that is mapped to the abscissa `Y`, and `q θ x` is `det DP/A` at the
point of this graph with abscissa `x`. The interval `s` consists of abscissas over which all `Φ_θ`
are defined. -/
structure Images (Φ g y A q : ℝ → ℝ → ℝ) (s : Set ℝ) (Am L Λ : ℝ) : Prop where
  /-- `s` is an interval. -/
  convex : Convex ℝ s
  /-- `A₋ > 0`. -/
  Am_pos : 0 < Am
  /-- `L ≥ 0`. -/
  L_nonneg : 0 ≤ L
  /-- `Λ ≥ 0`. -/
  Λ_nonneg : 0 ≤ Λ
  /-- "Since `|dy/dY| = 1/|A| ≤ 1/A₋`". -/
  deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ Y ∈ s, HasDerivWithinAt (y θ) (1 / A θ Y) s Y
  /-- "Suppose that along these graphs `|A| ≥ A₋`". -/
  A_ge : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ Y ∈ s, Am ≤ |A θ Y|
  /-- "and that the derivative of `ln τ` along them with respect to `y` is at most `L` in modulus."
  Here `τ = |det DP/A|`. -/
  lip_q : ∀ θ ∈ Set.Icc (0 : ℝ) 1, LogLip L (q θ) (y θ '' s)
  /-- "If `ln |∂_θ φ_θ|` is Lipschitz in `y` with constant `Λ` for every `θ`". -/
  lip_g : ∀ θ ∈ Set.Icc (0 : ℝ) 1, LogLip Λ (g θ) (y θ '' s)
  /-- `det DP > 0` by (F1). -/
  q_ne : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ y θ '' s, q θ x ≠ 0
  /-- `∂_θ φ_θ ≠ 0`. -/
  g_ne : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ y θ '' s, g θ x ≠ 0
  /-- Formula `eq:tc`: `∂_θ Φ_θ(Y) = (det DP/A) ∂_θ φ_θ(y)`. -/
  tc : ∀ Y ∈ s, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun θ => Φ θ Y) (q θ (y θ Y) * g θ (y θ Y)) (Set.Icc 0 1) θ
  /-- The family `Φ_θ` is smooth in `θ`. -/
  cont : ∀ Y ∈ s, ContinuousOn (fun θ => q θ (y θ Y) * g θ (y θ Y)) (Set.Icc 0 1)

namespace Images

variable {Φ g y A q : ℝ → ℝ → ℝ} {s : Set ℝ} {Am L Λ : ℝ}

/-- **Lemma `le:logdist`**, first part: "`ln |∂_θ Φ_θ|` [...] Lipschitz with constant
`(Λ + L)/A₋`". -/
theorem logLip (H : Images Φ g y A q s Am L Λ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    LogLip ((Λ + L) / Am) (fun Y => q θ (y θ Y) * g θ (y θ Y)) s := by
  intro Y hY Y' hY'
  have m := Set.mem_image_of_mem (y θ) hY
  have m' := Set.mem_image_of_mem (y θ) hY'
  have h1 : |y θ Y - y θ Y'| ≤ 1 / Am * |Y - Y'| :=
    H.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun Z hZ => H.deriv θ hθ Z hZ)
      (fun Z hZ => by
        rw [Real.norm_eq_abs, abs_div, abs_one]
        exact one_div_le_one_div_of_le H.Am_pos (H.A_ge θ hθ Z hZ)) hY' hY
  have h2 := H.lip_q θ hθ _ m _ m'
  have h3 := H.lip_g θ hθ _ m _ m'
  have hL := H.L_nonneg
  have hΛ := H.Λ_nonneg
  simp only [abs_mul]
  rw [Real.log_mul (abs_pos.2 (H.q_ne θ hθ _ m)).ne' (abs_pos.2 (H.g_ne θ hθ _ m)).ne',
    Real.log_mul (abs_pos.2 (H.q_ne θ hθ _ m')).ne' (abs_pos.2 (H.g_ne θ hθ _ m')).ne',
    add_sub_add_comm]
  calc _ ≤ L * |y θ Y - y θ Y'| + Λ * |y θ Y - y θ Y'| := (abs_add_le _ _).trans (add_le_add h2 h3)
    _ = (Λ + L) * |y θ Y - y θ Y'| := by ring
    _ ≤ (Λ + L) * (1 / Am * |Y - Y'|) := by gcongr
    _ = (Λ + L) / Am * |Y - Y'| := by ring

/-- **Lemma `le:logdist`**, second part: "`ln |Φ_1 - Φ_0|` [...] Lipschitz with constant
`(Λ + L)/A₋`". -/
theorem logLip_dist (H : Images Φ g y A q s Am L Λ) :
    LogLip ((Λ + L) / Am) (fun Y => Φ 1 Y - Φ 0 Y) s := by
  have e : ∀ Y ∈ s, ∫ θ in (0 : ℝ)..1, q θ (y θ Y) * g θ (y θ Y) = Φ 1 Y - Φ 0 Y := by
    intro Y hY
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun θ hθ => (H.tc Y hY θ hθ).continuousWithinAt)
      (fun θ hθ => (H.tc Y hY θ (Set.Ioo_subset_Icc_self hθ)).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2))
      ((H.cont Y hY).intervalIntegrable_of_Icc zero_le_one)
  have h := LogLip.integral (f := fun θ Y => q θ (y θ Y) * g θ (y θ Y)) H.cont
    (fun θ hθ Y hY => mul_ne_zero (H.q_ne θ hθ _ (Set.mem_image_of_mem _ hY))
      (H.g_ne θ hθ _ (Set.mem_image_of_mem _ hY))) fun θ hθ => H.logLip hθ
  intro Y hY Y' hY'
  have := h Y hY Y' hY'
  simp only [e Y hY, e Y' hY'] at this
  exact this

/-- The hypotheses are satisfied by an example: the linear map `(y, u) ↦ (2y, u/4)` and the
horizontal lines `φ_θ = θ`. -/
theorem consistent : Images (fun θ _ => θ / 4) (fun _ _ => 1) (fun _ Y => Y / 2) (fun _ _ => 2)
    (fun _ _ => 1 / 4) Set.univ 2 0 0 where
  convex := convex_univ
  Am_pos := two_pos
  L_nonneg := le_rfl
  Λ_nonneg := le_rfl
  deriv _ _ Y _ := ((hasDerivAt_id Y).div_const 2).hasDerivWithinAt
  A_ge _ _ _ _ := by norm_num
  lip_q _ _ _ _ _ _ := by simp
  lip_g _ _ _ _ _ _ := by simp
  q_ne _ _ _ _ := by norm_num
  g_ne _ _ _ _ := one_ne_zero
  tc _ _ θ _ := by simpa using ((hasDerivAt_id θ).div_const 4).hasDerivWithinAt
  cont _ _ := continuousOn_const

end Images

/-- "If `A₋ ≥ 0.156`, one can take `L = 1.6e15`": the numbers of the last three sentences of the
proof, with `μ₀ = 1e-4`. -/
lemma logdist_const : (2 * 5.08 * 7.5e-7 + 5.71 * 2.6e-3 : ℝ) * (1 + 1e-4) < 1.5e-2 ∧
    (1.87 + 3.05 * 2.5 : ℝ) / 0.156 < 61 ∧ (1.5e-2 : ℝ) / 1e-17 + 61 < 1.6e15 := by norm_num

/-! ### Lemma `le:strip` -/

/-- The slope of the image of a vector of slope `m` is `(α + β m)/(a + b m)`. For two vectors at the
same point the difference of the slopes is multiplied by `det DP/(A A')`. This is used for "The
slopes of `v` and of the curve of this family through `x` differ by at most
`1e-4 ∏ (det DP/A²) < 1e-90`". -/
lemma image_slope_sub {a b α β m m' : ℝ} (h : a + b * m ≠ 0) (h' : a + b * m' ≠ 0) :
    (α + β * m) / (a + b * m) - (α + β * m') / (a + b * m') =
      (a * β - b * α) * (m - m') / ((a + b * m) * (a + b * m')) := by
  rw [div_sub_div _ _ h h']; congr 1; ring

/-- "By (F3) we can use Lemma `le:logdist` seven times with `A₋ = 1/2`. After seven steps the
Lipschitz constant is at most `(2 + 2² + … + 2⁷) · 1.6e15 < 4.1e17`." The number `Λ i` is the
constant after `i` steps. -/
theorem strip_recursion {Λ : ℕ → ℝ} (h0 : Λ 0 = 0)
    (h : ∀ i < 7, Λ (i + 1) ≤ (Λ i + 1.6e15) / (1 / 2)) : Λ 7 < 4.1e17 := by
  have h1 := h 0 (by norm_num)
  have h2 := h 1 (by norm_num)
  have h3 := h 2 (by norm_num)
  have h4 := h 3 (by norm_num)
  have h5 := h 4 (by norm_num)
  have h6 := h 5 (by norm_num)
  have h7 := h 6 (by norm_num)
  norm_num [h0] at h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith

/-- "their vertical distances are at most `2η · 10^{-93.35} < 1e-100`", `η = 1e-7`. -/
lemma strip_width : 2 * 1e-7 * (10 : ℝ) ^ (-93.35 : ℝ) < 1e-100 := by
  have e : (10 : ℝ) ^ (-93.35 : ℝ) = 10 ^ (-0.35 : ℝ) * 1e-93 := by
    have : (1e-93 : ℝ) = 10 ^ (-93 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), show (93 : ℝ) = ((93 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    rw [this, ← Real.rpow_add (by norm_num)]; norm_num
  have h : (10 : ℝ) ^ (-0.35 : ℝ) < 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), one_div]
    refine inv_strictAnti₀ (by norm_num) ?_
    -- `2^20 < 10^7`
    have h1 : (2 : ℝ) = (2 ^ (20 : ℕ)) ^ (0.05 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2 : (10 : ℝ) ^ (0.35 : ℝ) = (10 ^ (7 : ℕ)) ^ (0.05 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]
    nth_rewrite 1 [h1]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [e]
  norm_num at h ⊢
  linarith

/-- The conclusion of Lemma `le:strip`: "So the slopes of the two curves at the same abscissa differ
by at most `4.1e17` times their distance, that is, by less than `1e-82`. Together with the first
part of the proof this gives `1e-78`." Here `δ` is the distance of the two curves, `δ'` the
difference of their slopes (see `LogLip.slope_le`), and `m` the difference of the slopes of `v` and
of `ℓ_W`. -/
theorem strip_slope {δ δ' m : ℝ} (h1 : |δ'| ≤ 4.1e17 * |δ|)
    (h2 : |δ| ≤ 2 * 1e-7 * (10 : ℝ) ^ (-93.35 : ℝ)) (h3 : m ≤ 1e-90 + |δ'|) :
    |δ'| < 1e-82 ∧ m ≤ 1e-78 := by
  have h5 := h2.trans strip_width.le
  norm_num at h1 h3 h5 ⊢
  constructor <;> linarith

/-! ### Lemma `le:thin` -/

/-- The start of Step 2: "graphs over `A₀` at distance at least `3.9e-16`, with slopes at most
`2.3e-6`. So over `A₀` the logarithm of their distance has a Lipschitz constant less than `1.2e10`."
"Over `A₀` we can take `L = 9e10` by (F10). So the constant over `N₀` is less than `1e15`." -/
lemma thin_start : (2 * 2.3e-6 : ℝ) / 3.9e-16 < 1.2e10 ∧ (1.2e10 + 9e10 : ℝ) / 1.21 < 1e15 := by
  norm_num

/-- Step 2: "At each of the next steps the constant `Λ` is replaced by at most `(Λ + 1.6e15)/1.21`,
since `|A| ≥ 1.21` over `A₀`, `B₀` and `D₀`. So it remains less than `1.6e15/0.21 < 1e16`." -/
theorem thin_recursion {Λ : ℕ → ℝ} (h0 : Λ 0 < 1e15)
    (h : ∀ n, Λ (n + 1) ≤ (Λ n + 1.6e15) / 1.21) (n : ℕ) :
    Λ n < 1.6e15 / 0.21 ∧ (1.6e15 : ℝ) / 0.21 < 1e16 := by
  refine ⟨?_, by norm_num⟩
  induction n with
  | zero => exact h0.trans (by norm_num)
  | succ n ih =>
    refine (h n).trans_lt ?_
    norm_num at ih ⊢
    linarith

/-! ### Lemma `le:dist`: the variation between two arrivals -/

/-- "`∑_k min(1/1.757, 7.5 · 1.15^{-k}) < 16`", for every finite number of steps. -/
lemma outside_sum (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, min (1 / 1.757 : ℝ) (7.5 * (1 / 1.15) ^ k) < 16 := by
  -- the first 18 terms
  have h1 : ∀ m ≤ 18, ∑ k ∈ Finset.Icc 1 m, min (1 / 1.757 : ℝ) (7.5 * (1 / 1.15) ^ k) ≤
      18 / 1.757 := by
    intro m hm
    refine (Finset.sum_le_card_nsmul _ _ (1 / 1.757) fun k _ => min_le_left _ _).trans ?_
    rw [Nat.card_Icc, nsmul_eq_mul]
    have h2 : ((m + 1 - 1 : ℕ) : ℝ) ≤ 18 := by exact_mod_cast hm
    calc _ ≤ (18 : ℝ) * (1 / 1.757) := by gcongr
      _ = _ := by ring
  rcases le_total m 18 with hm | hm
  · exact (h1 m hm).trans_lt (by norm_num)
  -- the other terms form a geometric series
  have h2 : ∑ k ∈ Finset.Icc 1 m, min (1 / 1.757 : ℝ) (7.5 * (1 / 1.15) ^ k) +
      50 * (1 / 1.15) ^ m ≤ 18 / 1.757 + 50 * (1 / 1.15) ^ 18 := by
    induction m, hm using Nat.le_induction with
    | base => linarith [h1 18 le_rfl]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h3 := min_le_right (1 / 1.757 : ℝ) (7.5 * (1 / 1.15) ^ (m + 1))
      have h4 : 7.5 * (1 / 1.15 : ℝ) ^ (m + 1) + 50 * (1 / 1.15) ^ (m + 1) =
          50 * (1 / 1.15) ^ m := by
        rw [pow_succ]; ring
      linarith
  have h3 : (0 : ℝ) < 50 * (1 / 1.15) ^ m := by positivity
  have h4 : (18 / 1.757 + 50 * (1 / 1.15) ^ 18 : ℝ) < 16 := by norm_num
  linarith

/-- The variation of `ln |T^y|` from the arrival `n_{i+1}` to the arrival `n_i`: "In a passage the
variation is at most `5.2e4` times the length at the exit age", which is at most `L_i`; outside
passages it is at most `61` times the sum of the lengths, and "the length at `k ≥ 1` steps before
the arrival at time `n_i`, outside passages, is at most `L_i min(1/1.757, 7.5 · 1.15^{-k})`". "So
between the times `n_{i+1}` and `n_i` the function `ln |T^y|` varies by at most
`(5.2e4 + 1e3) L_i` on `B`." -/
theorem variation_between {L V V₁ V₂ : ℝ} {m : ℕ} {l : ℕ → ℝ} (hL : 0 ≤ L) (hV : V ≤ V₁ + V₂)
    (hV₁ : V₁ ≤ 5.2e4 * L) (hV₂ : V₂ ≤ ∑ k ∈ Finset.Icc 1 m, 61 * l k)
    (hl : ∀ k ∈ Finset.Icc 1 m, l k ≤ L * min (1 / 1.757 : ℝ) (7.5 * (1 / 1.15) ^ k)) :
    V ≤ 5.3e4 * L := by
  have h1 : ∑ k ∈ Finset.Icc 1 m, 61 * l k ≤
      61 * L * ∑ k ∈ Finset.Icc 1 m, min (1 / 1.757 : ℝ) (7.5 * (1 / 1.15) ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := hl k hk
    linarith
  have h2 := mul_le_mul_of_nonneg_left (outside_sum m).le (show (0 : ℝ) ≤ 61 * L by positivity)
  norm_num at hV₁ ⊢
  linarith

/-- The constant `61`: "At such times `ln |A|` varies by at most `(1.87 + 3.05 · 2.5)/0.156 < 61`
times the length", and `1/0.135 < 7.5`. -/
lemma constants : (1.87 + 3.05 * 2.5 : ℝ) / 0.156 < 61 ∧ (1 : ℝ) / 0.135 < 7.5 := by norm_num

/-! ### Lemma `le:dist`: the backward induction -/

/-- An arc `B`, parametrized by `x ∈ [α, β]` (the abscissa on `S`), with the arrivals
`n = n_0 > n_1 > … > n_r > j₀`. The function `T k` is `|T^y|` at the time `n_k`, for `k ≤ r`, and
`T (r + 1)` is `|T^y|` at the time `j₀`. -/
structure Passages (r : ℕ) (α β : ℝ) (T : ℕ → ℝ → ℝ) : Prop where
  /-- `B` is an arc. -/
  le : α ≤ β
  /-- `T_n^y` is continuous on `B`. -/
  cont : ∀ k ≤ r, ContinuousOn (T k) (Set.Icc α β)
  /-- `T_n^y ≠ 0`. -/
  pos : ∀ k ≤ r + 1, ∀ x ∈ Set.Icc α β, 0 < T k x
  /-- "so `L_0 ≤ 1.01w`", with `w = 1e-6`. The length at the time `n_k` is `L_k = ∫_B |T^y|`. -/
  last : ∫ x in α..β, T 0 x ≤ 1.01 * 1e-6
  /-- "So between the times `n_{i+1}` and `n_i` the function `ln |T^y|` varies by at most
  `(5.2e4 + 1e3) L_i` on `B`." See `variation_between`. For `i = r` this is the time from `j₀` to
  the first arrival. -/
  var : ∀ k ≤ r, ∀ x ∈ Set.Icc α β, ∀ y ∈ Set.Icc α β,
    |Real.log (T k x / T (k + 1) x) - Real.log (T k y / T (k + 1) y)| ≤
      5.3e4 * ∫ x in α..β, T k x
  /-- "The point of `B` with the smallest exit age is multiplied by at least `43` between these
  two times, by Lemma `le:pass`(d)." -/
  gain : ∀ k < r, ∃ x ∈ Set.Icc α β, 43 ≤ T k x / T (k + 1) x
  /-- Step 3: "Up to time `j₀` it is less than `1e-3`." -/
  start : ∀ x ∈ Set.Icc α β, ∀ y ∈ Set.Icc α β,
    |Real.log (T (r + 1) x) - Real.log (T (r + 1) y)| ≤ 1e-3

namespace Passages

variable {r : ℕ} {α β : ℝ} {T : ℕ → ℝ → ℝ}

/-- "Since `43 e^{-0.054} > 40`". -/
lemma exp_num : 40 < 43 * Real.exp (-0.054) := by
  have := Real.add_one_le_exp (-0.054 : ℝ)
  norm_num at this ⊢; linarith

lemma nonneg (H : Passages r α β T) {k : ℕ} (hk : k ≤ r) : 0 ≤ ∫ x in α..β, T k x :=
  intervalIntegral.integral_nonneg H.le fun x hx => (H.pos k (by omega) x hx).le

/-- One step of the induction: if `L_k ≤ 1.01w`, then `L_{k+1} ≤ L_k/40`. -/
lemma step (H : Passages r α β T) {k : ℕ} (hk : k < r) (hL : ∫ x in α..β, T k x ≤ 1.01 * 1e-6) :
    40 * ∫ x in α..β, T (k + 1) x ≤ ∫ x in α..β, T k x := by
  obtain ⟨x₀, hx₀, hg⟩ := H.gain k hk
  have hpt : ∀ x ∈ Set.Icc α β, 40 * T (k + 1) x ≤ T k x := by
    intro x hx
    have p1 := H.pos k (by omega) x hx
    have p2 := H.pos (k + 1) (by omega) x hx
    have h1 := (abs_le.1 (H.var k hk.le x hx x₀ hx₀)).1
    have h2 : Real.log 43 ≤ Real.log (T k x₀ / T (k + 1) x₀) :=
      Real.log_le_log (by norm_num) hg
    have h3 : Real.log (43 * Real.exp (-0.054)) ≤ Real.log (T k x / T (k + 1) x) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      norm_num at h1 h2 hL ⊢; linarith
    have h4 := (Real.log_le_log_iff (by positivity) (div_pos p1 p2)).1 h3
    rw [le_div_iff₀ p2] at h4
    exact (mul_le_mul_of_nonneg_right exp_num.le p2.le).trans h4
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on H.le ?_ ?_ hpt
  · exact ((H.cont (k + 1) hk).const_smul (40 : ℝ)).intervalIntegrable_of_Icc H.le
  · exact (H.cont k hk.le).intervalIntegrable_of_Icc H.le

/-- **Step 2**: "the bound `L_i ≤ 40^{-i} · 1.01w` follows by induction on `i`". -/
theorem length_le (H : Passages r α β T) {k : ℕ} (hk : k ≤ r) :
    ∫ x in α..β, T k x ≤ (1 / 40) ^ k * (1.01 * 1e-6) := by
  induction k with
  | zero => simpa using H.last
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 : ((1 : ℝ) / 40) ^ k * (1.01 * 1e-6) ≤ 1.01 * 1e-6 :=
      mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have h3 := H.step hk (h1.trans h2)
    rw [pow_succ]
    linarith

/-- **Lemma `le:dist`**: "`ln |T_n^y|` varies by at most `0.06`" on `B`. The first part, from the
time `j₀` to `n`, is at most `5.3e4 · 1.01w ∑_i 40^{-i} < 0.055`. -/
theorem variation_le (H : Passages r α β T) {x y : ℝ} (hx : x ∈ Set.Icc α β)
    (hy : y ∈ Set.Icc α β) : |Real.log (T 0 x) - Real.log (T 0 y)| ≤ 0.06 := by
  -- telescoping sum over the arrivals
  have tele : ∀ z ∈ Set.Icc α β, Real.log (T 0 z) =
      ∑ k ∈ Finset.range (r + 1), Real.log (T k z / T (k + 1) z) + Real.log (T (r + 1) z) := by
    intro z hz
    have h1 : ∀ k ∈ Finset.range (r + 1), Real.log (T k z / T (k + 1) z) =
        Real.log (T k z) - Real.log (T (k + 1) z) := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      exact Real.log_div (H.pos k (by omega) z hz).ne' (H.pos (k + 1) (by omega) z hz).ne'
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub' (fun k => Real.log (T k z))]
    ring
  rw [tele x hx, tele y hy]
  have h2 : ∀ k ∈ Finset.range (r + 1), |Real.log (T k x / T (k + 1) x) -
      Real.log (T k y / T (k + 1) y)| ≤ 5.3e4 * (1.01 * 1e-6) * (1 / 40) ^ k := by
    intro k hk
    have hk : k ≤ r := by have := Finset.mem_range.1 hk; omega
    refine (H.var k hk x hx y hy).trans ?_
    have := H.length_le hk
    calc 5.3e4 * ∫ x in α..β, T k x ≤ 5.3e4 * ((1 / 40) ^ k * (1.01 * 1e-6)) := by gcongr
      _ = _ := by ring
  have h3 : ∑ k ∈ Finset.range (r + 1), (1 / 40 : ℝ) ^ k ≤ 40 / 39 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < (1 / 40) ^ (r + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have h4 : |∑ k ∈ Finset.range (r + 1), (Real.log (T k x / T (k + 1) x) -
      Real.log (T k y / T (k + 1) y))| ≤ 0.055 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [← Finset.mul_sum]
    calc 5.3e4 * (1.01 * 1e-6) * ∑ k ∈ Finset.range (r + 1), (1 / 40 : ℝ) ^ k
        ≤ 5.3e4 * (1.01 * 1e-6) * (40 / 39) := by gcongr
      _ ≤ 0.055 := by norm_num
  have h5 := H.start x hx y hy
  have e : ∑ k ∈ Finset.range (r + 1), Real.log (T k x / T (k + 1) x) + Real.log (T (r + 1) x) -
      (∑ k ∈ Finset.range (r + 1), Real.log (T k y / T (k + 1) y) + Real.log (T (r + 1) y)) =
      ∑ k ∈ Finset.range (r + 1), (Real.log (T k x / T (k + 1) x) -
        Real.log (T k y / T (k + 1) y)) + (Real.log (T (r + 1) x) - Real.log (T (r + 1) y)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h4 h5).trans ?_)
  norm_num

/-- The hypotheses are satisfied by an example with any number of arrivals: constant factors `50`.
-/
theorem consistent (r : ℕ) : Passages r 0 1 fun k _ => 1e-6 * (1 / 50) ^ k where
  le := zero_le_one
  cont _ _ := continuousOn_const
  pos k _ x _ := by positivity
  last := by norm_num
  var k _ x _ y _ := by
    rw [sub_self, abs_zero]
    have : ∫ _ in (0 : ℝ)..1, (1e-6 * (1 / 50) ^ k : ℝ) = 1e-6 * (1 / 50) ^ k := by simp
    rw [this]; positivity
  gain k _ := by
    refine ⟨0, by simp, ?_⟩
    have p : (0 : ℝ) < (1 / 50) ^ k := by positivity
    have : (1e-6 * (1 / 50) ^ k / (1e-6 * (1 / 50) ^ (k + 1)) : ℝ) = 50 := by
      rw [pow_succ]; field_simp
    rw [this]; norm_num
  start _ _ _ _ := by rw [sub_self, abs_zero]; norm_num

end Passages

/-! ### Lemma `le:dist`: the beginning and the end of the proof -/

/-- "Let `B ⊂ Û` be an arc whose images at the times `1, …, n` have length at most `3e-5`. We show
that these images then have length at most `1.01e-5` [...]. Now let `B` grow continuously from a
point to `Û`. The lengths of its images depend continuously on its ends. They are `0` at the
beginning, and they can never be between `1.01e-5` and `3e-5`." Here `F x` is the largest length
for the arc `B_x`, where `B_0` is a point and `B_1 = Û`. -/
theorem bootstrap {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1)) (h0 : F 0 = 0)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x ≤ 3e-5 → F x ≤ 1.01e-5) : F 1 ≤ 1.01e-5 := by
  by_contra hlt
  have h1 : 3e-5 < F 1 := by
    by_contra h2
    exact hlt (h 1 (by simp) (not_lt.1 h2))
  obtain ⟨y, hy, hy2⟩ := intermediate_value_Icc zero_le_one hF
    (show (2e-5 : ℝ) ∈ Set.Icc (F 0) (F 1) from ⟨by rw [h0]; norm_num, by
      norm_num at h1 ⊢; linarith⟩)
  have h3 := h y hy (by rw [hy2]; norm_num)
  rw [hy2] at h3
  norm_num at h3

/-- Step 4, "So all lengths are less than `1.01e-5`": the lengths outside passages, those in a
passage by Lemma `le:pass`(e), and the bound `|T_i| < 1` for the ages `i ≤ 3` at depths less than
`1e-5`. -/
lemma other_lengths : 1.01 * 1e-6 < (1.01e-5 : ℝ) ∧
    8.3 * (1.01 * 1e-6) * 1.01 < (1.01e-5 : ℝ) ∧ (5.72 : ℝ) ^ 2 * 1.8e-5 < 1 := by norm_num

end RosslerNewhouse.Distortion
