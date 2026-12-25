import EffectiveBautin.K_main

/-!
# Article K — lemmes élémentaires : `lem:PS`, `cub:lem:PS`, `lem:W` (moyenne exacte du terme du
premier ordre, `⟨Sr⟩ = 0`), `cub:lem:W` (moyennes), parties numériques de `lem:apriori`,
ensemble des centres (`sec:ideal`), étape `|λ| ≤ Φ s₀` de `lem:loc`/`rad:loc`/`cub:lem:loc`.
Lean 4 + Mathlib, preuves complètes.
-/

namespace EffectiveBautin

open Real intervalIntegral

/-! ### `lem:PS` -/

/-- `P(θ) = (a+b)cos θ - c sin θ + d cos 3θ + e sin 3θ`. -/
noncomputable def Pθ (a b c d e θ : ℝ) : ℝ := (a + b) * cos θ - c * sin θ + d * cos (3 * θ) + e * sin (3 * θ)
/-- `S(θ) = (a-b) sin θ + c cos θ + e cos 3θ - d sin 3θ`. -/
noncomputable def Sθ (a b c d e θ : ℝ) : ℝ := (a - b) * sin θ + c * cos θ + e * cos (3 * θ) - d * sin (3 * θ)

lemma three_add_le_sqrt10 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : 3 * |x| + |y| ≤ √10 := by
  apply Real.le_sqrt_of_sq_le
  have : (3 * |x| + |y|) ^ 2 + (|x| - 3 * |y|) ^ 2 = 10 * (x ^ 2 + y ^ 2) := by
    rw [← sq_abs x, ← sq_abs y]; ring
  nlinarith [sq_nonneg (|x| - 3 * |y|)]

lemma add_le_sqrt2 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : |x| + |y| ≤ √2 := by
  apply Real.le_sqrt_of_sq_le
  have : (|x| + |y|) ^ 2 + (|x| - |y|) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
    rw [← sq_abs x, ← sq_abs y]; ring
  nlinarith [sq_nonneg (|x| - |y|)]

lemma two_add_le_sqrt5 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : 2 * |x| + |y| ≤ √5 := by
  apply Real.le_sqrt_of_sq_le
  have : (2 * |x| + |y|) ^ 2 + (|x| - 2 * |y|) ^ 2 = 5 * (x ^ 2 + y ^ 2) := by
    rw [← sq_abs x, ← sq_abs y]; ring
  nlinarith [sq_nonneg (|x| - 2 * |y|)]

lemma sqrt10_lt : √10 < 31623 / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt2_lt : √2 < 141422 / 100000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt5_lt : √5 < 223607 / 100000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **`lem:PS`**, first part: the weighted norms (weights `2, 1, 1, 1/2, 1/2` for `a, b, c, d, e`)
of `P(θ)` and `S(θ)` are at most `√10 + √2/2 < σ = 31/8`. -/
theorem lem_PS_norm (θ : ℝ) :
    2 * |cos θ| + |cos θ| + |sin θ| + 1 / 2 * |cos (3 * θ)| + 1 / 2 * |sin (3 * θ)| ≤
      √10 + √2 / 2 ∧
    2 * |sin θ| + |sin θ| + |cos θ| + 1 / 2 * |cos (3 * θ)| + 1 / 2 * |sin (3 * θ)| ≤
      √10 + √2 / 2 ∧
    √10 + √2 / 2 < 31 / 8 := by
  have h1 := three_add_le_sqrt10 (cos θ) (sin θ) (cos_sq_add_sin_sq θ)
  have h1' := three_add_le_sqrt10 (sin θ) (cos θ) (sin_sq_add_cos_sq θ)
  have h2 := add_le_sqrt2 (cos (3 * θ)) (sin (3 * θ)) (cos_sq_add_sin_sq _)
  refine ⟨by linarith, by linarith, by linarith [sqrt10_lt, sqrt2_lt]⟩

lemma abs_lin_le (a c x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : |a * x + c * y| ≤ √(a ^ 2 + c ^ 2) := by
  apply Real.abs_le_sqrt
  have : (a * x + c * y) ^ 2 + (a * y - c * x) ^ 2 = (a ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2) := by ring
  nlinarith [sq_nonneg (a * y - c * x)]

/-- **`lem:PS`**, second part: on the box, `|P|, |S| ≤ |A| + |b| + |C| ≤ √5 + 1 + √2/2 < Φ = 79/20`. -/
theorem lem_PS_box (a b c d e θ : ℝ) (h : Box a b c d e) :
    |Pθ a b c d e θ| ≤ √(a ^ 2 + c ^ 2) + |b| + √(d ^ 2 + e ^ 2) ∧
    |Sθ a b c d e θ| ≤ √(a ^ 2 + c ^ 2) + |b| + √(d ^ 2 + e ^ 2) ∧
    √(a ^ 2 + c ^ 2) + |b| + √(d ^ 2 + e ^ 2) ≤ √5 + 1 + √2 / 2 ∧ √5 + 1 + √2 / 2 < 79 / 20 := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  have hcs := cos_sq_add_sin_sq θ
  have hcs3 := cos_sq_add_sin_sq (3 * θ)
  refine ⟨?_, ?_, ?_, by linarith [sqrt5_lt, sqrt2_lt]⟩
  · have e1 : Pθ a b c d e θ = (a * cos θ + (-c) * sin θ) + b * cos θ +
        (d * cos (3 * θ) + e * sin (3 * θ)) := by unfold Pθ; ring
    rw [e1]
    have t1 := abs_lin_le a (-c) (cos θ) (sin θ) hcs
    have t2 := abs_lin_le d e (cos (3 * θ)) (sin (3 * θ)) hcs3
    rw [neg_sq] at t1
    have t3 : |b * cos θ| ≤ |b| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)
    calc _ ≤ |a * cos θ + -c * sin θ + b * cos θ| + |d * cos (3 * θ) + e * sin (3 * θ)| :=
          abs_add_le _ _
      _ ≤ |a * cos θ + -c * sin θ| + |b * cos θ| + |d * cos (3 * θ) + e * sin (3 * θ)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  · have e1 : Sθ a b c d e θ = (a * sin θ + c * cos θ) + (-b) * sin θ +
        (e * cos (3 * θ) + (-d) * sin (3 * θ)) := by unfold Sθ; ring
    rw [e1]
    have t1 := abs_lin_le a c (sin θ) (cos θ) (by linarith [sin_sq_add_cos_sq θ])
    have t2 := abs_lin_le e (-d) (cos (3 * θ)) (sin (3 * θ)) hcs3
    rw [neg_sq, add_comm (e ^ 2)] at t2
    have t3 : |-b * sin θ| ≤ |b| := by
      rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)
    calc _ ≤ |a * sin θ + c * cos θ + -b * sin θ| + |e * cos (3 * θ) + -d * sin (3 * θ)| :=
          abs_add_le _ _
      _ ≤ |a * sin θ + c * cos θ| + |-b * sin θ| + |e * cos (3 * θ) + -d * sin (3 * θ)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  · have s1 : √(a ^ 2 + c ^ 2) ≤ √5 := by
      apply Real.sqrt_le_sqrt
      have : a ^ 2 ≤ 4 := by nlinarith [abs_nonneg a, sq_abs a]
      have : c ^ 2 ≤ 1 := by nlinarith [abs_nonneg c, sq_abs c]
      linarith
    have s2 : √(d ^ 2 + e ^ 2) ≤ √2 / 2 := by
      rw [show √2 / 2 = √(1 / 2) by
        rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_one]
        field_simp
        rw [Real.sq_sqrt (by norm_num)]]
      apply Real.sqrt_le_sqrt
      have : d ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg d, sq_abs d]
      have : e ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg e, sq_abs e]
      linarith
    linarith

/-- **`cub:lem:PS`**, first part in region I: the weighted norm
`2|cos 2θ| + |sin 2θ| + 1 + |cos 4θ| + |sin 4θ| ≤ √5 + 1 + √2 < σ = 4.651`. -/
theorem cub_PS_norm (θ : ℝ) :
    2 * |cos (2 * θ)| + |sin (2 * θ)| + 1 + |cos (4 * θ)| + |sin (4 * θ)| ≤ √5 + 1 + √2 ∧
    √5 + 1 + √2 < 4651 / 1000 := by
  have h1 := two_add_le_sqrt5 (cos (2 * θ)) (sin (2 * θ)) (cos_sq_add_sin_sq _)
  have h2 := add_le_sqrt2 (cos (4 * θ)) (sin (4 * θ)) (cos_sq_add_sin_sq _)
  exact ⟨by linarith, by linarith [sqrt5_lt, sqrt2_lt]⟩

/-- **`cub:lem:PS`**, second part: `|P|, |S| ≤ |A|+|B|+|C|+|D| ≤ Φ = 4` when all moduli are `≤ 1`
(with `P + iS = Ae^{2iθ} + B + Ce^{-2iθ} + De^{-4iθ}`). -/
theorem cub_PS_box (A B C D : ℂ) (θ : ℝ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1)
    (hD : ‖D‖ ≤ 1) :
    let Z := A * Complex.exp (2 * θ * Complex.I) + B + C * Complex.exp (-(2 * θ) * Complex.I) +
      D * Complex.exp (-(4 * θ) * Complex.I)
    |Z.re| ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ ∧ |Z.im| ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ ∧
    ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ ≤ 4 := by
  intro Z
  have hZ : ‖Z‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
    have n1 : ‖A * Complex.exp (2 * θ * Complex.I)‖ = ‖A‖ := by
      rw [norm_mul, show (2 * (θ : ℂ) * Complex.I) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have n2 : ‖C * Complex.exp (-(2 * θ) * Complex.I)‖ = ‖C‖ := by
      rw [norm_mul, show (-(2 * (θ : ℂ)) * Complex.I) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have n3 : ‖D * Complex.exp (-(4 * θ) * Complex.I)‖ = ‖D‖ := by
      rw [norm_mul, show (-(4 * (θ : ℂ)) * Complex.I) = ((-(4 * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ‖Z‖ ≤ ‖A * Complex.exp (2 * θ * Complex.I) + B + C * Complex.exp (-(2 * θ) * Complex.I)‖ +
          ‖D * Complex.exp (-(4 * θ) * Complex.I)‖ := norm_add_le _ _
      _ ≤ ‖A * Complex.exp (2 * θ * Complex.I) + B‖ + ‖C * Complex.exp (-(2 * θ) * Complex.I)‖ +
          ‖D * Complex.exp (-(4 * θ) * Complex.I)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖A * Complex.exp (2 * θ * Complex.I)‖ + ‖B‖ + ‖C * Complex.exp (-(2 * θ) * Complex.I)‖ +
          ‖D * Complex.exp (-(4 * θ) * Complex.I)‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [n1, n2, n3]
  exact ⟨(Complex.abs_re_le_norm Z).trans hZ, (Complex.abs_im_le_norm Z).trans hZ, by linarith⟩

/-! ### `lem:W`: the exact first-order term -/

/-- `ρ₁(θ)/r = ∫₀^θ P`. -/
noncomputable def rho1 (a b c d e θ : ℝ) : ℝ :=
  (a + b) * sin θ + c * (cos θ - 1) + d / 3 * sin (3 * θ) + e / 3 * (1 - cos (3 * θ))

theorem rho1_eq_integral (a b c d e θ : ℝ) : ∫ t in (0:ℝ)..θ, Pθ a b c d e t = rho1 a b c d e θ := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) θ, HasDerivAt
      (fun t => (a + b) * sin t + c * cos t + d / 3 * sin (3 * t) - e / 3 * cos (3 * t))
      (Pθ a b c d e x) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).const_mul 3).sin
    have h2 := ((hasDerivAt_id x).const_mul 3).cos
    have := ((((hasDerivAt_sin x).const_mul (a + b)).add ((hasDerivAt_cos x).const_mul c)).add
      (h1.const_mul (d / 3))).sub (h2.const_mul (e / 3))
    convert this using 1
    · ext t; simp only [Pi.add_apply, Pi.sub_apply, id] <;> ring_nf
    · simp only [Pθ, id]; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by unfold Pθ; fun_prop) _ _)]
  simp only [rho1, mul_zero, sin_zero, cos_zero]; ring

/-- **`lem:W`**: `⟨ρ₁⟩ = r(e/3 - c)` (average over `[-π, π]`), and `⟨S⟩ = 0`. -/
theorem lem_W_avg (a b c d e : ℝ) :
    1 / (2 * π) * ∫ θ in (-π)..π, rho1 a b c d e θ = e / 3 - c ∧
    ∫ θ in (-π)..π, Sθ a b c d e θ = 0 := by
  constructor
  · have hderiv : ∀ x ∈ Set.uIcc (-π) π, HasDerivAt
        (fun t => -(a + b) * cos t + c * (sin t - t) - d / 9 * cos (3 * t) +
          e / 3 * (t - sin (3 * t) / 3)) (rho1 a b c d e x) x := by
      intro x _
      have h1 := ((hasDerivAt_id x).const_mul 3).sin
      have h2 := ((hasDerivAt_id x).const_mul 3).cos
      have := ((((hasDerivAt_cos x).const_mul (-(a + b))).add
        (((hasDerivAt_sin x).sub (hasDerivAt_id x)).const_mul c)).sub (h2.const_mul (d / 9))).add
        (((hasDerivAt_id x).sub (h1.div_const 3)).const_mul (e / 3))
      convert this using 1
      · ext t; simp only [Pi.add_apply, Pi.sub_apply, id] <;> ring_nf
      · simp only [rho1, id]; ring
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by unfold rho1; fun_prop) _ _)]
    have s3 : sin (3 * π) = 0 := by exact_mod_cast sin_nat_mul_pi 3
    simp only [mul_neg, cos_neg, sin_neg, s3, sin_pi, neg_zero]
    field_simp
    ring
  · have hderiv : ∀ x ∈ Set.uIcc (-π) π, HasDerivAt
        (fun t => -(a - b) * cos t + c * sin t + e / 3 * sin (3 * t) + d / 3 * cos (3 * t))
        (Sθ a b c d e x) x := by
      intro x _
      have h1 := ((hasDerivAt_id x).const_mul 3).sin
      have h2 := ((hasDerivAt_id x).const_mul 3).cos
      have := ((((hasDerivAt_cos x).const_mul (-(a - b))).add ((hasDerivAt_sin x).const_mul c)).add
        (h1.const_mul (e / 3))).add (h2.const_mul (d / 3))
      convert this using 1
      · ext t; simp only [Pi.add_apply, Pi.sub_apply, id] <;> ring_nf
      · simp only [Sθ, id]; ring
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by unfold Sθ; fun_prop) _ _)]
    have s3 : sin (3 * π) = 0 := by exact_mod_cast sin_nat_mul_pi 3
    simp only [mul_neg, cos_neg, sin_neg, s3, sin_pi, neg_zero]
    ring

/-- `lem:W`, last sentence: on the box `|m⟨ρ₁⟩| ≤ m·(7/6)` (per unit of `r`). -/
theorem lem_W_box (a b c d e : ℝ) (h : Box a b c d e) (m : ℝ) (hm : 0 ≤ m) :
    |m * (e / 3 - c)| ≤ m * (7 / 6) := by
  obtain ⟨-, -, hc, -, he⟩ := h
  rw [abs_mul, abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  calc |e / 3 - c| ≤ |e / 3| + |c| := abs_sub _ _
    _ ≤ 1 / 6 + 1 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
    _ = 7 / 6 := by norm_num

/-! ### `cub:lem:W`: averages over a half-turn -/

/-- `P = Re(Ae^{2iθ} + B + Ce^{-2iθ} + De^{-4iθ})`, `S` its imaginary part, in real coordinates
`A = a₁+ia₂`, etc. -/
noncomputable def Pc (a1 a2 b1 c1 c2 d1 d2 θ : ℝ) : ℝ :=
  a1 * cos (2 * θ) - a2 * sin (2 * θ) + b1 + c1 * cos (2 * θ) + c2 * sin (2 * θ) +
    d1 * cos (4 * θ) + d2 * sin (4 * θ)
noncomputable def Sc (a1 a2 b2 c1 c2 d1 d2 θ : ℝ) : ℝ :=
  a1 * sin (2 * θ) + a2 * cos (2 * θ) + b2 - c1 * sin (2 * θ) + c2 * cos (2 * θ) -
    d1 * sin (4 * θ) + d2 * cos (4 * θ)

/-- `∫₀^θ P` for the cubic field. -/
noncomputable def rho1c (a1 a2 b1 c1 c2 d1 d2 θ : ℝ) : ℝ :=
  a1 / 2 * sin (2 * θ) + a2 / 2 * (cos (2 * θ) - 1) + b1 * θ + c1 / 2 * sin (2 * θ) -
    c2 / 2 * (cos (2 * θ) - 1) + d1 / 4 * sin (4 * θ) - d2 / 4 * (cos (4 * θ) - 1)

theorem rho1c_eq_integral (a1 a2 b1 c1 c2 d1 d2 θ : ℝ) :
    ∫ t in (0:ℝ)..θ, Pc a1 a2 b1 c1 c2 d1 d2 t = rho1c a1 a2 b1 c1 c2 d1 d2 θ := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) θ, HasDerivAt
      (fun t => a1 / 2 * sin (2 * t) + a2 / 2 * cos (2 * t) + b1 * t + c1 / 2 * sin (2 * t) -
        c2 / 2 * cos (2 * t) + d1 / 4 * sin (4 * t) - d2 / 4 * cos (4 * t))
      (Pc a1 a2 b1 c1 c2 d1 d2 x) x := by
    intro x _
    have s2 := ((hasDerivAt_id x).const_mul 2).sin
    have c2' := ((hasDerivAt_id x).const_mul 2).cos
    have s4 := ((hasDerivAt_id x).const_mul 4).sin
    have c4 := ((hasDerivAt_id x).const_mul 4).cos
    have := ((((((s2.const_mul (a1 / 2)).add (c2'.const_mul (a2 / 2))).add
      ((hasDerivAt_id x).const_mul b1)).add (s2.const_mul (c1 / 2))).sub
      (c2'.const_mul (c2 / 2))).add (s4.const_mul (d1 / 4))).sub (c4.const_mul (d2 / 4))
    convert this using 1
    · ext t; simp only [Pi.add_apply, Pi.sub_apply, id] <;> ring_nf
    · simp only [Pc, id]; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by unfold Pc; fun_prop) _ _)]
  simp only [rho1c, mul_zero, sin_zero, cos_zero]; ring

/-- **`cub:lem:W`**: with `⟨f⟩ = (1/π)∫_{-π/2}^{π/2} f`, `⟨ρ₁⟩/r² = (c₂-a₂)/2 + d₂/4` and
`⟨S⟩ = b₂`. -/
theorem cub_W_avg (a1 a2 b1 b2 c1 c2 d1 d2 : ℝ) :
    1 / π * ∫ θ in (-(π / 2))..(π / 2), rho1c a1 a2 b1 c1 c2 d1 d2 θ = (c2 - a2) / 2 + d2 / 4 ∧
    1 / π * ∫ θ in (-(π / 2))..(π / 2), Sc a1 a2 b2 c1 c2 d1 d2 θ = b2 := by
  have hs2 : sin (2 * (π / 2)) = 0 := by rw [show 2 * (π / 2) = π by ring, sin_pi]
  have hs4 : sin (4 * (π / 2)) = 0 := by
    rw [show 4 * (π / 2) = ((2 : ℕ) : ℝ) * π by push_cast; ring]; exact sin_nat_mul_pi 2
  have hc2 : cos (2 * (π / 2)) = -1 := by rw [show 2 * (π / 2) = π by ring, cos_pi]
  have hc4 : cos (4 * (π / 2)) = 1 := by
    rw [show 4 * (π / 2) = 2 * π by ring, cos_two_pi]
  have hpi := Real.pi_pos
  constructor
  · have hderiv : ∀ x ∈ Set.uIcc (-(π / 2)) (π / 2), HasDerivAt
        (fun t => -(a1 / 4) * cos (2 * t) + a2 / 2 * (sin (2 * t) / 2 - t) + b1 * t ^ 2 / 2 -
          c1 / 4 * cos (2 * t) - c2 / 2 * (sin (2 * t) / 2 - t) - d1 / 16 * cos (4 * t) -
          d2 / 4 * (sin (4 * t) / 4 - t))
        (rho1c a1 a2 b1 c1 c2 d1 d2 x) x := by
      intro x _
      have s2 := ((hasDerivAt_id x).const_mul 2).sin
      have c2' := ((hasDerivAt_id x).const_mul 2).cos
      have s4 := ((hasDerivAt_id x).const_mul 4).sin
      have c4 := ((hasDerivAt_id x).const_mul 4).cos
      have hx2 := (hasDerivAt_pow 2 x)
      have := ((((((c2'.const_mul (-(a1 / 4))).add
        (((s2.div_const 2).sub (hasDerivAt_id x)).const_mul (a2 / 2))).add
        ((hx2.const_mul b1).div_const 2)).sub (c2'.const_mul (c1 / 4))).sub
        (((s2.div_const 2).sub (hasDerivAt_id x)).const_mul (c2 / 2))).sub
        (c4.const_mul (d1 / 16))).sub (((s4.div_const 4).sub (hasDerivAt_id x)).const_mul (d2 / 4))
      convert this using 1
      · ext t; simp only [Pi.add_apply, Pi.sub_apply, id] <;> ring_nf
      · simp only [rho1c, id]; push_cast; ring
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by unfold rho1c; fun_prop) _ _)]
    simp only [mul_neg, cos_neg, sin_neg, hs2, hs4, hc2, hc4, neg_zero]
    field_simp
    ring
  · have hderiv : ∀ x ∈ Set.uIcc (-(π / 2)) (π / 2), HasDerivAt
        (fun t => -(a1 / 2) * cos (2 * t) + a2 / 2 * sin (2 * t) + b2 * t + c1 / 2 * cos (2 * t) +
          c2 / 2 * sin (2 * t) + d1 / 4 * cos (4 * t) + d2 / 4 * sin (4 * t))
        (Sc a1 a2 b2 c1 c2 d1 d2 x) x := by
      intro x _
      have s2 := ((hasDerivAt_id x).const_mul 2).sin
      have c2' := ((hasDerivAt_id x).const_mul 2).cos
      have s4 := ((hasDerivAt_id x).const_mul 4).sin
      have c4 := ((hasDerivAt_id x).const_mul 4).cos
      have := ((((((c2'.const_mul (-(a1 / 2))).add (s2.const_mul (a2 / 2))).add
        ((hasDerivAt_id x).const_mul b2)).add (c2'.const_mul (c1 / 2))).add
        (s2.const_mul (c2 / 2))).add (c4.const_mul (d1 / 4))).add (s4.const_mul (d2 / 4))
      convert this using 1
      · ext t; simp only [Pi.add_apply, Pi.sub_apply, id] <;> ring_nf
      · simp only [Sc, id]; ring
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by unfold Sc; fun_prop) _ _)]
    simp only [mul_neg, cos_neg, sin_neg, hs2, hs4, hc2, hc4, neg_zero]
    field_simp
    ring

/-! ### Numerical parts of `lem:apriori` -/

/-- **`lem:apriori`**, numerical part: (a) `Φ_R = 1.132`, `Φ_{R'} = 1.14` satisfy
`1/(1-k_ρπ) ≤ Φ_ρ` with `k_ρ = σρ/(1-σρΦ_ρ)`, `σ = 31/8`, `R = 1/110`, `R' = 1/105`;
(b) `A_λ = 1.23` satisfies `1 + πA_λ(L+σy)/(1-σy) < A_λ`, `y = A_λR'`, `L = (79/20)/360`. -/
theorem apriori_numeric :
    let σ : ℝ := 31 / 8
    let k : ℝ → ℝ → ℝ := fun ρ Φρ => σ * ρ / (1 - σ * ρ * Φρ)
    (0 < 1 - k (1 / 110) (1132 / 1000) * π ∧ 1 / (1 - k (1 / 110) (1132 / 1000) * π) ≤ 1132 / 1000) ∧
    (0 < 1 - k (1 / 105) (114 / 100) * π ∧ 1 / (1 - k (1 / 105) (114 / 100) * π) ≤ 114 / 100) ∧
    1 + π * (123 / 100) * ((79 / 20 / 360) + σ * (123 / 100 / 105)) / (1 - σ * (123 / 100 / 105))
      < 123 / 100 := by
  intro σ k
  have hpi := Real.pi_lt_d4; have hpi0 := Real.pi_pos
  simp only [k, σ]
  refine ⟨⟨by norm_num; nlinarith, ?_⟩, ⟨by norm_num; nlinarith, ?_⟩, by norm_num; nlinarith⟩
  · rw [div_le_iff₀ (by norm_num; nlinarith)]; norm_num; nlinarith
  · rw [div_le_iff₀ (by norm_num; nlinarith)]; norm_num; nlinarith

/-! ### The centre set (`sec:ideal`) and the step `|λ| ≤ Φ s₀` -/

/-- `sec:ideal`: the zero set of `(g₁, g₂, g₃)` is the union of the four families (Lotka–Volterra
`b = 0`, reversible `c = e = 0`, Hamiltonian `c = 0, 2a+b = 0`, codimension four
`c = 0, a = 2b, b² = d²+e²`). -/
theorem centre_set (a b c d e : ℝ) :
    (g1 b c = 0 ∧ g2 a b e = 0 ∧ g3 a b d e = 0) ↔
    (b = 0 ∨ (c = 0 ∧ e = 0) ∨ (c = 0 ∧ 2 * a + b = 0) ∨
      (c = 0 ∧ a = 2 * b ∧ b ^ 2 = d ^ 2 + e ^ 2)) := by
  unfold g1 g2 g3
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hb : b = 0
    · exact Or.inl hb
    have hc : c = 0 := (mul_eq_zero.mp h1).resolve_left hb
    by_cases he : e = 0
    · exact Or.inr (Or.inl ⟨hc, he⟩)
    by_cases hab : 2 * a + b = 0
    · exact Or.inr (Or.inr (Or.inl ⟨hc, hab⟩))
    have hbe : b * e * (2 * a + b) ≠ 0 := mul_ne_zero (mul_ne_zero hb he) hab
    have ha : a - 2 * b = 0 := (mul_eq_zero.mp h2).resolve_left hbe
    have hb2 : b ^ 2 * e * (2 * a + b) ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) he) hab
    have hq : b ^ 2 - d ^ 2 - e ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left hb2
    exact Or.inr (Or.inr (Or.inr ⟨hc, by linarith, by linarith⟩))
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · subst h; simp
    · subst h1 h2; simp
    · subst h1; refine ⟨by ring, ?_, ?_⟩ <;> rw [h2] <;> ring
    · subst h1 h2; refine ⟨by ring, by ring, ?_⟩
      have : b ^ 2 - d ^ 2 - e ^ 2 = 0 := by linarith
      rw [this]; ring

/-- First step of `lem:loc`, `rad:loc`(a), `cub:lem:loc`: at a point of minimal modulus `ρ` of a
periodic orbit, `u' = 0` gives `λ = -ρ^k P`; with `|P| ≤ Φ` and `0 < ρ ≤ s₀ ≤ 1` this gives
`|λ| ≤ Φ s₀^k`. -/
theorem loc_lambda (lam P ρ s0 Φ : ℝ) (k : ℕ) (h : lam + ρ ^ k * P = 0) (hP : |P| ≤ Φ)
    (hρ : 0 ≤ ρ) (hρs : ρ ≤ s0) : |lam| ≤ Φ * s0 ^ k := by
  have : lam = -(ρ ^ k * P) := by linarith
  rw [this, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hρ k)]
  have hP0 : 0 ≤ Φ := (abs_nonneg _).trans hP
  calc ρ ^ k * |P| ≤ s0 ^ k * Φ := mul_le_mul (pow_le_pow_left₀ hρ hρs k) hP (abs_nonneg _)
        (pow_nonneg (hρ.trans hρs) k)
    _ = Φ * s0 ^ k := mul_comm _ _

end EffectiveBautin

#print axioms EffectiveBautin.lem_PS_norm
#print axioms EffectiveBautin.lem_PS_box
#print axioms EffectiveBautin.cub_PS_norm
#print axioms EffectiveBautin.cub_PS_box
#print axioms EffectiveBautin.rho1_eq_integral
#print axioms EffectiveBautin.lem_W_avg
#print axioms EffectiveBautin.lem_W_box
#print axioms EffectiveBautin.rho1c_eq_integral
#print axioms EffectiveBautin.cub_W_avg
#print axioms EffectiveBautin.apriori_numeric
#print axioms EffectiveBautin.centre_set
#print axioms EffectiveBautin.loc_lambda
