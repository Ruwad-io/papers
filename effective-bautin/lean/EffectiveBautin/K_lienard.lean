import EffectiveBautin.K

/-!
# Article K — section `sec:lienard` : valeurs `φ_j(0) = κ_j` de `lie:units`, Lean 4 + Mathlib

À `a₁ = 0` on a `Λ ≡ 0` et `φ_j(0) = -∫₀^{2π} cos^{2j+2}θ dθ` (définition de `φ_j`, `j ≥ 1`, avec
`e^{0} = 1` et un dénominateur `1`). On démontre
`∫₀^{2π} cos^{2n} = 2π C(2n,n)/4ⁿ`, d'où `φ_j(0) = κ_j = -(2π/4^{j+1}) C(2j+2,j+1)` pour tout
`j ≥ 0`, et les valeurs `κ₀ = -π`, `κ₁ = -3π/4`, `κ₂ = -5π/8`, `κ₃ = -35π/64`.
-/

namespace EffectiveBautin

open Real intervalIntegral

theorem integral_cos_pow_even (n : ℕ) :
    ∫ θ in (0:ℝ)..(2 * π), cos θ ^ (2 * n) = 2 * π * (Nat.centralBinom n : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, integral_cos_pow, ih]
    simp only [sin_two_pi, sin_zero, mul_zero, sub_zero, zero_div, zero_add]
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n := by
      exact_mod_cast h
    have hn : (0:ℝ) < n + 1 := by positivity
    have hC : (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n / (n + 1) := by
      field_simp; linarith
    rw [hC]
    push_cast
    field_simp
    ring

/-- **`lie:units`, eq. `eq:lie-kappa`**: `φ_j(0) = -∫₀^{2π} cos^{2j+2} = κ_j`. -/
theorem phi_zero_eq_kappa (j : ℕ) :
    -∫ θ in (0:ℝ)..(2 * π), cos θ ^ (2 * j + 2) =
      -(2 * π / 4 ^ (j + 1)) * (Nat.centralBinom (j + 1) : ℝ) := by
  rw [show 2 * j + 2 = 2 * (j + 1) by ring, integral_cos_pow_even]; ring

/-- The four values of `eq:lie-kappa`. -/
theorem kappa_values :
    -(2 * π / 4 ^ (0 + 1)) * (Nat.centralBinom (0 + 1) : ℝ) = -π ∧
    -(2 * π / 4 ^ (1 + 1)) * (Nat.centralBinom (1 + 1) : ℝ) = -(3 * π / 4) ∧
    -(2 * π / 4 ^ (2 + 1)) * (Nat.centralBinom (2 + 1) : ℝ) = -(5 * π / 8) ∧
    -(2 * π / 4 ^ (3 + 1)) * (Nat.centralBinom (3 + 1) : ℝ) = -(35 * π / 64) := by
  have c1 : Nat.centralBinom 1 = 2 := by decide
  have c2 : Nat.centralBinom 2 = 6 := by decide
  have c3 : Nat.centralBinom 3 = 20 := by decide
  have c4 : Nat.centralBinom 4 = 70 := by decide
  simp only [c1, c2, c3, c4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

end EffectiveBautin

#print axioms EffectiveBautin.integral_cos_pow_even
#print axioms EffectiveBautin.phi_zero_eq_kappa
#print axioms EffectiveBautin.kappa_values

/-! ### `lie:energy` (complete): no periodic orbit meets the closed disc `D̄(ρ)` -/

namespace EffectiveBautin

open Real Filter Topology Set

/-- Forward comparison: if `f t₀ ≤ c` and, wherever `f ≤ c`, `f' ≤ 0` on a neighbourhood, then
`f t ≤ f t₀` for every `t ≥ t₀`. -/
lemma fwd_le (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (c t0 : ℝ) (hc : f t0 ≤ c)
    (hloc : ∀ t, f t ≤ c → ∀ᶠ u in 𝓝 t, f' u ≤ 0) : ∀ t, t0 ≤ t → f t ≤ f t0 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  intro b hb
  have hsub : Icc t0 b ⊆ {t | f t ≤ f t0} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by show f t0 ≤ f t0; exact le_refl _) ?_
    · exact (isClosed_le hcont continuous_const).inter isClosed_Icc
    · rintro x ⟨hx, -⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hloc x (le_trans hx hc))
      have : Ioo x (x + ε) ⊆ {t | f t ≤ f t0} := by
        intro u hu
        obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hu.1
          (hcont.continuousOn) (fun ξ _ => hf ξ)
        have hξ' : f' ξ ≤ 0 := hball (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξ.1, hξ.2, hu.2])
        rw [hξeq, div_nonpos_iff] at hξ'
        have : f u - f x ≤ 0 := by
          rcases hξ' with ⟨-, h⟩ | ⟨h, -⟩
          · linarith [hu.1]
          · exact h
        show f u ≤ f t0; linarith [show f x ≤ f t0 from hx]
      exact mem_of_superset (Ioo_mem_nhdsGT (by linarith)) this
  exact hsub ⟨hb, le_refl _⟩

/-- **`lie:energy`** (complete statement). Let `F(x) = x G(x)`, `G(x) = Σ_{k=1}^{m} a_k x^{k-1}`,
`|a_k| ≤ 1` for `k ≥ 2`, `0 < ρ < 1`, `|a₁| ≥ ρ/(1-ρ)`. Let `t ↦ (x(t), y(t))` be a non-constant
`T`-periodic solution of `ẋ = y - F(x)`, `ẏ = -x` (a periodic orbit). Then it never meets the
closed disc `x² + y² ≤ ρ²`. -/
theorem lie_energy (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ) (ρ : ℝ) (ha : ∀ k, 2 ≤ k → |a k| ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha1 : ρ / (1 - ρ) ≤ |a 1|)
    (x y : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hx : ∀ t, HasDerivAt x (y t - x t * ∑ k ∈ Finset.range m, a (k + 1) * x t ^ k) t)
    (hy : ∀ t, HasDerivAt y (-x t) t)
    (hpx : Function.Periodic x T) (hpy : Function.Periodic y T)
    (hnc : ∃ t, x t ≠ x 0 ∨ y t ≠ y 0) :
    ∀ t, ρ ^ 2 < x t ^ 2 + y t ^ 2 := by
  set G : ℝ → ℝ := fun z => ∑ k ∈ Finset.range m, a (k + 1) * z ^ k with hGdef
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  set E : ℝ → ℝ := fun t => (x t ^ 2 + y t ^ 2) / 2 with hEdef
  have hE : ∀ t, HasDerivAt E (-(x t ^ 2 * G (x t))) t := by
    intro t
    have := (((hx t).pow 2).add ((hy t).pow 2)).div_const 2
    convert this using 1
    simp only [hGdef]; push_cast; ring
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  have hpE : Function.Periodic E T := fun t => by simp only [hEdef, hpx t, hpy t]
  -- inside the closed disc, `a₁ G(x) > 0` on a neighbourhood
  have hdisc : ∀ t, E t ≤ ρ ^ 2 / 2 → |x t| ≤ ρ := by
    intro t ht
    have : x t ^ 2 ≤ ρ ^ 2 := by simp only [hEdef] at ht; nlinarith [sq_nonneg (y t)]
    exact abs_le_of_sq_le_sq' this hρ0.le |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
  have hsign : ∀ t, E t ≤ ρ ^ 2 / 2 → 0 < a 1 * G (x t) :=
    fun t ht => energy_sign m a ρ (x t) hm ha hρ0 hρ1 ha1 (hdisc t ht)
  have hloc : ∀ t, E t ≤ ρ ^ 2 / 2 → ∀ᶠ u in 𝓝 t, 0 < a 1 * G (x u) := by
    intro t ht
    exact ContinuousAt.eventually_lt (f := fun _ => (0:ℝ)) (g := fun u => a 1 * G (x u))
      continuousAt_const (continuous_const.mul (hGc.comp hxc)).continuousAt (hsign t ht)
  -- global minimum of `E`
  obtain ⟨t0, -, ht0⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_isMinOn
    (nonempty_Icc.mpr hT.le) hEc.continuousOn
  have hmin : ∀ t, E t0 ≤ E t := by
    intro t
    obtain ⟨s, hs, hst⟩ := hpE.exists_mem_Ico₀ hT t
    rw [hst]; exact isMinOn_iff.mp ht0 s ⟨hs.1, hs.2.le⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1⟩ := hcon
  have hE0 : E t0 ≤ ρ ^ 2 / 2 := (hmin t1).trans (by simp only [hEdef]; linarith)
  have ha10 : a 1 ≠ 0 := by
    intro h; have := hsign t0 hE0; rw [h, zero_mul] at this; exact lt_irrefl 0 this
  -- `E` is constant
  have hconst : ∀ t, E t = E t0 := by
    rcases lt_or_gt_of_ne ha10 with hneg | hpos
    · -- `a₁ < 0`: backward in time
      have key := fwd_le (fun t => E (-t)) (fun t => x (-t) ^ 2 * G (x (-t)))
        (fun t => by
          have := (hE (-t)).comp t (hasDerivAt_neg t)
          convert this using 1
          · rfl
          · ring)
        (ρ ^ 2 / 2) (-t0) (by simpa using hE0)
        (fun t ht => ((continuous_neg.tendsto t).eventually (hloc (-t) ht)).mono fun u hu => by
          have hG : G (x (-u)) < 0 := by
            by_contra h; push Not at h; nlinarith
          have := sq_nonneg (x (-u))
          nlinarith)
      intro t
      obtain ⟨s, hs, hst⟩ := hpE.exists_mem_Ico hT t (t0 - T)
      have h1 := key (-s) (by linarith [hs.2])
      simp only [neg_neg] at h1
      rw [hst]; exact le_antisymm h1 (hmin s)
    · have key := fwd_le E (fun t => -(x t ^ 2 * G (x t))) hE (ρ ^ 2 / 2) t0 hE0
        (fun t ht => (hloc t ht).mono fun u hu => by
          have hG : 0 < G (x u) := by
            by_contra h; push Not at h; nlinarith
          have := sq_nonneg (x u)
          nlinarith)
      intro t
      obtain ⟨s, hs, hst⟩ := hpE.exists_mem_Ico hT t t0
      rw [hst]; exact le_antisymm (key s hs.1) (hmin s)
  -- hence `x ≡ 0` and `y ≡ 0`
  have hEfun : E = fun _ => E t0 := funext hconst
  have hx0 : ∀ t, x t = 0 := by
    intro t
    have h1 := hE t
    rw [hEfun] at h1
    have h2 := h1.unique (hasDerivAt_const t (E t0))
    have h3 := hsign t (by rw [hconst t]; exact hE0)
    have hG : G (x t) ≠ 0 := by intro h; rw [h, mul_zero] at h3; exact lt_irrefl 0 h3
    have : x t ^ 2 = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp h2) with h | h
      · exact h
      · exact absurd h hG
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hxfun : x = fun _ => 0 := funext hx0
  have hy0 : ∀ t, y t = 0 := by
    intro t
    have h1 := hx t
    rw [hxfun] at h1
    have h2 := h1.unique (hasDerivAt_const t (0:ℝ))
    simpa using h2
  obtain ⟨t, ht⟩ := hnc
  rcases ht with h | h
  · exact h (by rw [hx0, hx0])
  · exact h (by rw [hy0, hy0])

end EffectiveBautin

#print axioms EffectiveBautin.lie_energy
