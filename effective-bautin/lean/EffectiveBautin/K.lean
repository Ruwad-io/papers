import Mathlib

/-!
# Article K — formalisation Lean 4 + Mathlib (preuves complètes)

* `thm:hier-radius`(2), déduction linéaire de la preuve — `hier_linear` : avec les constantes
  publiées (ς, p, δ, τ, e₀..e₃), (H1) et (H2) entraînent `A₁ ≤ 0,7306 A₂ + 0,7119 A₃` et
  `A₀ ≤ 0,1448 A₂ + 0,1426 A₃`. (Les hypothèses `A_i ≥ 0` ne sont pas nécessaires.)
* `thm:lienardB`, étape (B3) (chaîne de Rolle) — `rolle_chain` : `E₀ = 2^{-N}/8`,
  `E_{i+1} = 2E_i/(1-E_i)` ⇒ `0 < E_i ≤ 2^{i+1}E₀ ≤ 1/4` pour `i ≤ N`.
* Fait (N5) — `centralBinom_sq`, `centralBinom_lower` (`C(2n,n)/4ⁿ ≥ 1/(2√n)`, `n ≥ 1`),
  `kappa_lower` (`|κ_j| ≥ π/√(j+1)`).
* `lie:energy`, cœur algébrique — `energy_sign` (`a₁·G(x) > 0` pour `|x| ≤ ρ`) et
  `energy_derivative` (`Ė = -x²G(x)`). Le passage « aucune orbite périodique ne rencontre le
  disque » (solutions d'EDO) n'est pas formalisé.
* `lem:pairs` — dans `K_pairs.lean`.
-/

namespace EffectiveBautin

/-! ### `thm:hier-radius`(2): the linear deduction -/

theorem hier_linear (A₀ A₁ A₂ A₃ : ℝ) (_h0 : 0 ≤ A₀) (_h1 : 0 ≤ A₁) (_h2 : 0 ≤ A₂) (_h3 : 0 ≤ A₃) :
    let ς : ℝ := 7211 / 10 ^ 7
    let p : ℝ := 22799 / 10 ^ 5
    let δ : ℝ := (1 + ς + p) ^ 2 - 1
    let τ : ℝ := p ^ 2 / (1 - δ)
    let e₀ : ℝ := 1929 / 1000
    let e₁ : ℝ := 502 / 10 ^ 4
    let e₂ : ℝ := 496 / 10 ^ 4
    let e₃ : ℝ := 339 / 10 ^ 4
    A₀ + A₁ ≤ e₀ * A₀ + e₁ * A₁ + e₂ * A₂ + e₃ * A₃ + δ * (A₂ + A₃) →
    A₀ ≤ τ * (A₂ + A₃ + e₀ * A₀ + e₁ * A₁ + e₂ * A₂ + e₃ * A₃) →
    A₁ ≤ 7306 / 10 ^ 4 * A₂ + 7119 / 10 ^ 4 * A₃ ∧ A₀ ≤ 1448 / 10 ^ 4 * A₂ + 1426 / 10 ^ 4 * A₃ := by
  intro ς p δ τ e₀ e₁ e₂ e₃ H1 H2
  simp only [ς, p, δ, τ, e₀, e₁, e₂, e₃] at H1 H2
  norm_num at H1 H2
  constructor <;> linarith

/-! ### `thm:lienardB`, step (B3): the Rolle chain recurrence -/

theorem rolle_chain (N : ℕ) (E : ℕ → ℝ) (hE0 : E 0 = (1 / 2) ^ N / 8)
    (hE : ∀ i, E (i + 1) = 2 * E i / (1 - E i)) :
    ∀ i ≤ N, 0 < E i ∧ E i ≤ 2 ^ (i + 1) * E 0 ∧ 2 ^ (i + 1) * E 0 ≤ 1 / 4 := by
  -- `2^(i+2) E₀ ≤ 1/4` whenever `i + 1 ≤ N`
  have hpow : ∀ i ≤ N, 2 ^ (i + 1) * E 0 ≤ 1 / 4 := by
    intro i hi
    rw [hE0]
    have : (2:ℝ) ^ (i + 1) * (1 / 2) ^ N ≤ 2 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [pow_add, one_div_pow, pow_add, pow_one]
      have : (0:ℝ) < 2 ^ i := by positivity
      field_simp
      have : (1:ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have hx : 0 < E 0 := by rw [hE0]; positivity
  -- invariant: `0 < E i ≤ y / (1 - 2y)` with `y = 2^i E₀`
  have inv : ∀ i ≤ N, 0 < E i ∧ E i * (1 - 2 * (2 ^ i * E 0)) ≤ 2 ^ i * E 0 := by
    intro i
    induction i with
    | zero => intro _; refine ⟨hx, ?_⟩; simp; nlinarith
    | succ i ih =>
      intro hi
      obtain ⟨he, hle⟩ := ih (by omega)
      have hy4 : 4 * (2 ^ i * E 0) ≤ 1 / 4 := by
        have := hpow (i + 1) hi; rw [pow_succ, pow_succ] at this; nlinarith
      have hy0 : 0 < 2 ^ i * E 0 := by positivity
      set y := 2 ^ i * E 0
      have he1 : E i < 1 := by nlinarith
      rw [hE i]
      have hd : 0 < 1 - E i := by linarith
      refine ⟨by positivity, ?_⟩
      rw [pow_succ, show 2 ^ i * 2 * E 0 = 2 * y by simp only [y]; ring]
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      nlinarith
  intro i hi
  obtain ⟨he, hle⟩ := inv i hi
  refine ⟨he, ?_, hpow i hi⟩
  have := hpow i hi
  rw [pow_succ] at this ⊢
  have hy0 : 0 < 2 ^ i * E 0 := by positivity
  nlinarith

/-! ### Fact (N5): lower bound on the central binomial coefficient -/

theorem centralBinom_sq (n : ℕ) (hn : 1 ≤ n) : 16 ^ n ≤ 4 * n * (Nat.centralBinom n) ^ 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · decide
    have ih := ih hn'
    have hrec := Nat.succ_mul_centralBinom_succ n
    -- `(n+1)^2 · 4(n+1) C_{n+1}^2 = 4(n+1) · 4(2n+1)^2 C_n^2 ≥ (n+1)^2 · 16^{n+1}`
    have key : (n + 1) ^ 2 * 16 ^ (n + 1) ≤ (n + 1) ^ 2 * (4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2) := by
      have e : (n + 1) ^ 2 * (4 * (n + 1) * (Nat.centralBinom (n + 1)) ^ 2) =
          4 * (n + 1) * (2 * (2 * n + 1) * Nat.centralBinom n) ^ 2 := by
        rw [← hrec]; ring
      rw [e, pow_succ]
      have h1 : 4 * n * (n + 1) ≤ (2 * n + 1) ^ 2 := by nlinarith
      calc (n + 1) ^ 2 * (16 ^ n * 16) ≤ (n + 1) ^ 2 * (4 * n * Nat.centralBinom n ^ 2 * 16) := by
            gcongr
        _ = 16 * (n + 1) * (4 * n * (n + 1)) * Nat.centralBinom n ^ 2 := by ring
        _ ≤ 16 * (n + 1) * (2 * n + 1) ^ 2 * Nat.centralBinom n ^ 2 := by gcongr
        _ = 4 * (n + 1) * (2 * (2 * n + 1) * Nat.centralBinom n) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- (N5): `C(2n,n)/4^n ≥ 1/(2√n)` for `n ≥ 1`. -/
theorem centralBinom_lower (n : ℕ) (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt n) ≤ (Nat.centralBinom n : ℝ) / 4 ^ n := by
  have h := centralBinom_sq n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hc : (0:ℝ) ≤ Nat.centralBinom n := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  -- `(4^n)^2 = 16^n ≤ 4 n C^2 = (2 √n C)^2`
  have h' : ((4:ℝ) ^ n) ^ 2 ≤ (Nat.centralBinom n * (2 * Real.sqrt n)) ^ 2 := by
    have : ((16 ^ n : ℕ) : ℝ) ≤ ((4 * n * (Nat.centralBinom n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    calc ((4:ℝ) ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 4 * n * (Nat.centralBinom n) ^ 2 := this
      _ = (Nat.centralBinom n * (2 * Real.sqrt n)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h'

/-- Consequence used in the article: `|κ_j| ≥ π/√(j+1)` for
`κ_j = -(2π/4^{j+1}) C(2j+2, j+1)`. -/
theorem kappa_lower (j : ℕ) :
    Real.pi / Real.sqrt (j + 1) ≤ |-(2 * Real.pi / 4 ^ (j + 1)) * (Nat.centralBinom (j + 1))| := by
  have h := centralBinom_lower (j + 1) (by omega)
  push_cast at h
  rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hs : 0 < Real.sqrt ((j:ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  calc Real.pi / Real.sqrt (j + 1) = 2 * Real.pi * (1 / (2 * Real.sqrt (j + 1))) := by
        field_simp
    _ ≤ 2 * Real.pi * ((Nat.centralBinom (j + 1) : ℝ) / 4 ^ (j + 1)) := by gcongr
    _ = 2 * Real.pi / 4 ^ (j + 1) * (Nat.centralBinom (j + 1)) := by ring

/-! ### `lie:energy`, algebraic core -/

/-- `G(x) = Σ_{k=1}^{m} a_k x^{k-1}`; with `|a_k| ≤ 1` for `k ≥ 2`, `0 < ρ < 1`, `|a₁| ≥ ρ/(1-ρ)`
and `|x| ≤ ρ`, `G(x)` has the sign of `a₁`. -/
theorem energy_sign (m : ℕ) (a : ℕ → ℝ) (ρ x : ℝ) (hm : 1 ≤ m) (ha : ∀ k, 2 ≤ k → |a k| ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha1 : ρ / (1 - ρ) ≤ |a 1|) (hx : |x| ≤ ρ) :
    0 < a 1 * ∑ k ∈ Finset.range m, a (k + 1) * x ^ k := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, zero_add]
  set R := ∑ k ∈ Finset.range M, a (k + 1 + 1) * x ^ (k + 1)
  have hgeom : ∑ k ∈ Finset.range M, ρ ^ (k + 1) < ρ / (1 - ρ) := by
    have h1 : 0 < 1 - ρ := by linarith
    have : (∑ k ∈ Finset.range M, ρ ^ (k + 1)) * (1 - ρ) = ρ * (1 - ρ ^ M) := by
      have hg := geom_sum_mul ρ M
      have hs : ∑ k ∈ Finset.range M, ρ ^ (k + 1) = ρ * ∑ k ∈ Finset.range M, ρ ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hs]; linear_combination (-ρ) * hg
    rw [lt_div_iff₀ h1, this]
    have : 0 < ρ ^ M := by positivity
    nlinarith
  have hR : |R| ≤ ∑ k ∈ Finset.range M, ρ ^ (k + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_pow]
    have := ha (k + 1 + 1) (by omega)
    calc |a (k + 1 + 1)| * |x| ^ (k + 1) ≤ 1 * ρ ^ (k + 1) := by
          gcongr
      _ = ρ ^ (k + 1) := one_mul _
  have hRa : |R| < |a 1| := by linarith
  have : 0 < |a 1| ^ 2 - |a 1| * |R| := by
    have : 0 ≤ |R| := abs_nonneg _
    nlinarith
  have hb : -(|a 1| * |R|) ≤ a 1 * R := by
    rw [← abs_mul]; exact neg_abs_le _
  have : a 1 * (R + a 1) = a 1 * R + |a 1| ^ 2 := by rw [sq_abs]; ring
  rw [this]; linarith

/-- Energy identity: along `(ẋ, ẏ) = (y - x G(x), -x)`, `E = (x²+y²)/2` has `Ė = -x² G(x)`. -/
theorem energy_derivative (x y G : ℝ) : x * (y - x * G) + y * (-x) = -(x ^ 2 * G) := by ring

end EffectiveBautin

#print axioms EffectiveBautin.hier_linear
#print axioms EffectiveBautin.rolle_chain
#print axioms EffectiveBautin.centralBinom_sq
#print axioms EffectiveBautin.centralBinom_lower
#print axioms EffectiveBautin.kappa_lower
#print axioms EffectiveBautin.energy_sign
#print axioms EffectiveBautin.energy_derivative
