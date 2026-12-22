/-
Three elementary steps of the paper, checked in Lean 4 with Mathlib.

* `R_gram`, `det_gram`: the Gram map of one gradient step and the determinant identity (3).
* `cone_decay`: the sequence argument in the proof that an orbit staying near the minimizers
  has geometrically decaying residuals (proof of the theorem on the loss).
* `count_growth`: the induction behind the entropy bound for the subshift `Y_n`.

Not covered here: the covering relations (checked by the Rust program `checker-shoe`), the
topological theorem on chains of covering relations, the trapping region, the measure-zero
statements, and the reduction of the gradient step to the inequalities of `cone_decay`.
-/
import Mathlib

namespace GradientDescentChaos

/-- The Gram map `R` of the paper, with labels `1` and `3/2`. -/
noncomputable def R (α c s₁ s₂ b : ℝ) : ℝ × ℝ × ℝ :=
  let p := 1 - α * (s₁ - 1)
  let q := -(α * c * (s₂ - 3 / 2))
  let r := -(α * c * (s₁ - 1))
  let t := 1 - α * (s₂ - 3 / 2)
  (p ^ 2 * s₁ + 2 * p * q * b + q ^ 2 * s₂,
   r ^ 2 * s₁ + 2 * r * t * b + t ^ 2 * s₂,
   p * r * s₁ + (p * t + q * r) * b + q * t * s₂)

/-- If `v₁' = p v₁ + q v₂` and `v₂' = r v₁ + t v₂`, the Gram data of `(v₁', v₂')` are the
quadratic expressions used in `R`. -/
theorem R_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₁ v₂ : E) (p q r t : ℝ) :
    ‖p • v₁ + q • v₂‖ ^ 2 = p ^ 2 * ‖v₁‖ ^ 2 + 2 * p * q * inner ℝ v₁ v₂ + q ^ 2 * ‖v₂‖ ^ 2 ∧
    inner ℝ (p • v₁ + q • v₂) (r • v₁ + t • v₂)
      = p * r * ‖v₁‖ ^ 2 + (p * t + q * r) * inner ℝ v₁ v₂ + q * t * ‖v₂‖ ^ 2 := by
  have h12 : inner ℝ v₂ v₁ = inner ℝ v₁ v₂ := real_inner_comm _ _
  constructor
  · rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, h12, RCLike.conj_to_real]
    ring
  · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, h12, RCLike.conj_to_real]
    ring

/-- Identity (3): the Gram determinant is multiplied by `(p t - q r)^2`. -/
theorem det_gram (α c s₁ s₂ b : ℝ) :
    (R α c s₁ s₂ b).1 * (R α c s₁ s₂ b).2.1 - (R α c s₁ s₂ b).2.2 ^ 2
      = ((1 - α * (s₁ - 1)) * (1 - α * (s₂ - 3 / 2))
          - (α * c * (s₂ - 3 / 2)) * (α * c * (s₁ - 1))) ^ 2 * (s₁ * s₂ - b ^ 2) := by
  simp only [R]
  ring

/-- The points `(1, 3/2, b)` are fixed by `R`. -/
theorem R_fixed (α c b : ℝ) : R α c 1 (3 / 2) b = (1, 3 / 2, b) := by
  simp [R]

/-- Sequence argument of the theorem on the loss. If the expanding coordinate `ρ` and the
contracting coordinate `σ` satisfy the two inequalities of the paper and stay below `ε`, then
`ρ ≤ σ` at all times and `σ` decays geometrically. -/
theorem cone_decay (μ κ C ε : ℝ) (ρ σ : ℕ → ℝ)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hσ0 : ∀ n, 0 ≤ σ n)
    (hρε : ∀ n, ρ n ≤ ε) (hC : 0 ≤ C) (hκ0 : 0 ≤ κ)
    (h1 : ∀ n, μ * ρ n - C * (ρ n + σ n) ^ 2 ≤ ρ (n + 1))
    (h2 : ∀ n, σ (n + 1) ≤ κ * σ n + C * (ρ n + σ n) ^ 2)
    (hσε : ∀ n, σ n ≤ ε)
    (hμ : 1 < μ - 4 * C * ε) (hκ : κ + 4 * C * ε ≤ 1) :
    (∀ n, ρ n ≤ σ n) ∧ ∀ n, σ n ≤ (κ + 4 * C * ε) ^ n * σ 0 := by
  set θ := μ - 4 * C * ε with hθ
  have hε0 : 0 ≤ ε := le_trans (hρ0 0) (hρε 0)
  -- one step of the cone
  have step : ∀ m, σ m ≤ ρ m → θ * ρ m ≤ ρ (m + 1) ∧ σ (m + 1) ≤ ρ (m + 1) := by
    intro m hm
    have hr := hρ0 m
    have hs := hσ0 m
    have hre := hρε m
    have a1 : (ρ m + σ m) ^ 2 ≤ 4 * ρ m * ρ m := by nlinarith
    have a2 : C * (ρ m + σ m) ^ 2 ≤ C * (4 * ρ m * ρ m) := mul_le_mul_of_nonneg_left a1 hC
    have a3 : C * (4 * ρ m * ρ m) ≤ 4 * C * ε * ρ m := by
      have : C * ρ m * ρ m ≤ C * ρ m * ε := mul_le_mul_of_nonneg_left hre (mul_nonneg hC hr)
      nlinarith
    have b1 : θ * ρ m ≤ ρ (m + 1) := by
      have := h1 m
      rw [hθ]; nlinarith
    have b2 : σ (m + 1) ≤ ρ m := by
      have := h2 m
      have : κ * σ m ≤ κ * ρ m := mul_le_mul_of_nonneg_left hm hκ0
      nlinarith
    have b3 : ρ m ≤ θ * ρ m := by nlinarith
    exact ⟨b1, by linarith⟩
  have key : ∀ n, ρ n ≤ σ n := by
    intro n
    by_contra hcon
    push Not at hcon
    have hpos : 0 < ρ n := lt_of_le_of_lt (hσ0 n) hcon
    have grow : ∀ k, σ (n + k) ≤ ρ (n + k) ∧ θ ^ k * ρ n ≤ ρ (n + k) := by
      intro k
      induction k with
      | zero => exact ⟨le_of_lt hcon, by simp⟩
      | succ k ih =>
        obtain ⟨s1, s2⟩ := step (n + k) ih.1
        refine ⟨by simpa [Nat.add_assoc] using s2, ?_⟩
        have : θ ^ (k + 1) * ρ n ≤ θ * ρ (n + k) := by
          have hθ0 : 0 ≤ θ := by linarith
          calc θ ^ (k + 1) * ρ n = θ * (θ ^ k * ρ n) := by ring
            _ ≤ θ * ρ (n + k) := mul_le_mul_of_nonneg_left ih.2 hθ0
        have := le_trans this s1
        simpa [Nat.add_assoc] using this
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ε / ρ n) hμ
    have h3 : θ ^ k * ρ n ≤ ε := le_trans (grow k).2 (hρε _)
    have h4 : ε < θ ^ k * ρ n := by
      have := (div_lt_iff₀ hpos).mp hk
      linarith
    linarith
  refine ⟨key, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := hρ0 n
    have hs := hσ0 n
    have hk := key n
    have hse := hσε n
    have a1 : (ρ n + σ n) ^ 2 ≤ 4 * σ n * σ n := by nlinarith
    have a2 : C * (ρ n + σ n) ^ 2 ≤ C * (4 * σ n * σ n) := mul_le_mul_of_nonneg_left a1 hC
    have a3 : C * (4 * σ n * σ n) ≤ 4 * C * ε * σ n := by
      have : C * σ n * σ n ≤ C * σ n * ε := mul_le_mul_of_nonneg_left hse (mul_nonneg hC hs)
      nlinarith
    have hq : 0 ≤ κ + 4 * C * ε := by positivity
    have s : σ (n + 1) ≤ (κ + 4 * C * ε) * σ n := by
      have := h2 n
      nlinarith
    calc σ (n + 1) ≤ (κ + 4 * C * ε) * σ n := s
      _ ≤ (κ + 4 * C * ε) * ((κ + 4 * C * ε) ^ n * σ 0) := mul_le_mul_of_nonneg_left ih hq
      _ = (κ + 4 * C * ε) ^ (n + 1) * σ 0 := by ring

/-- Induction behind the entropy bound. Here `a j` counts the words of length `j + 1` of `Y_n`
that begin and end with the symbol one, `L = n`, and `Y = X ^ 5`. The hypothesis `hY` is
`X^{-5} + X^{-5n} ≥ 1` multiplied by `Y ^ L`. -/
theorem count_growth (L : ℕ) (hL : 1 ≤ L) (Y c : ℝ) (hY0 : 0 < Y) (hc : 0 ≤ c) (a : ℕ → ℝ)
    (hY : Y ^ L ≤ Y ^ (L - 1) + 1)
    (hrec : ∀ j, 2 * L ≤ j → a (j - 1) + a (j - L) ≤ a j)
    (hbase : ∀ j, L ≤ j → j < 2 * L → c * Y ^ j ≤ a j) :
    ∀ j, L ≤ j → c * Y ^ j ≤ a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hlt : j < 2 * L
    · exact hbase j hj hlt
    · push Not at hlt
      have h1 := ih (j - 1) (by omega) (by omega)
      have h2 := ih (j - L) (by omega) (by omega)
      have hr := hrec j hlt
      have e1 : Y ^ j = Y ^ (j - L) * Y ^ L := by rw [← pow_add]; congr 1; omega
      have e2 : Y ^ (j - 1) = Y ^ (j - L) * Y ^ (L - 1) := by rw [← pow_add]; congr 1; omega
      have hp : 0 ≤ c * Y ^ (j - L) := mul_nonneg hc (pow_nonneg hY0.le _)
      have : c * Y ^ j ≤ c * Y ^ (j - 1) + c * Y ^ (j - L) := by
        rw [e1, e2]
        nlinarith
      linarith

end GradientDescentChaos
