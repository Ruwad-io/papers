import HenonNewhouse.Sinks

/-!
# Periodic orbits have no neutral multiplier

This file proves Lemma 10.5 (label `le:2adic`) completely, for the Hénon map
`F(x, y) = (1 - (7/5) x² + y, (3/10) x)`: if `F^n(q) = q`, `n ≥ 1`, and if `λ₁`, `λ₂` are the
eigenvalues of `DF^n(q)`, then neither `λ₁` nor `λ₂` is a root of unity, and `λ₁^ℓ λ₂^m ≠ 1` for all
integers `ℓ, m ≥ 0` with `ℓ + m ≥ 1`.

The proof is the one of the paper. "Extend the 2-adic absolute value of `ℚ` to `ℂ`": we use a
valuation `v` on `ℂ`, with values in an ordered abelian group, for which `v 2 < 1` and `v k = 1` for
all odd integers `k`. It exists because every local subring of a field is dominated by a valuation
ring. The argument uses only the order of the values, not that they are real numbers. The
conjugation of the derivatives by the diagonal matrix with entries `1, t`, `t² = 3/10`, is replaced
by bounds for the entries of the products that take the factor `t` into account.
-/

open Function Polynomial

namespace HenonNewhouse.TwoAdic

open Sinks

/-! ### A valuation on `ℂ` that extends the 2-adic one -/

/-- "Extend the 2-adic absolute value of `ℚ` to `ℂ`." -/
lemma exists_valuation : ∃ V : ValuationSubring ℂ, V.valuation 2 < 1 ∧
    ∀ k : ℤ, Odd k → V.valuation (k : ℂ) = 1 := by
  let A : Subring ℂ := (Int.castRingHom ℂ).range
  let two : A := ⟨2, 2, by simp⟩
  have hI : Ideal.span {two} ≠ ⊤ := by
    intro h
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at h
    obtain ⟨⟨c, k, hk⟩, hc⟩ := h
    have h1 : (1 : ℂ) = 2 * c := congrArg Subtype.val hc
    rw [← hk] at h1
    have h2 : (1 : ℤ) = 2 * k := by
      have : ((1 : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by push_cast; simpa using h1
      exact_mod_cast this
    omega
  obtain ⟨V, hV1, hV2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h2 : V.valuation 2 < 1 :=
    V.mem_nonunits_iff.1 (hV2 ⟨two, Ideal.mem_span_singleton_self two, rfl⟩)
  refine ⟨V, h2, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := hk
  have hj : V.valuation (j : ℂ) ≤ 1 := (V.valuation_le_one_iff _).2 (hV1 ⟨j, rfl⟩)
  have h3 : V.valuation (2 * (j : ℂ)) < V.valuation 1 := by
    rw [map_mul, map_one]
    exact mul_lt_one_of_lt_of_le h2 hj
  push_cast
  rw [Valuation.map_add_eq_of_lt_right _ h3, map_one]

section valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation ℂ Γ₀}

/-- "`|7/5|₂ = 1`, `|3/10|₂ = 2` and `|2|₂ = 1/2`." -/
lemma val_numbers (h2 : v 2 < 1) (hodd : ∀ k : ℤ, Odd k → v (k : ℂ) = 1) :
    v (7 / 5) = 1 ∧ v 2 * v (3 / 10) = 1 ∧ 1 < v (3 / 10) := by
  have h3 : v 3 = 1 := by simpa using hodd 3 (by decide)
  have h5 : v 5 = 1 := by simpa using hodd 5 (by decide)
  have h7 : v 7 = 1 := by simpa using hodd 7 (by decide)
  have e : v 2 * v (3 / 10) = 1 := by
    rw [← map_mul, show (2 : ℂ) * (3 / 10) = 3 / 5 by norm_num, map_div₀, h3, h5, div_one]
  refine ⟨by rw [map_div₀, h7, h5, div_one], e, ?_⟩
  by_contra h
  push Not at h
  exact absurd e (mul_lt_one_of_lt_of_le h2 h).ne

/-- "Let `M` be the maximum of the numbers `|u_k|₂`. The equation gives `M² ≤ max(1, 2M)`, so
`M ≤ 2`. Hence `|2 u_k|₂ ≤ 1`." -/
lemma val_orbit (h2 : v 2 < 1) (hodd : ∀ k : ℤ, Odd k → v (k : ℂ) = 1) {u : ℕ → ℂ} {n : ℕ}
    (hn : 0 < n) (per : ∀ k, u (k + n) = u k)
    (rec : ∀ k, u (k + 1) ^ 2 = 7 / 5 + 3 / 10 * u k - u (k + 2)) (k : ℕ) : v (2 * u k) ≤ 1 := by
  obtain ⟨n1, n2, n3⟩ := val_numbers h2 hodd
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range n) (fun k => v (u k))
    (Finset.nonempty_range_iff.2 hn.ne')
  have hmod : ∀ k, u k = u (k % n) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases lt_or_ge k n with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [per, ih l (by omega), Nat.add_mod_right]
  have hmax : ∀ k, v (u k) ≤ v (u j) := fun k => by
    rw [hmod k]
    exact hj _ (Finset.mem_range.2 (Nat.mod_lt _ hn))
  -- the maximum is also attained at the positive index `j + n`
  obtain ⟨i, hi⟩ : ∃ i, j + n = i + 1 := ⟨j + n - 1, by omega⟩
  have e := rec i
  rw [← hi, per] at e
  have hM : v (u j) ≤ v (3 / 10) := by
    by_contra hlt
    push Not at hlt
    have h1 : 1 < v (u j) := n3.trans hlt
    have h0 : 0 < v (u j) := zero_lt_one.trans h1
    have h3 : v (u j) < v (u j) ^ 2 := by
      rw [sq]; exact lt_mul_of_one_lt_left h0 h1
    have h4 : v (3 / 10 * u i) < v (u j) ^ 2 := by
      rw [map_mul, sq]
      exact (mul_le_mul_of_nonneg_left (hmax i) zero_le).trans_lt (mul_lt_mul_of_pos_right hlt h0)
    have h5 : v (7 / 5 + 3 / 10 * u i - u (i + 2)) < v (u j) ^ 2 := by
      refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ((hmax _).trans_lt h3))
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rw [n1]; exact h1.trans h3) h4)
    rw [← e, map_pow] at h5
    exact lt_irrefl _ h5
  rw [map_mul, ← n2]
  exact mul_le_mul_of_nonneg_left ((hmax k).trans hM) zero_le

/-- The product of the derivatives: `(p₁₁, p₁₂; p₂₁, p₂₂)` is multiplied on the left by
`(-2u_k, 1; 3/10, 0)`. "So all entries have absolute value at most `√2`, and the entries of the
product of `n` such matrices have absolute value at most `2^{n/2}`." Here `τ = |t|₂`. -/
lemma val_prod {τ : Γ₀} (hτ : 1 < τ) (hτ2 : v (3 / 10) = τ ^ 2) {u p₁₁ p₁₂ p₂₁ p₂₂ : ℕ → ℂ}
    (hu : ∀ k, v (2 * u k) ≤ 1) (h₁₁ : p₁₁ 0 = 1) (h₁₂ : p₁₂ 0 = 0) (h₂₁ : p₂₁ 0 = 0)
    (h₂₂ : p₂₂ 0 = 1) (s₁₁ : ∀ k, p₁₁ (k + 1) = -(2 * u k) * p₁₁ k + p₂₁ k)
    (s₁₂ : ∀ k, p₁₂ (k + 1) = -(2 * u k) * p₁₂ k + p₂₂ k)
    (s₂₁ : ∀ k, p₂₁ (k + 1) = 3 / 10 * p₁₁ k) (s₂₂ : ∀ k, p₂₂ (k + 1) = 3 / 10 * p₁₂ k) (k : ℕ) :
    v (p₁₁ k) ≤ τ ^ k ∧ v (p₂₁ k) ≤ τ ^ (k + 1) ∧ τ * v (p₁₂ k) ≤ τ ^ k ∧ v (p₂₂ k) ≤ τ ^ k := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hle : ∀ x y, v y ≤ 1 → v (-y * x) ≤ v x := fun x y hy => by
    rw [map_mul, Valuation.map_neg]
    exact mul_le_of_le_one_left zero_le hy
  induction k with
  | zero => simp [h₁₁, h₁₂, h₂₁, h₂₂]
  | succ k ih =>
    obtain ⟨a1, a2, a3, a4⟩ := ih
    have hk : τ ^ k ≤ τ ^ (k + 1) := pow_le_pow_right₀ hτ.le (Nat.le_succ k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s₁₁]
      exact Valuation.map_add_le _ ((hle _ _ (hu k)).trans (a1.trans hk)) a2
    · rw [s₂₁, map_mul, hτ2, show k + 1 + 1 = 2 + k by ring, pow_add]
      exact mul_le_mul_of_nonneg_left a1 zero_le
    · rw [s₁₂, pow_succ']
      refine mul_le_mul_of_nonneg_left (Valuation.map_add_le _ ((hle _ _ (hu k)).trans ?_) a4)
        zero_le
      refine le_trans ?_ a3
      exact le_mul_of_one_le_left zero_le hτ.le
    · rw [s₂₂, map_mul, hτ2, pow_succ' τ k, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left a3 zero_le

/-- "Therefore `|λ₁|₂, |λ₂|₂ ≤ 2^{n/2}`. But `λ₁ λ₂` has absolute value `2^n`. So
`|λ₁|₂ = |λ₂|₂ = 2^{n/2}`." Here `T` stands for `2^{n/2}`. -/
lemma val_eigen {T : Γ₀} (hT : 0 < T) {l₁ l₂ : ℂ} (htr : v (l₁ + l₂) ≤ T)
    (hdet : v (l₁ * l₂) = T ^ 2) : v l₁ = T ∧ v l₂ = T := by
  have key : ∀ a b : ℂ, v (a + b) ≤ T → v (a * b) = T ^ 2 → v a ≤ T := by
    intro a b h1 h2
    by_contra h
    push Not at h
    have ha : 0 < v a := hT.trans h
    have e : a ^ 2 = (a + b) * a - a * b := by ring
    have h3 : v ((a + b) * a - a * b) < v a ^ 2 := by
      refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul, sq]
        exact mul_lt_mul_of_pos_right (h1.trans_lt h) ha
      · rw [h2]; exact pow_lt_pow_left₀ h zero_le two_ne_zero
    rw [← e, map_pow] at h3
    exact lt_irrefl _ h3
  have h1 := key l₁ l₂ htr hdet
  have h2 := key l₂ l₁ (by rwa [add_comm]) (by rwa [mul_comm])
  rw [map_mul] at hdet
  constructor
  · refine le_antisymm h1 (not_lt.1 fun h => ?_)
    have : v l₁ * v l₂ < T ^ 2 := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left h2 zero_le).trans_lt (mul_lt_mul_of_pos_right h hT)
    exact this.ne hdet
  · refine le_antisymm h2 (not_lt.1 fun h => ?_)
    have : v l₁ * v l₂ < T ^ 2 := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_right h1 zero_le).trans_lt (mul_lt_mul_of_pos_left h hT)
    exact this.ne hdet

end valuation

/-! ### The derivative of `F^n` -/

/-- The entries of `DF^k(q)`, as a product of the matrices `(-2 u_k, 1; 3/10, 0)`,
`u_k = (7/5) x_k`. -/
noncomputable def ent (q : ℝ × ℝ) : ℕ → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 => ((1, 0), (0, 1))
  | k + 1 =>
    let u := 7 / 5 * ((henon (7 / 5))^[k] q).1
    let e := ent q k
    ((-(2 * u) * e.1.1 + e.2.1, -(2 * u) * e.1.2 + e.2.2), (3 / 10 * e.1.1, 3 / 10 * e.1.2))

lemma hasFDerivAt_ent (q : ℝ × ℝ) (k : ℕ) : HasFDerivAt (henon (7 / 5))^[k]
    (LinearMap.toContinuousLinearMap (Matrix.toLin (Module.Basis.finTwoProd ℝ)
      (Module.Basis.finTwoProd ℝ) !![(ent q k).1.1, (ent q k).1.2; (ent q k).2.1, (ent q k).2.2]))
      q := by
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  induction k with
  | zero =>
    refine (hasFDerivAt_id q).congr_fderiv ?_
    ext <;> simp [ent]
  | succ k ih =>
    have e : (henon (7 / 5))^[k + 1] = fun z => henon (7 / 5) ((henon (7 / 5))^[k] z) := by
      funext z; exact iterate_succ_apply' _ _ _
    rw [e]
    have h1 := ih.fst
    have h2 := ih.snd
    change HasFDerivAt (fun z => (1 - 7 / 5 * ((henon (7 / 5))^[k] z).1 ^ 2 +
      ((henon (7 / 5))^[k] z).2, 3 / 10 * ((henon (7 / 5))^[k] z).1)) _ q
    refine ((((h1.pow 2).const_mul (7 / 5 : ℝ)).const_sub 1).add h2).prodMk
      (h1.const_mul (3 / 10 : ℝ)) |>.congr_fderiv ?_
    ext <;> simp [ent] <;> ring

lemma charpoly_eq (q : ℝ × ℝ) (n : ℕ) :
    (fderiv ℝ (henon (7 / 5))^[n] q).toLinearMap.charpoly =
      X ^ 2 - C ((ent q n).1.1 + (ent q n).2.2) * X +
        C ((ent q n).1.1 * (ent q n).2.2 - (ent q n).1.2 * (ent q n).2.1) := by
  rw [(hasFDerivAt_ent q n).fderiv, LinearMap.coe_toContinuousLinearMap,
    ← LinearMap.charpoly_toMatrix _ (Module.Basis.finTwoProd ℝ), LinearMap.toMatrix_toLin,
    Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- "`λ₁ λ₂ = (-3/10)^n`". -/
lemma det_ent (q : ℝ × ℝ) (k : ℕ) :
    (ent q k).1.1 * (ent q k).2.2 - (ent q k).1.2 * (ent q k).2.1 = (-(3 / 10)) ^ k := by
  induction k with
  | zero => simp [ent]
  | succ k ih => rw [pow_succ, ← ih]; simp only [ent]; ring

/-! ### Lemma `le:2adic` -/

/-- `λ₁` and `λ₂` are the eigenvalues of `DF^n(q)`, with multiplicities. -/
def IsMultipliers (n : ℕ) (q : ℝ × ℝ) (l₁ l₂ : ℂ) : Prop :=
  (fderiv ℝ (henon (7 / 5))^[n] q).toLinearMap.charpoly.map (algebraMap ℝ ℂ) =
    (X - C l₁) * (X - C l₂)

lemma IsMultipliers.sum_prod {n : ℕ} {q : ℝ × ℝ} {l₁ l₂ : ℂ} (h : IsMultipliers n q l₁ l₂) :
    l₁ + l₂ = (((ent q n).1.1 + (ent q n).2.2 : ℝ) : ℂ) ∧ l₁ * l₂ = (-(3 / 10)) ^ n := by
  unfold IsMultipliers at h
  rw [charpoly_eq, det_ent] at h
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, Complex.coe_algebraMap,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] at h0 h1
  have h2 : l₁ * l₂ = (-(3 / 10)) ^ n := by linear_combination -h0
  exact ⟨by linear_combination h1 - h0, h2⟩

/-- The multipliers have the same valuation `T > 1`: "`|λ₁|₂ = |λ₂|₂ = 2^{n/2}`". -/
lemma exists_val {n : ℕ} (hn : 1 ≤ n) {q : ℝ × ℝ} (hq : (henon (7 / 5))^[n] q = q) {l₁ l₂ : ℂ}
    (h : IsMultipliers n q l₁ l₂) :
    ∃ V : ValuationSubring ℂ, 1 < V.valuation l₁ ∧ V.valuation l₂ = V.valuation l₁ := by
  obtain ⟨V, h2, hodd⟩ := exists_valuation
  obtain ⟨n1, n2, n3⟩ := val_numbers h2 hodd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (3 / 10 : ℂ) two_pos
  have hτ2 : V.valuation (3 / 10) = V.valuation t ^ 2 := by rw [← ht, map_pow]
  have hτ : 1 < V.valuation t := by
    by_contra hle
    push Not at hle
    rw [hτ2] at n3
    exact absurd (pow_le_one₀ zero_le hle) (not_le.2 n3)
  -- the orbit
  set x : ℕ → ℝ := fun k => ((henon (7 / 5))^[k] q).1 with hx
  set u : ℕ → ℂ := fun k => ((7 / 5 * x k : ℝ) : ℂ) with hu
  have hper : ∀ k, u (k + n) = u k := fun k => by
    simp only [hu, hx, iterate_add_apply, hq]
  have hrec : ∀ k, u (k + 1) ^ 2 = 7 / 5 + 3 / 10 * u k - u (k + 2) := by
    intro k
    have e : x (k + 2) = 1 - 7 / 5 * x (k + 1) ^ 2 + 3 / 10 * x k := by
      simp only [hx, show k + 2 = k + 1 + 1 by ring, iterate_succ_apply', henon]
    simp only [hu, e]
    push_cast
    ring
  have hu1 := val_orbit h2 hodd hn hper hrec
  obtain ⟨a1, -, -, a4⟩ := val_prod (u := u) hτ hτ2 (p₁₁ := fun k => ((ent q k).1.1 : ℂ))
    (p₁₂ := fun k => ((ent q k).1.2 : ℂ)) (p₂₁ := fun k => ((ent q k).2.1 : ℂ))
    (p₂₂ := fun k => ((ent q k).2.2 : ℂ)) hu1 (by simp [ent]) (by simp [ent]) (by simp [ent])
    (by simp [ent]) (fun k => by simp [ent, hu, hx]) (fun k => by simp [ent, hu, hx])
    (fun k => by simp [ent]) (fun k => by simp [ent]) n
  obtain ⟨e1, e2⟩ := h.sum_prod
  have hT : 0 < V.valuation t ^ n := pow_pos (zero_lt_one.trans hτ) n
  obtain ⟨b1, b2⟩ := val_eigen (v := V.valuation) hT (l₁ := l₁) (l₂ := l₂)
    (by rw [e1]; push_cast; exact Valuation.map_add_le _ a1 a4)
    (by rw [e2, map_pow, Valuation.map_neg, hτ2, ← pow_mul, ← pow_mul, mul_comm])
  exact ⟨V, by rw [b1]; exact one_lt_pow₀ hτ (by omega), by rw [b1, b2]⟩

/-- **Lemma 10.5** (label `le:2adic`). "Let `q` be a point with `F_{7/5}^n(q) = q`, `n ≥ 1`, and let
`λ₁`, `λ₂` be the eigenvalues of `DF_{7/5}^n(q)`. Then neither `λ₁` nor `λ₂` is a root of unity, and
`λ₁^ℓ λ₂^m ≠ 1` for all integers `ℓ, m ≥ 0` with `ℓ + m ≥ 1`." -/
theorem no_resonance {n : ℕ} (hn : 1 ≤ n) {q : ℝ × ℝ} (hq : (henon (7 / 5))^[n] q = q) {l₁ l₂ : ℂ}
    (h : IsMultipliers n q l₁ l₂) :
    (∀ k : ℕ, 1 ≤ k → l₁ ^ k ≠ 1) ∧ (∀ k : ℕ, 1 ≤ k → l₂ ^ k ≠ 1) ∧
      ∀ l m : ℕ, 1 ≤ l + m → l₁ ^ l * l₂ ^ m ≠ 1 := by
  obtain ⟨V, h1, h2⟩ := exists_val hn hq h
  have key : ∀ l m : ℕ, 1 ≤ l + m → l₁ ^ l * l₂ ^ m ≠ 1 := by
    intro l m hlm e
    have h3 := congrArg V.valuation e
    rw [map_mul, map_pow, map_pow, map_one, h2, ← pow_add] at h3
    exact (one_lt_pow₀ h1 (by omega)).ne' h3
  exact ⟨fun k hk => by simpa using key k 0 (by omega),
    fun k hk => by simpa using key 0 k (by omega), key⟩

/-- **No multiplier of modulus 1.** This is the step in the proof of Corollary 1.5 (label
`co:sinks`): if one of the multipliers has modulus 1, "since the other one has modulus
`0.3^n ≠ 1`, they are real, and one of them is `1` or `-1`. This is excluded by Lemma `le:2adic`."
So all periodic orbits of `F_{7/5}` are hyperbolic. -/
theorem no_neutral {n : ℕ} (hn : 1 ≤ n) {q : ℝ × ℝ} (hq : (henon (7 / 5))^[n] q = q) {l₁ l₂ : ℂ}
    (h : IsMultipliers n q l₁ l₂) : ‖l₁‖ ≠ 1 ∧ ‖l₂‖ ≠ 1 := by
  have key : ∀ {a b : ℂ}, IsMultipliers n q a b → ‖a‖ ≠ 1 := by
    intro a b hab ha
    obtain ⟨r1, -, r3⟩ := no_resonance hn hq hab
    obtain ⟨e1, e2⟩ := hab.sum_prod
    -- the conjugate of `a` is `a` or `b`
    have c1 : (starRingEnd ℂ) a + (starRingEnd ℂ) b = a + b := by
      rw [← map_add, e1, Complex.conj_ofReal]
    have c2 : (starRingEnd ℂ) a * (starRingEnd ℂ) b = a * b := by
      rw [← map_mul, e2]; simp [map_ofNat]
    have c3 : ((starRingEnd ℂ) a - a) * ((starRingEnd ℂ) a - b) = 0 := by
      linear_combination (starRingEnd ℂ a) * c1 - c2
    have c4 : a * (starRingEnd ℂ) a = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
    rcases mul_eq_zero.1 c3 with c | c
    · rw [sub_eq_zero.1 c] at c4
      exact r1 2 (by norm_num) (by rw [sq]; exact c4)
    · rw [sub_eq_zero.1 c] at c4
      exact r3 1 1 (by norm_num) (by simpa using c4)
  refine ⟨key h, key (b := l₁) ?_⟩
  unfold IsMultipliers at h ⊢
  rw [h, mul_comm]

/-- Every periodic point has multipliers, so the statements above are not empty. -/
lemma exists_multipliers (n : ℕ) (q : ℝ × ℝ) : ∃ l₁ l₂ : ℂ, IsMultipliers n q l₁ l₂ := by
  set s : ℂ := (((ent q n).1.1 + (ent q n).2.2 : ℝ) : ℂ) with hs
  set d : ℂ := (-(3 / 10)) ^ n with hd
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4 * d) two_pos
  refine ⟨(s + r) / 2, (s - r) / 2, ?_⟩
  unfold IsMultipliers
  rw [charpoly_eq, det_ent]
  have e1 : (s + r) / 2 + (s - r) / 2 = s := by ring
  have e2 : (s + r) / 2 * ((s - r) / 2) = d := by linear_combination -hr / 4
  have e3 : (X - C ((s + r) / 2)) * (X - C ((s - r) / 2)) = X ^ 2 - C s * X + C d := by
    have c1 : C ((s + r) / 2) + C ((s - r) / 2) = C s := by rw [← C_add, e1]
    have c2 : C ((s + r) / 2) * C ((s - r) / 2) = C d := by rw [← C_mul, e2]
    linear_combination c2 - X * c1
  rw [e3]
  simp [hs, hd]

end HenonNewhouse.TwoAdic
