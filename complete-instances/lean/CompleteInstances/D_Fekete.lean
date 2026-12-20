/-
# Article D — `sec:fekete`: `lem:mgrow`, `eq:Kalpha`, `lem:doubling`
-/
import CompleteInstances.D_Sigma

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace CompleteInstances

/-! ## `lem:mgrow` -/

/-- `lem:mgrow`: for all `a ≥ 1`, `b ≥ 0`, `m_3(a+b) ≥ m_3(a) · 3^{b/2} / 4`. -/
theorem mgrow (a b : ℕ) (ha : 1 ≤ a) :
    (mp 3 a : ℝ) * (3 : ℝ) ^ ((b : ℝ) / 2) / 4 ≤ mp 3 (a + b) := by
  have hma : (0 : ℝ) ≤ mp 3 a := by positivity
  -- `3^{b/2} ≤ 2^b`
  have h32 : (3 : ℝ) ^ ((b : ℝ) / 2) ≤ 2 ^ b := by
    rw [div_eq_mul_inv, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    apply pow_le_pow_left₀ (by positivity)
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    norm_num
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [Nat.cast_zero, zero_div, Real.rpow_zero, add_zero]
    linarith
  -- `m_3(b) ≥ 3^{b/2}/4`
  have hmb : (3 : ℝ) ^ ((b : ℝ) / 2) / 4 ≤ mp 3 b := by
    by_cases hb3 : b ≤ 2
    · have h1 : (1 : ℝ) ≤ mp 3 b := by exact_mod_cast one_le_m3 b hb
      have : (3 : ℝ) ^ ((b : ℝ) / 2) ≤ 4 := by
        refine h32.trans ?_
        calc (2 : ℝ) ^ b ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hb3
          _ = 4 := by norm_num
      linarith
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
      have hr : (2 : ℝ) ^ c ≤ mp 3 (c + 2) := by
        exact_mod_cast (two_pow_le_r3 c).trans (m3_r3 c).2
      have : (3 : ℝ) ^ (((c + 2 : ℕ) : ℝ) / 2) / 4 ≤ 2 ^ c := by
        have := h32; rw [pow_add] at this; linarith
      linarith
  have hsup : (mp 3 a : ℝ) * mp 3 b ≤ mp 3 (a + b) := by exact_mod_cast m3_supermul a b
  calc (mp 3 a : ℝ) * (3 : ℝ) ^ ((b : ℝ) / 2) / 4 = mp 3 a * ((3 : ℝ) ^ ((b : ℝ) / 2) / 4) := by ring
    _ ≤ mp 3 a * mp 3 b := mul_le_mul_of_nonneg_left hmb hma
    _ ≤ mp 3 (a + b) := hsup

/-! ## `ρ_α`, `K_α` and `eq:Kalpha` -/

/-- `ρ_α(n) = n^α` for `α > 0`, `ρ_0(n) = 1 + ln n`. -/
noncomputable def rho (α : ℝ) (n : ℝ) : ℝ := if 0 < α then n ^ α else 1 + Real.log n

/-- `K_α = 2^{α-1}/(1-2^{α-1})` for `α > 0`, `K_0 = 1 + 2 ln 2`. -/
noncomputable def Kc (α : ℝ) : ℝ :=
  if 0 < α then (2 : ℝ) ^ (α - 1) / (1 - (2 : ℝ) ^ (α - 1)) else 1 + 2 * Real.log 2

lemma rho_ge_one {α : ℝ} (hα : 0 ≤ α) {n : ℝ} (hn : 1 ≤ n) : 1 ≤ rho α n := by
  unfold rho; split_ifs with h
  · exact Real.one_le_rpow hn h.le
  · have := Real.log_nonneg hn; linarith

lemma rho_mono {α : ℝ} (hα : 0 ≤ α) {n n' : ℝ} (hn : 1 ≤ n) (h : n ≤ n') : rho α n ≤ rho α n' := by
  unfold rho; split_ifs with h'
  · exact Real.rpow_le_rpow (by linarith) h h'.le
  · have := Real.log_le_log (by linarith) h; linarith

/-- `eq:Kalpha`, in finite form: `∑_{s=1}^{i} ρ_α(2^s n)/2^s ≤ K_α ρ_α(n)` for `n ≥ 1`, `0 ≤ α < 1`. -/
theorem Kalpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {n : ℝ} (hn : 1 ≤ n) (i : ℕ) :
    ∑ s ∈ range i, rho α (2 ^ (s + 1) * n) / 2 ^ (s + 1) ≤ Kc α * rho α n := by
  unfold rho Kc
  split_ifs with h
  · set r : ℝ := (2 : ℝ) ^ (α - 1) with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hterm : ∀ s : ℕ, (2 ^ (s + 1) * n) ^ α / 2 ^ (s + 1) = n ^ α * r ^ (s + 1) := by
      intro s
      have e1 : ((2 : ℝ) ^ (s + 1) * n) ^ α = (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) * α) * n ^ α := by
        rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
      have e2 : r ^ (s + 1) = (2 : ℝ) ^ ((α - 1) * ((s + 1 : ℕ) : ℝ)) := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [e1, e2, ← Real.rpow_natCast (2 : ℝ) (s + 1), mul_comm ((2 : ℝ) ^ _) (n ^ α),
        mul_div_assoc, ← Real.rpow_sub (by norm_num)]
      congr 2; ring
    simp_rw [hterm, ← mul_sum]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := geom_sum_Ico_le_of_lt_one (m := 1) (n := i + 1) hr0 hr1
    rw [sum_Ico_eq_sum_range] at this
    simpa [add_comm 1] using this
  · have hα : α = 0 := le_antisymm (not_lt.1 h) hα0
    have hln : 0 ≤ Real.log n := Real.log_nonneg hn
    have hterm : ∀ s : ℕ, (1 + Real.log (2 ^ (s + 1) * n)) / 2 ^ (s + 1) =
        (1 + Real.log n) * (1 / 2) ^ (s + 1) + Real.log 2 * ((s + 1) / 2 ^ (s + 1)) := by
      intro s
      rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, one_div_pow]
      field_simp
      push_cast; ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum]
    -- two geometric-type sums
    have g1 : ∀ i : ℕ, ∑ s ∈ range i, (1 / 2 : ℝ) ^ (s + 1) = 1 - (1 / 2) ^ i := by
      intro i; induction i with
      | zero => simp
      | succ i ih => rw [sum_range_succ, ih]; ring
    have g2 : ∀ i : ℕ, ∑ s ∈ range i, ((s : ℝ) + 1) / 2 ^ (s + 1) = 2 - (i + 2) / 2 ^ i := by
      intro i; induction i with
      | zero => norm_num
      | succ i ih => rw [sum_range_succ, ih]; field_simp; push_cast; ring
    rw [g1, g2]
    have : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
    have : (0 : ℝ) ≤ (i + 2) / 2 ^ i := by positivity
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith

/-! ## `lem:doubling` -/

/-- From `f(n)^{1/n} → γ > 0` (with `f > 0` eventually) to `ln f(n)/n → ln γ`. -/
lemma log_div_tendsto {f : ℕ → ℝ} {n0 : ℕ} (hpos : ∀ n, n0 ≤ n → 0 < f n) {γ : ℝ} (hγ : 0 < γ)
    (hlim : Tendsto (fun n : ℕ => f n ^ (1 / (n : ℝ))) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => Real.log (f n) / n) atTop (𝓝 (Real.log γ)) := by
  refine (hlim.log hγ.ne').congr' ?_
  filter_upwards [eventually_ge_atTop n0] with n hn
  rw [Real.log_rpow (hpos n hn)]; ring

lemma doubling_core {f : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {L : ℝ}
    (hlim : Tendsto (fun k : ℕ => Real.log (f k) / k) atTop (𝓝 L)) (E : ℕ → ℝ)
    (hstep : ∀ i : ℕ, Real.log (f (2 ^ (i + 1) * n)) / ((2 ^ (i + 1) * n : ℕ) : ℝ) ≤
      Real.log (f (2 ^ i * n)) / ((2 ^ i * n : ℕ) : ℝ) + E i)
    {B : ℝ} (hB : ∀ i, ∑ s ∈ range i, E s ≤ B) : L ≤ Real.log (f n) / n + B := by
  have hind : ∀ i : ℕ, Real.log (f (2 ^ i * n)) / ((2 ^ i * n : ℕ) : ℝ) ≤
      Real.log (f n) / n + ∑ s ∈ range i, E s := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ]; linarith [hstep i]
  have hsub : Tendsto (fun i : ℕ => 2 ^ i * n) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) tendsto_id
    calc i ≤ 2 ^ i := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ i * n := Nat.le_mul_of_pos_right _ hn
  refine le_of_tendsto (hlim.comp hsub) (Eventually.of_forall fun i => ?_)
  simp only [Function.comp]
  linarith [hind i, hB i]

/-- `lem:doubling`(i). Let `f > 0` on `n ≥ n0` with `f(n)^{1/n} → γ_f > 0`, `n ≥ max n0 1`, `C ≥ 1`,
`c ≥ 0`. If `f(2l) ≤ C l^c f(l)^2` for every `l ∈ {2^i n}`, then `f(n) ≥ γ_f^n / (C (2n)^c)`.
(The article's integers are `≥ n0`; we add `n ≥ 1`, implicit there since `ln n` is used.) -/
theorem doubling_i {f : ℕ → ℝ} {n0 : ℕ} (hpos : ∀ n, n0 ≤ n → 0 < f n) {γ : ℝ} (hγ : 0 < γ)
    (hlim : Tendsto (fun n : ℕ => f n ^ (1 / (n : ℝ))) atTop (𝓝 γ)) {n : ℕ} (hn0 : n0 ≤ n)
    (hn : 1 ≤ n) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 ≤ c)
    (hrec : ∀ i : ℕ, f (2 * (2 ^ i * n)) ≤ C * ((2 ^ i * n : ℕ) : ℝ) ^ c * f (2 ^ i * n) ^ 2) :
    γ ^ n / (C * (2 * n) ^ c) ≤ f n := by
  have hL := log_div_tendsto hpos hγ hlim
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hposi : ∀ i : ℕ, 0 < f (2 ^ i * n) := fun i =>
    hpos _ (hn0.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  set A := Real.log C + c * Real.log n
  have hA : 0 ≤ A := by
    have := Real.log_nonneg hC; have := Real.log_nonneg hnR; positivity
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let E : ℕ → ℝ := fun s => (A + c * s * Real.log 2) / (2 ^ (s + 1) * n)
  have hstep : ∀ i : ℕ, Real.log (f (2 ^ (i + 1) * n)) / ((2 ^ (i + 1) * n : ℕ) : ℝ) ≤
      Real.log (f (2 ^ i * n)) / ((2 ^ i * n : ℕ) : ℝ) + E i := by
    intro i
    have hl : 0 < ((2 ^ i * n : ℕ) : ℝ) := by positivity
    have h2 := hrec i
    rw [show 2 * (2 ^ i * n) = 2 ^ (i + 1) * n by ring] at h2
    have hlog := Real.log_le_log (hposi (i + 1)) h2
    rw [Real.log_mul (by positivity) (by have := hposi i; positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hl, Real.log_pow] at hlog
    have hlogl : Real.log ((2 ^ i * n : ℕ) : ℝ) = i * Real.log 2 + Real.log n := by
      push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [hlogl] at hlog
    simp only [E, A]
    push_cast at hlog ⊢
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (0 : ℝ) < 2 ^ i * n := by positivity
    have : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
    rw [this]
    nlinarith [hpow, mul_pos hpow hpow]
  have g1 : ∀ i : ℕ, ∑ s ∈ range i, (1 : ℝ) / 2 ^ (s + 1) = 1 - 1 / 2 ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ, ih]; field_simp; ring
  have g2 : ∀ i : ℕ, ∑ s ∈ range i, (s : ℝ) / 2 ^ (s + 1) = 1 - (i + 1) / 2 ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ, ih]; field_simp; push_cast; ring
  have hB : ∀ i, ∑ s ∈ range i, E s ≤ (A + c * Real.log 2) / n := by
    intro i
    have : ∑ s ∈ range i, E s = (A * ∑ s ∈ range i, (1 : ℝ) / 2 ^ (s + 1) +
        c * Real.log 2 * ∑ s ∈ range i, (s : ℝ) / 2 ^ (s + 1)) / n := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun s _ => ?_
      simp only [E]; field_simp
    rw [this, g1, g2]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : (0 : ℝ) ≤ 1 / 2 ^ i := by positivity
    have : (0 : ℝ) ≤ (i + 1) / 2 ^ i := by positivity
    have : 0 ≤ c * Real.log 2 := by positivity
    nlinarith
  have key := doubling_core hn hL E hstep hB
  -- `n ln γ ≤ ln f(n) + ln C + c ln (2n)`
  have hnpos : (0 : ℝ) < n := by linarith
  rw [← add_div, le_div_iff₀ hnpos] at key
  have hfn := hpos n hn0
  rw [div_le_iff₀ (by positivity)]
  have := Real.exp_le_exp.2 (show n * Real.log γ ≤ Real.log (f n * (C * (2 * n) ^ c)) by
    rw [Real.log_mul hfn.ne' (show (0 : ℝ) < C * (2 * n) ^ c by positivity).ne',
      Real.log_mul (by linarith) (by positivity),
      Real.log_rpow (by positivity), Real.log_mul (by norm_num) (by linarith)]
    simp only [A] at key; linarith)
  rwa [Real.exp_log (by positivity), mul_comm, Real.exp_mul, Real.exp_log hγ,
    Real.rpow_natCast] at this

/-- `lem:doubling`(ii). Let `f > 0` on `n ≥ n0 ≥ 1` with `f(n)^{1/n} → γ_f > 0`, `0 ≤ α < 1`, `c ≥ 0`.
If `f(2l) ≤ e^{c ρ_α(2l)} f(l)^2` for every `l ≥ n0`, then `f(n) ≥ γ_f^n e^{-c K_α ρ_α(n)}` for `n ≥ n0`. -/
theorem doubling_ii {f : ℕ → ℝ} {n0 : ℕ} (hn01 : 1 ≤ n0) (hpos : ∀ n, n0 ≤ n → 0 < f n) {γ : ℝ}
    (hγ : 0 < γ) (hlim : Tendsto (fun n : ℕ => f n ^ (1 / (n : ℝ))) atTop (𝓝 γ)) {α c : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hc : 0 ≤ c)
    (hrec : ∀ l : ℕ, n0 ≤ l → f (2 * l) ≤ Real.exp (c * rho α (2 * l)) * f l ^ 2) {n : ℕ}
    (hn0 : n0 ≤ n) : γ ^ n * Real.exp (-(c * Kc α * rho α n)) ≤ f n := by
  have hn : 1 ≤ n := hn01.trans hn0
  have hL := log_div_tendsto hpos hγ hlim
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ∀ i : ℕ, n0 ≤ 2 ^ i * n := fun i => hn0.trans (Nat.le_mul_of_pos_left _ (by positivity))
  let E : ℕ → ℝ := fun s => c * rho α (2 ^ (s + 1) * n) / (2 ^ (s + 1) * n)
  have hstep : ∀ i : ℕ, Real.log (f (2 ^ (i + 1) * n)) / ((2 ^ (i + 1) * n : ℕ) : ℝ) ≤
      Real.log (f (2 ^ i * n)) / ((2 ^ i * n : ℕ) : ℝ) + E i := by
    intro i
    have h2 := hrec _ (hle i)
    rw [show 2 * (2 ^ i * n) = 2 ^ (i + 1) * n by ring] at h2
    have hlog := Real.log_le_log (hpos _ (hle (i + 1))) h2
    rw [Real.log_mul (Real.exp_pos _).ne' (by have := hpos _ (hle i); positivity), Real.log_exp,
      Real.log_pow] at hlog
    simp only [E]
    push_cast at hlog ⊢
    have hpow : (0 : ℝ) < 2 ^ i * n := by positivity
    rw [show (2 : ℝ) ^ (i + 1) * n = 2 * (2 ^ i * n) by ring]
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hpow, mul_pos hpow hpow]
  have hB : ∀ i, ∑ s ∈ range i, E s ≤ c * Kc α * rho α n / n := by
    intro i
    have : ∑ s ∈ range i, E s = c / n * ∑ s ∈ range i, rho α (2 ^ (s + 1) * n) / 2 ^ (s + 1) := by
      rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
      simp only [E]; field_simp
    rw [this, show c * Kc α * rho α n / n = c / n * (Kc α * rho α n) by ring]
    exact mul_le_mul_of_nonneg_left (Kalpha hα0 hα1 hnR i) (by positivity)
  have key := doubling_core hn hL E hstep hB
  have hnpos : (0 : ℝ) < n := by linarith
  rw [← add_div, le_div_iff₀ hnpos] at key
  have hfn := hpos n hn0
  have := Real.exp_le_exp.2 (show n * Real.log γ - c * Kc α * rho α n ≤ Real.log (f n) by linarith)
  rw [Real.exp_log hfn, Real.exp_sub, mul_comm, Real.exp_mul, Real.exp_log hγ,
    Real.rpow_natCast] at this
  rw [Real.exp_neg, ← div_eq_mul_inv]; exact this

end CompleteInstances

#print axioms CompleteInstances.mgrow
#print axioms CompleteInstances.Kalpha
#print axioms CompleteInstances.doubling_i
#print axioms CompleteInstances.doubling_ii
