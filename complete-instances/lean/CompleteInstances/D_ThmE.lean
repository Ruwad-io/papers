/-
# Article D — `thm:E`: the rate in Fekete's lemma for caps
-/
import CompleteInstances.D_Fekete

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace CompleteInstances

/-! ## Caps are supermultiplicative; `γ_3` -/

/-- The product of two caps of groups of exponent `3` is a cap. -/
theorem rG_prod {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup G']
    [Fintype G'] [DecidableEq G'] (h3 : ∀ x : G, x + x + x = 0) (h3' : ∀ x : G', x + x + x = 0) :
    rG G * rG G' ≤ rG (G × G') := by
  obtain ⟨X, hX, hc⟩ := exists_rG (G := G)
  obtain ⟨X', hX', hc'⟩ := exists_rG (G := G')
  rw [← hc, ← hc', ← card_product]
  apply le_rG
  intro ℓ hsub hl
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl, hs⟩ := hl
  have hx := mem_product.1 (hsub (by simp : x ∈ ({x, y, z} : Finset _)))
  have hy := mem_product.1 (hsub (by simp : y ∈ ({x, y, z} : Finset _)))
  have hz := mem_product.1 (hsub (by simp : z ∈ ({x, y, z} : Finset _)))
  have e1 := congrArg Prod.fst hs
  have e2 := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at e1 e2
  rcases three_cases h3 e1 with ⟨a1, a2⟩ | ⟨d1, d2, d3⟩
  · rcases three_cases h3' e2 with ⟨b1, -⟩ | ⟨d1', d2', d3'⟩
    · exact hxy (Prod.ext a1 b1)
    · refine hX' {x.2, y.2, z.2} ?_ ⟨_, _, _, d1', d2', d3', rfl, e2⟩
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [hx.2, hy.2, hz.2]
  · refine hX {x.1, y.1, z.1} ?_ ⟨_, _, _, d1, d2, d3, rfl, e1⟩
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [hx.1, hy.1, hz.1]

theorem r3_supermul (a b : ℕ) : r3 a * r3 b ≤ r3 (a + b) := by
  unfold r3; rw [rG_congr (eSplit (p := 3) a b)]; exact rG_prod (exp3 a) (exp3 b)

/-- `γ_3 = 3^{σ_3}`, the cap-set capacity. -/
noncomputable def gamma3 : ℝ := (3 : ℝ) ^ sigma 3

lemma one_le_r3 (n : ℕ) : 1 ≤ r3 n := Nat.one_le_two_pow.trans (two_pow_le_r3 n)

/-- `r_3(n) ≤ γ_3^n` for all `n`, and `(1/n) log_3 r_3(n) → σ_3`. -/
theorem r3_le_gamma (n : ℕ) : (r3 n : ℝ) ≤ gamma3 ^ n := by
  obtain ⟨σ, ht, hle, -⟩ := fekete_sup 3 (by norm_num) r3
    (by unfold r3; simpa using (rG_le_card (G := V 3 0)).trans (by simp))
    (fun d _ => one_le_r3 d) (fun d => by
      have := rG_le_card (G := V 3 d); rw [card_V] at this; exact_mod_cast this)
    (fun a c _ _ => r3_supermul a c)
  obtain ⟨-, -, -, -, hr, -⟩ := main_a (p := 3)
  have hσ : σ = sigma 3 := tendsto_nhds_unique ht (by simpa using hr rfl)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero]; exact_mod_cast (show r3 0 ≤ 1 from
      (rG_le_card (G := V 3 0)).trans (by simp))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have := hle n hn
  rw [div_le_iff₀ hnpos, hσ] at this
  have h2 := (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast one_le_r3 n)).1 this
  rwa [Real.rpow_mul (by norm_num), Real.rpow_natCast] at h2

lemma tendsto_root {F : ℕ → ℕ} (hF : ∀ d, 1 ≤ d → 1 ≤ F d) {σ : ℝ}
    (h : Tendsto (fun d : ℕ => Real.logb 3 (F d) / d) atTop (𝓝 σ)) :
    Tendsto (fun d : ℕ => (F d : ℝ) ^ (1 / (d : ℝ))) atTop (𝓝 ((3 : ℝ) ^ σ)) := by
  have := (tendsto_const_nhds (x := (3 : ℝ))).rpow h (Or.inl (by norm_num))
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hF0 : (0 : ℝ) < F d := by exact_mod_cast hF d hd
  rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hF0]

theorem r3_root : Tendsto (fun d : ℕ => (r3 d : ℝ) ^ (1 / (d : ℝ))) atTop (𝓝 gamma3) := by
  obtain ⟨-, -, -, -, hr, -⟩ := main_a (p := 3)
  exact tendsto_root (fun d _ => one_le_r3 d) (by simpa using hr rfl)

theorem m3_root : Tendsto (fun d : ℕ => (mp 3 d : ℝ) ^ (1 / (d : ℝ))) atTop (𝓝 gamma3) := by
  obtain ⟨hm, -⟩ := main_a (p := 3)
  exact tendsto_root (fun d hd => one_le_m3 d hd) (by simpa using hm)

theorem gamma3_bounds : 2 ≤ gamma3 ∧ gamma3 ≤ 3 := by
  obtain ⟨-, -, -, -, -, h1, -⟩ := prop_sigma (p := 3)
  constructor
  · -- `r_3(1) ≥ 2` and `r_3(1) ≤ γ_3`
    have := (two_pow_le_r3 1).trans (le_refl _)
    have h := r3_le_gamma 1
    have : (2 : ℝ) ≤ r3 1 := by exact_mod_cast this
    simp only [pow_one] at h; linarith
  · unfold gamma3
    calc (3 : ℝ) ^ sigma 3 ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using h1)
      _ = 3 := by simp

lemma m3_mono {a b : ℕ} (h : a ≤ b) (ha : 1 ≤ a) : mp 3 a ≤ mp 3 b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  calc mp 3 a = mp 3 a * 1 := by ring
    _ ≤ mp 3 a * mp 3 c := Nat.mul_le_mul_left _ (one_le_m3 c hc)
    _ ≤ mp 3 (a + c) := m3_supermul a c

/-! ## `thm:E`: the statements about caps alone -/

/-- (A): `r_3(n) ≥ γ_3^n e^{-c ρ_α(n)}` for every `n ≥ 1`, for some `c > 0`. -/
def EA (α : ℝ) : Prop :=
  ∃ c > 0, ∀ n : ℕ, 1 ≤ n → gamma3 ^ n * Real.exp (-(c * rho α n)) ≤ r3 n
/-- (A'): `r_3(a+b) ≤ e^{c ρ_α(a+b)} r_3(a) r_3(b)` for all `a, b ≥ 1`, for some `c > 0`. -/
def EA' (α : ℝ) : Prop :=
  ∃ c > 0, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    (r3 (a + b) : ℝ) ≤ Real.exp (c * rho α ((a + b : ℕ) : ℝ)) * r3 a * r3 b
/-- (M): `m_3(n) ≥ γ_3^n e^{-c ρ_α(n)}` for every `n ≥ 1`, for some `c > 0`. -/
def EM (α : ℝ) : Prop :=
  ∃ c > 0, ∀ n : ℕ, 1 ≤ n → gamma3 ^ n * Real.exp (-(c * rho α n)) ≤ mp 3 n

lemma Kc_pos {α : ℝ} (hα1 : α < 1) : 0 < Kc α := by
  unfold Kc; split_ifs with h
  · have : (2 : ℝ) ^ (α - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : (0 : ℝ) < 2 ^ (α - 1) := by positivity
    exact div_pos this (by linarith)
  · have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith

lemma gamma3_pos : 0 < gamma3 := by have := gamma3_bounds.1; linarith

/-- `thm:E`, (A) ⇔ (A'). -/
theorem thmE_A_A' {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : EA α ↔ EA' α := by
  constructor
  · rintro ⟨c, hc, hA⟩
    refine ⟨2 * c, by positivity, fun a b ha hb => ?_⟩
    have hga : gamma3 ^ a ≤ Real.exp (c * rho α a) * r3 a := by
      have := hA a ha
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
      linarith
    have hgb : gamma3 ^ b ≤ Real.exp (c * rho α b) * r3 b := by
      have := hA b hb
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
      linarith
    have hra : rho α a ≤ rho α ((a + b : ℕ) : ℝ) :=
      rho_mono hα0 (by exact_mod_cast ha) (by push_cast; linarith [(b.cast_nonneg : (0 : ℝ) ≤ b)])
    have hrb : rho α b ≤ rho α ((a + b : ℕ) : ℝ) :=
      rho_mono hα0 (by exact_mod_cast hb) (by push_cast; linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)])
    calc (r3 (a + b) : ℝ) ≤ gamma3 ^ (a + b) := r3_le_gamma _
      _ = gamma3 ^ a * gamma3 ^ b := pow_add _ _ _
      _ ≤ (Real.exp (c * rho α a) * r3 a) * (Real.exp (c * rho α b) * r3 b) :=
          mul_le_mul hga hgb (by have := gamma3_pos; positivity) (by positivity)
      _ = Real.exp (c * rho α a + c * rho α b) * r3 a * r3 b := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (2 * c * rho α ((a + b : ℕ) : ℝ)) * r3 a * r3 b := by
          gcongr; nlinarith
  · rintro ⟨c, hc, hA'⟩
    refine ⟨c * Kc α, mul_pos hc (Kc_pos hα1), fun n hn => ?_⟩
    have := doubling_ii (f := fun n => (r3 n : ℝ)) (n0 := 1) le_rfl
      (fun n _ => by exact_mod_cast one_le_r3 n) gamma3_pos r3_root hα0 hα1 hc.le
      (fun l hl => by
        have := hA' l l hl hl
        rw [← two_mul] at this
        simpa [sq, mul_assoc] using this) hn
    simpa [mul_assoc] using this

/-- `thm:E`, (A) ⇔ (M). -/
theorem thmE_A_M {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : EA α ↔ EM α := by
  constructor
  · rintro ⟨c, hc, hA⟩
    refine ⟨c + Real.log 9, by have := Real.log_nonneg (show (1 : ℝ) ≤ 9 by norm_num); linarith,
      fun n hn => ?_⟩
    have hρ : 1 ≤ rho α n := rho_ge_one hα0 (by exact_mod_cast hn)
    have hg := gamma3_bounds
    -- `e^{-(c + ln 9) ρ} ≤ e^{-c ρ}/9`
    have h9 : Real.exp (-((c + Real.log 9) * rho α n)) ≤ Real.exp (-(c * rho α n)) / 9 := by
      have hL := Real.log_nonneg (show (1 : ℝ) ≤ 9 by norm_num)
      have e : Real.exp (-((c + Real.log 9) * rho α n)) =
          Real.exp (-(c * rho α n)) * Real.exp (-(Real.log 9 * rho α n)) := by
        rw [← Real.exp_add]; ring_nf
      have f : Real.exp (-(Real.log 9 * rho α n)) ≤ Real.exp (-Real.log 9) :=
        Real.exp_le_exp.2 (by nlinarith)
      have g : Real.exp (-Real.log 9) = 1 / 9 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [e]
      calc Real.exp (-(c * rho α n)) * Real.exp (-(Real.log 9 * rho α n))
          ≤ Real.exp (-(c * rho α n)) * (1 / 9) :=
            mul_le_mul_of_nonneg_left (f.trans g.le) (Real.exp_pos _).le
        _ = Real.exp (-(c * rho α n)) / 9 := by ring
    by_cases hn3 : 3 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hk : 1 ≤ k := by omega
      have h1 := hA k hk
      have h2 : (r3 k : ℝ) ≤ mp 3 (k + 2) := by exact_mod_cast (m3_r3 k).2
      have hρk : rho α k ≤ rho α ((k + 2 : ℕ) : ℝ) :=
        rho_mono hα0 (by exact_mod_cast hk) (by push_cast; linarith)
      have h3 : gamma3 ^ k * Real.exp (-(c * rho α ((k + 2 : ℕ) : ℝ))) ≤
          gamma3 ^ k * Real.exp (-(c * rho α k)) := by
        have := gamma3_pos
        gcongr
      have hg2 : gamma3 ^ 2 ≤ 9 := by nlinarith
      calc gamma3 ^ (k + 2) * Real.exp (-((c + Real.log 9) * rho α ((k + 2 : ℕ) : ℝ)))
          ≤ gamma3 ^ (k + 2) * (Real.exp (-(c * rho α ((k + 2 : ℕ) : ℝ))) / 9) :=
            mul_le_mul_of_nonneg_left h9 (by have := gamma3_pos; positivity)
        _ = gamma3 ^ k * Real.exp (-(c * rho α ((k + 2 : ℕ) : ℝ))) * (gamma3 ^ 2 / 9) := by ring
        _ ≤ gamma3 ^ k * Real.exp (-(c * rho α k)) * 1 := by
            apply mul_le_mul h3 _ (by positivity) (by have := gamma3_pos; positivity)
            rw [div_le_one (by norm_num)]; exact hg2
        _ ≤ mp 3 (k + 2) := by rw [mul_one]; exact h1.trans h2
    · -- `n ∈ {1, 2}`
      have hm1 : (1 : ℝ) ≤ mp 3 n := by exact_mod_cast one_le_m3 n hn
      have hgn : gamma3 ^ n ≤ 9 := by
        calc gamma3 ^ n ≤ 3 ^ n := pow_le_pow_left₀ gamma3_pos.le hg.2 n
          _ ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 9 := by norm_num
      have he : Real.exp (-(c * rho α n)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      calc gamma3 ^ n * Real.exp (-((c + Real.log 9) * rho α n))
          ≤ 9 * (Real.exp (-(c * rho α n)) / 9) :=
            mul_le_mul hgn h9 (Real.exp_pos _).le (by norm_num)
        _ ≤ 1 := by linarith
        _ ≤ mp 3 n := hm1
  · rintro ⟨c, hc, hM⟩
    refine ⟨c, hc, fun n hn => (hM n hn).trans ?_⟩
    have := (m3_r3 n).1
    exact_mod_cast (show mp 3 n ≤ r3 n by omega)

/-! ## `thm:E`: the statements about the width `W_3`, from `thm:U` -/

/-- What the proof of `thm:E` uses about `W_3` (the conclusions of `thm:U`, whose proof rests on
Algorithm T of `sec:algT` and on `rem:quant`, not formalised: admitted). `W k` is the largest
resolution width of an unsatisfiable instance on `𝔽_3^k`, `k ≥ 3`. The last field
(`W_3(k)^{1/k} → γ_3`) is deduced from `thm:U` in the article; it is admitted with it. -/
structure UHyp (W : ℕ → ℕ) (c0 c1 : ℝ) : Prop where
  c0pos : 0 < c0
  c1pos : 0 < c1
  up : ∀ k, 3 ≤ k → (W k : ℝ) ≤ c1 * (k : ℝ) ^ 10 * (mp 3 (3 * k) : ℝ) ^ (1 / 3 : ℝ)
  low : ∀ᶠ k in atTop, c0 * (mp 3 (k - 7) : ℝ) - 1 < W k
  ge3 : ∀ k, 3 ≤ k → 3 ≤ W k
  lim : Tendsto (fun k : ℕ => (W k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 gamma3)

/-- (B): `W_3(a+b) ≤ e^{c ρ_α(a+b)} W_3(a) W_3(b)` for all `a, b ≥ 3`, for some `c > 0`. -/
def EB (W : ℕ → ℕ) (α : ℝ) : Prop :=
  ∃ c > 0, ∀ a b : ℕ, 3 ≤ a → 3 ≤ b →
    (W (a + b) : ℝ) ≤ Real.exp (c * rho α ((a + b : ℕ) : ℝ)) * W a * W b
/-- (C): `W_3(k) ≥ γ_3^k e^{-c ρ_α(k)}` for every `k ≥ 3`, for some `c > 0`. -/
def EC (W : ℕ → ℕ) (α : ℝ) : Prop :=
  ∃ c > 0, ∀ k : ℕ, 3 ≤ k → gamma3 ^ k * Real.exp (-(c * rho α k)) ≤ W k

/-- `ln n ≤ L ρ_α(n)` for `n ≥ 1`. -/
lemma log_le_rho {α : ℝ} (hα0 : 0 ≤ α) {n : ℝ} (hn : 1 ≤ n) :
    Real.log n ≤ (if 0 < α then 1 / α else 1) * rho α n := by
  unfold rho; split_ifs with h
  · have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ n) h
    rw [div_eq_mul_one_div, mul_comm] at this; exact this
  · linarith

/-- Constant and polynomial factors are absorbed: `A n^D ≤ e^{c ρ_α(n)}` for `n ≥ 1`. -/
lemma absorb {α : ℝ} (hα0 : 0 ≤ α) {A : ℝ} (hA : 0 < A) (D : ℕ) :
    ∃ c ≥ 0, ∀ n : ℝ, 1 ≤ n → A * n ^ D ≤ Real.exp (c * rho α n) := by
  set L : ℝ := if 0 < α then 1 / α else 1
  have hL : 0 ≤ L := by simp only [L]; split_ifs <;> positivity
  refine ⟨|Real.log A| + D * L, by positivity, fun n hn => ?_⟩
  have hρ := rho_ge_one hα0 hn
  have hnpos : 0 < n := by linarith
  rw [← Real.exp_log (show 0 < A * n ^ D by positivity)]
  apply Real.exp_le_exp.2
  rw [Real.log_mul hA.ne' (show (0 : ℝ) < n ^ D by positivity).ne', Real.log_pow]
  have h1 := log_le_rho hα0 hn
  have h2 : Real.log A ≤ |Real.log A| * rho α n := by
    have := le_abs_self (Real.log A); nlinarith [abs_nonneg (Real.log A)]
  nlinarith

/-- `ρ_α(k) = o(k)`. -/
lemma rho_little_o {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, rho α k ≤ ε * k := by
  -- `ρ_α(k) ≤ 3 k^β` with `β = max α (1/2) < 1`
  set β := max α (1 / 2)
  have hβ1 : β < 1 := max_lt hα1 (by norm_num)
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hbound : ∀ x : ℝ, 1 ≤ x → rho α x ≤ 3 * x ^ β := by
    intro x hx
    have hxβ : 1 ≤ x ^ β := Real.one_le_rpow hx hβ0.le
    unfold rho; split_ifs with h
    · have : x ^ α ≤ x ^ β := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
      linarith
    · have hl := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (show (0 : ℝ) < 1 / 2 by norm_num)
      have : x ^ (1 / 2 : ℝ) ≤ x ^ β := Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
      linarith
  have ht : Tendsto (fun k : ℕ => 3 * (k : ℝ) ^ (-(1 - β))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)).comp
      tendsto_natCast_atTop_atTop).const_mul 3
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with k hk hk1
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < k := by linarith
  have e : (k : ℝ) ^ β = (k : ℝ) ^ (-(1 - β)) * k := by
    rw [← Real.rpow_add_one hkpos.ne']; ring_nf
  calc rho α k ≤ 3 * (k : ℝ) ^ β := hbound k hkR
    _ = (3 * (k : ℝ) ^ (-(1 - β))) * k := by rw [e]; ring
    _ ≤ ε * k := by nlinarith

lemma m3_cube_le (k : ℕ) : (mp 3 (3 * k) : ℝ) ^ (1 / 3 : ℝ) ≤ gamma3 ^ k := by
  have h1 : (mp 3 (3 * k) : ℝ) ≤ gamma3 ^ (3 * k) := by
    have := (m3_r3 (3 * k)).1
    have h := r3_le_gamma (3 * k)
    have : (mp 3 (3 * k) : ℝ) ≤ r3 (3 * k) := by exact_mod_cast (show mp 3 (3 * k) ≤ r3 (3 * k) by omega)
    linarith
  calc (mp 3 (3 * k) : ℝ) ^ (1 / 3 : ℝ) ≤ (gamma3 ^ (3 * k)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = gamma3 ^ k := by
        rw [← Real.rpow_natCast gamma3 (3 * k), ← Real.rpow_mul gamma3_pos.le,
          show ((3 * k : ℕ) : ℝ) * (1 / 3) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]

variable {W : ℕ → ℕ} {c0 c1 : ℝ}

/-- `thm:E`, (B) ⇒ (C) (via `lem:doubling`(ii), only `a = b` is used). -/
theorem thmE_B_C (hU : UHyp W c0 c1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : EB W α → EC W α := by
  rintro ⟨c, hc, hB⟩
  refine ⟨c * Kc α, mul_pos hc (Kc_pos hα1), fun k hk => ?_⟩
  have := doubling_ii (f := fun n => (W n : ℝ)) (n0 := 3) (by norm_num)
    (fun n hn => by have := hU.ge3 n hn; positivity) gamma3_pos hU.lim hα0 hα1 hc.le
    (fun l hl => by
      have := hB l l hl hl
      rw [← two_mul] at this
      simpa [sq, mul_assoc] using this) hk
  simpa [mul_assoc] using this

/-- `thm:E`, (C) ⇒ (B). -/
theorem thmE_C_B (hU : UHyp W c0 c1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : EC W α → EB W α := by
  rintro ⟨c, hc, hC⟩
  obtain ⟨c'', hc'', habs⟩ := absorb hα0 hU.c1pos 10
  refine ⟨c'' + 2 * c, by positivity, fun a b ha hb => ?_⟩
  have hg : ∀ k : ℕ, 3 ≤ k → gamma3 ^ k ≤ Real.exp (c * rho α k) * W k := by
    intro k hk
    have := hC k hk
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
    linarith
  have hab : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a + b by omega)
  have hra : rho α a ≤ rho α ((a + b : ℕ) : ℝ) :=
    rho_mono hα0 (by exact_mod_cast (show 1 ≤ a by omega)) (by push_cast; linarith [(b.cast_nonneg : (0 : ℝ) ≤ b)])
  have hrb : rho α b ≤ rho α ((a + b : ℕ) : ℝ) :=
    rho_mono hα0 (by exact_mod_cast (show 1 ≤ b by omega)) (by push_cast; linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)])
  have hpoly := habs _ hab
  have h1 := hU.up (a + b) (by omega)
  have h2 := m3_cube_le (a + b)
  calc (W (a + b) : ℝ) ≤ c1 * ((a + b : ℕ) : ℝ) ^ 10 * (mp 3 (3 * (a + b)) : ℝ) ^ (1 / 3 : ℝ) := h1
    _ ≤ Real.exp (c'' * rho α ((a + b : ℕ) : ℝ)) * gamma3 ^ (a + b) :=
        mul_le_mul hpoly h2 (by positivity) (by positivity)
    _ = Real.exp (c'' * rho α ((a + b : ℕ) : ℝ)) * (gamma3 ^ a * gamma3 ^ b) := by rw [pow_add]
    _ ≤ Real.exp (c'' * rho α ((a + b : ℕ) : ℝ)) *
        ((Real.exp (c * rho α a) * W a) * (Real.exp (c * rho α b) * W b)) := by
        have := gamma3_pos
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hg a ha) (hg b hb) (by positivity)
          (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (c'' * rho α ((a + b : ℕ) : ℝ) + c * rho α a + c * rho α b) * W a * W b := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp ((c'' + 2 * c) * rho α ((a + b : ℕ) : ℝ)) * W a * W b := by
        gcongr; nlinarith

lemma exp_neg_rho_le {α : ℝ} (hα0 : 0 ≤ α) {n : ℝ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-(d * rho α n)) ≤ Real.exp (-d) :=
  Real.exp_le_exp.2 (by have := rho_ge_one hα0 hn; nlinarith)

/-- `thm:E`, (C) ⇒ (M). -/
theorem thmE_C_M (hU : UHyp W c0 c1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : EC W α → EM α := by
  rintro ⟨c, hc, hC⟩
  have hg := gamma3_bounds
  have hγ := gamma3_pos
  obtain ⟨c'', hc'', habs⟩ := absorb hα0 (show (0 : ℝ) < 9 * c1 ^ 3 by have := hU.c1pos; positivity) 30
  set L := 8 * Real.log 3
  have hL : 0 ≤ L := by have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num); positivity
  refine ⟨3 * c + c'' + L, by positivity, fun n hn => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρn := rho_ge_one hα0 hnR
  have hsplit : Real.exp (-((3 * c + c'' + L) * rho α n)) =
      Real.exp (-(3 * c * rho α n)) * Real.exp (-(c'' * rho α n)) * Real.exp (-(L * rho α n)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he3 : Real.exp (-(L * rho α n)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  by_cases hn9 : 9 ≤ n
  · set k := n / 3
    have hk3 : 3 ≤ k := by omega
    have hkn : 3 * k ≤ n := Nat.mul_div_le n 3
    have hnk : n ≤ 3 * k + 2 := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    -- `(γ^k e^{-cρ(k)}/(c1 k^10))^3 ≤ m(3k)`
    set y := gamma3 ^ k * Real.exp (-(c * rho α k)) / (c1 * (k : ℝ) ^ 10)
    have hy0 : 0 ≤ y := by have := hU.c1pos; positivity
    have hy : y ≤ (mp 3 (3 * k) : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ (by have := hU.c1pos; positivity)]
      have := (hC k hk3).trans (hU.up k hk3); linarith
    have hy3 : y ^ 3 ≤ mp 3 (3 * k) := by
      calc y ^ 3 ≤ ((mp 3 (3 * k) : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ hy0 hy 3
        _ = mp 3 (3 * k) := by
          rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
    have hmono : (mp 3 (3 * k) : ℝ) ≤ mp 3 n := by exact_mod_cast m3_mono hkn (by omega)
    -- the comparison
    have hρk : rho α k ≤ rho α n := rho_mono hα0 hkR (by
      have : ((3 * k : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
      push_cast at this; linarith)
    have hpoly := habs n hnR
    have hkn' : (k : ℝ) ^ 30 ≤ (n : ℝ) ^ 30 := pow_le_pow_left₀ (by positivity)
      (by have : ((3 * k : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
          push_cast at this; linarith) 30
    have hgn : gamma3 ^ n ≤ 9 * gamma3 ^ (3 * k) := by
      calc gamma3 ^ n ≤ gamma3 ^ (3 * k + 2) := pow_le_pow_right₀ (by linarith) hnk
        _ = gamma3 ^ 2 * gamma3 ^ (3 * k) := by ring
        _ ≤ 9 * gamma3 ^ (3 * k) := by gcongr; nlinarith
    have hy3' : y ^ 3 = gamma3 ^ (3 * k) * Real.exp (-(3 * c * rho α k)) / (c1 ^ 3 * (k : ℝ) ^ 30) := by
      simp only [y]; rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_natCast_mul]
      ring_nf
    have he1 : Real.exp (-(3 * c * rho α n)) ≤ Real.exp (-(3 * c * rho α k)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have he2 : Real.exp (-(c'' * rho α n)) ≤ 1 / (9 * c1 ^ 3 * (n : ℝ) ^ 30) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by have := hU.c1pos; positivity) hpoly
    have hc1 := hU.c1pos
    calc gamma3 ^ n * Real.exp (-((3 * c + c'' + L) * rho α n))
        ≤ (9 * gamma3 ^ (3 * k)) * (Real.exp (-(3 * c * rho α k)) *
            (1 / (9 * c1 ^ 3 * (n : ℝ) ^ 30)) * 1) := by
          rw [hsplit]
          apply mul_le_mul hgn _ (by positivity) (by positivity)
          apply mul_le_mul (mul_le_mul he1 he2 (by positivity) (by positivity)) he3
            (by positivity) (by positivity)
      _ = gamma3 ^ (3 * k) * Real.exp (-(3 * c * rho α k)) / (c1 ^ 3 * (n : ℝ) ^ 30) := by
          field_simp
      _ ≤ gamma3 ^ (3 * k) * Real.exp (-(3 * c * rho α k)) / (c1 ^ 3 * (k : ℝ) ^ 30) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hkn' (by positivity)
      _ = y ^ 3 := hy3'.symm
      _ ≤ mp 3 n := hy3.trans hmono
  · -- `1 ≤ n ≤ 8`
    have hm1 : (1 : ℝ) ≤ mp 3 n := by exact_mod_cast one_le_m3 n hn
    have hgn : gamma3 ^ n ≤ 3 ^ 8 := (pow_le_pow_left₀ hγ.le hg.2 n).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hL' : Real.exp (-(L * rho α n)) ≤ 1 / 3 ^ 8 := by
      refine (exp_neg_rho_le hα0 hnR hL).trans (le_of_eq ?_)
      simp only [L]
      rw [Real.exp_neg, show (8 : ℝ) * Real.log 3 = ((8 : ℕ) : ℝ) * Real.log 3 by norm_num,
        ← Real.log_pow, Real.exp_log (by norm_num)]; norm_num
    have h1 : Real.exp (-(3 * c * rho α n)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 : Real.exp (-(c'' * rho α n)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc gamma3 ^ n * Real.exp (-((3 * c + c'' + L) * rho α n))
        ≤ 3 ^ 8 * (1 * 1 * (1 / 3 ^ 8)) := by
          rw [hsplit]
          exact mul_le_mul hgn (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) hL'
            (by positivity) (by norm_num)) (by positivity) (by norm_num)
      _ = 1 := by norm_num
      _ ≤ mp 3 n := hm1

/-- `thm:E`, (M) ⇒ (C). -/
theorem thmE_M_C (hU : UHyp W c0 c1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : EM α → EC W α := by
  rintro ⟨c, hc, hM⟩
  have hg := gamma3_bounds
  have hγ := gamma3_pos
  have hlγ : Real.log 2 ≤ Real.log gamma3 := Real.log_le_log (by norm_num) hg.1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 := hU.c0pos
  have hlg0 : 0 < Real.log gamma3 := lt_of_lt_of_le hl2 hlγ
  -- eventually `ρ(k) ≤ (ln γ / (2c)) k`, and `W(k) > c0 m(k-7) - 1`
  obtain ⟨K1, hK1⟩ := eventually_atTop.1 ((rho_little_o hα0 hα1
    (show 0 < Real.log gamma3 / (2 * c) from div_pos hlg0 (by positivity))).and hU.low)
  -- `K2`: beyond it `ln c0 + (k-7) ln γ - (ln γ/2) k ≥ ln 2`
  obtain ⟨K2, hK2⟩ := exists_nat_gt (2 * (Real.log 2 - Real.log c0 + 7 * Real.log gamma3) /
    Real.log gamma3)
  set K := max (max K1 K2) 8
  obtain ⟨c4, hc4, habs⟩ := absorb hα0 (show (0 : ℝ) < 2 * 3 ^ 7 / c0 by positivity) 0
  set L := (K : ℝ) * Real.log 3
  have hL : 0 ≤ L := by have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num); positivity
  refine ⟨c + c4 + L, by positivity, fun k hk => ?_⟩
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hρ := rho_ge_one hα0 hkR
  have hsplit : Real.exp (-((c + c4 + L) * rho α k)) =
      Real.exp (-(c * rho α k)) * Real.exp (-(c4 * rho α k)) * Real.exp (-(L * rho α k)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hL1 : Real.exp (-(L * rho α k)) ≤ 1 / 3 ^ K := by
    refine (exp_neg_rho_le hα0 hkR hL).trans (le_of_eq ?_)
    simp only [L]; rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]; simp
  have hc4' : Real.exp (-(c4 * rho α k)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hc' : Real.exp (-(c * rho α k)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  by_cases hkK : K ≤ k
  · have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkK
    have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkK
    have hk8 : 8 ≤ k := le_trans (le_max_right _ _) hkK
    obtain ⟨hρk, hlow⟩ := hK1 k hk1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    simp only [Nat.add_sub_cancel] at hlow
    have hj1 : 1 ≤ j := by omega
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    -- `X = c0 γ^j e^{-c ρ(k)} ≥ 2`
    set X := c0 * gamma3 ^ j * Real.exp (-(c * rho α ((j + 7 : ℕ) : ℝ)))
    have hX : 2 ≤ X := by
      have hK2' : (K2 : ℝ) ≤ ((j + 7 : ℕ) : ℝ) := by exact_mod_cast hk2
      have hlg : 0 < Real.log gamma3 := lt_of_lt_of_le hl2 hlγ
      have hexp : Real.log 2 ≤ Real.log c0 + j * Real.log gamma3 - c * rho α ((j + 7 : ℕ) : ℝ) := by
        have h1 : c * rho α ((j + 7 : ℕ) : ℝ) ≤ Real.log gamma3 / 2 * ((j + 7 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hρk hc.le
          rw [show c * (Real.log gamma3 / (2 * c) * ((j + 7 : ℕ) : ℝ)) =
            Real.log gamma3 / 2 * ((j + 7 : ℕ) : ℝ) by field_simp] at this
          exact this
        have h2 : 2 * (Real.log 2 - Real.log c0 + 7 * Real.log gamma3) < K2 * Real.log gamma3 := by
          rwa [div_lt_iff₀ hlg] at hK2
        have h3 := mul_le_mul_of_nonneg_right hK2' hlg.le
        push_cast at h1 h3 ⊢
        nlinarith
      have : Real.exp (Real.log 2) ≤ X := by
        simp only [X]
        rw [← Real.exp_log hc0, ← Real.exp_log (show 0 < gamma3 ^ j by positivity), ← Real.exp_add,
          ← Real.exp_add, Real.log_pow]
        apply Real.exp_le_exp.2; linarith
      rwa [Real.exp_log (by norm_num)] at this
    -- `W(k) ≥ X/2`
    have hm := hM j hj1
    have hρjk : rho α j ≤ rho α ((j + 7 : ℕ) : ℝ) := rho_mono hα0 hjR (by push_cast; linarith)
    have hmX : X ≤ c0 * mp 3 j := by
      simp only [X]; rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc0.le
      refine le_trans ?_ hm
      gcongr
    have hW : X / 2 ≤ W (j + 7) := by linarith
    -- `γ^k e^{-c' ρ(k)} ≤ X/2`
    have hA := habs _ (show (1 : ℝ) ≤ ((j + 7 : ℕ) : ℝ) by push_cast; linarith)
    simp only [pow_zero, mul_one] at hA
    have he4 : Real.exp (-(c4 * rho α ((j + 7 : ℕ) : ℝ))) ≤ c0 / (2 * 3 ^ 7) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      rw [inv_div]; exact hA
    have hg7 : gamma3 ^ 7 ≤ 3 ^ 7 := pow_le_pow_left₀ hγ.le hg.2 7
    calc gamma3 ^ (j + 7) * Real.exp (-((c + c4 + L) * rho α ((j + 7 : ℕ) : ℝ)))
        ≤ (gamma3 ^ j * 3 ^ 7) * (Real.exp (-(c * rho α ((j + 7 : ℕ) : ℝ))) *
            (c0 / (2 * 3 ^ 7)) * 1) := by
          rw [hsplit, pow_add]
          apply mul_le_mul (mul_le_mul_of_nonneg_left hg7 (by positivity)) _ (by positivity)
            (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left he4 (Real.exp_pos _).le) (by
            have := Real.exp_le_one_iff.2 (show -(L * rho α ((j + 7 : ℕ) : ℝ)) ≤ 0 by nlinarith)
            exact this) (by positivity) (by positivity)
      _ = X / 2 := by simp only [X]; field_simp
      _ ≤ W (j + 7) := hW
  · -- `3 ≤ k < K`: `γ^k e^{-c'ρ(k)} ≤ 3^K · 3^{-K} = 1 ≤ 3 ≤ W(k)`
    have hgk : gamma3 ^ k ≤ 3 ^ K := (pow_le_pow_left₀ hγ.le hg.2 k).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hW3 : (3 : ℝ) ≤ W k := by exact_mod_cast hU.ge3 k hk
    calc gamma3 ^ k * Real.exp (-((c + c4 + L) * rho α k))
        ≤ 3 ^ K * (1 * 1 * (1 / 3 ^ K)) := by
          rw [hsplit]
          exact mul_le_mul hgk (mul_le_mul (mul_le_mul hc' hc4' (by positivity) (by norm_num)) hL1
            (by positivity) (by norm_num)) (by positivity) (by positivity)
      _ = 1 := by field_simp
      _ ≤ W k := by linarith

/-- `thm:E`: (A) ⇔ (A') ⇔ (M) ⇔ (C) ⇔ (B), for every `0 ≤ α < 1`. The equivalences (A) ⇔ (A') ⇔ (M)
involve only caps and induced matchings and use no hypothesis; those with (B), (C) use the
conclusions of `thm:U` (`UHyp`, admitted). -/
theorem thmE (hU : UHyp W c0 c1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (EA α ↔ EA' α) ∧ (EA α ↔ EM α) ∧ (EM α ↔ EC W α) ∧ (EC W α ↔ EB W α) :=
  ⟨thmE_A_A' hα0 hα1, thmE_A_M hα0 hα1, ⟨thmE_M_C hU hα0 hα1, thmE_C_M hU hα0 hα1⟩,
    ⟨thmE_C_B hU hα0 hα1, thmE_B_C hU hα0 hα1⟩⟩

/-- `thm:E`, constant factor: if `W_3(2k) ≤ C W_3(k)^2` for every `k ≥ 3` (`C ≥ 1`), then
`W_3(k) ≥ γ_3^k / C` and `r_3(3k) ≥ 2 γ_3^{3k} / (C c_1 k^{10})^3` for every `k ≥ 3`. -/
theorem thmE_const (hU : UHyp W c0 c1) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ k, 3 ≤ k → (W (2 * k) : ℝ) ≤ C * (W k : ℝ) ^ 2) (k : ℕ) (hk : 3 ≤ k) :
    gamma3 ^ k / C ≤ W k ∧ 2 * gamma3 ^ (3 * k) / (C * c1 * (k : ℝ) ^ 10) ^ 3 ≤ r3 (3 * k) := by
  have hW : gamma3 ^ k / C ≤ W k := by
    have := doubling_i (f := fun n => (W n : ℝ)) (n0 := 3)
      (fun n hn => by have := hU.ge3 n hn; positivity) gamma3_pos hU.lim hk (by omega) hC le_rfl
      (fun i => by
        simp only [Real.rpow_zero, mul_one]
        exact h _ (hk.trans (Nat.le_mul_of_pos_left _ (by positivity))))
    simpa using this
  refine ⟨hW, ?_⟩
  have hc1 := hU.c1pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set y := gamma3 ^ k / (C * c1 * (k : ℝ) ^ 10)
  have hy0 : 0 ≤ y := by have := gamma3_pos; positivity
  have hy : y ≤ (mp 3 (3 * k) : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := hW.trans (hU.up k hk)
    simp only [y]
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ mp 3 (3 * k) by positivity) (1 / 3 : ℝ)]
  have hy3 : y ^ 3 ≤ mp 3 (3 * k) := by
    calc y ^ 3 ≤ ((mp 3 (3 * k) : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ hy0 hy 3
      _ = mp 3 (3 * k) := by
        rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have hr : 2 * (mp 3 (3 * k) : ℝ) ≤ r3 (3 * k) := by exact_mod_cast (m3_r3 (3 * k)).1
  have hC0 : 0 < C := by linarith
  calc 2 * gamma3 ^ (3 * k) / (C * c1 * (k : ℝ) ^ 10) ^ 3 = 2 * y ^ 3 := by
        simp only [y]; rw [div_pow, mul_comm 3 k, pow_mul]; ring
    _ ≤ (r3 (3 * k) : ℝ) := by linarith

/-- Tyrrell's caps (cited, `rem:values`): `γ_3 ≥ 2.218`. Admitted as a hypothesis. -/
def TyrrellHyp : Prop := (2.218 : ℝ) ≤ gamma3

/-- `thm:E`, `C = 1`: `W_3(3) ≥ 11` and `W_3(4) ≥ 25`, under Tyrrell's bound. -/
theorem thmE_C1 (hU : UHyp W c0 c1) (hT : TyrrellHyp)
    (h : ∀ k, 3 ≤ k → (W (2 * k) : ℝ) ≤ 1 * (W k : ℝ) ^ 2) : 11 ≤ W 3 ∧ 25 ≤ W 4 := by
  have h3 := (thmE_const hU le_rfl h 3 le_rfl).1
  have h4 := (thmE_const hU le_rfl h 4 (by norm_num)).1
  have p3 : (2.218 : ℝ) ^ 3 ≤ gamma3 ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
  have p4 : (2.218 : ℝ) ^ 4 ≤ gamma3 ^ 4 := pow_le_pow_left₀ (by norm_num) hT 4
  simp only [div_one] at h3 h4
  have a3 : (10 : ℝ) < W 3 := by nlinarith
  have a4 : (24 : ℝ) < W 4 := by nlinarith
  exact ⟨by exact_mod_cast a3, by exact_mod_cast a4⟩

end CompleteInstances

#print axioms CompleteInstances.r3_le_gamma
#print axioms CompleteInstances.gamma3_bounds
#print axioms CompleteInstances.thmE_A_A'
#print axioms CompleteInstances.thmE_A_M
#print axioms CompleteInstances.thmE
#print axioms CompleteInstances.thmE_const
#print axioms CompleteInstances.thmE_C1
