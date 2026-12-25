import EffectiveBautin.K_gen

/-!
# Article K — section `sec:cubic` : `cub:prop:division`, `thm:cubic`, `cub:cor:five`,
constantes de `cub:lem:loc`, Lean 4 + Mathlib

Modèle polynomial en la variable `τ = (r/R)²` (`k = 1` dans `K_div.lean`). Constantes :
`R = 2/25`, `s₀ = 1/40`, `Φ = 4`, `L = Φs₀² = 1/400`, `y₁ = 51/2000`,
`ω₁ = (L+Φy₁²)/(1-Φy₁²)`, `y₀ = s₀ exp((π/2)ω₁)`, `p = (y₀/R)²`, `δ_n = (1+p)^n - 1`.
Tout le calcul numérique sur ces constantes est fait ici (`π < 3.1416`, `Real.exp_bound'`).

Entrées admises :
* `CubE n e t` : `cub:prop:E` dans la région I (`n = 3`) ou II (`n = 5`), `D(τ) = Σ_{i≤n} l_iτ^i + E`,
  `l₀ = 2λ`, `l_i = t_i 𝔤_i R^{2i}` (`𝔤_i` = générateurs de la région, vus comme des réels donnés),
  `‖E‖₁ ≤ Σ e_iA_i` avec les `e_i` publiés, et `D(0) = (2/π) sinh(πλ)` — « admis : certificat
  numérique + analyse ».
* les zéros `τ_k ∈ (0, p]` donnés par `cub:lem:loc` + `cub:lem:zeros` (ordre = multiplicité) et
  `P_m ∣ D` — « admis : analyse ».
-/

namespace EffectiveBautin

open Polynomial Finset

namespace Cub

noncomputable section

def R : ℝ := 2 / 25
def s0 : ℝ := 1 / 40
def Φ : ℝ := 4
def L : ℝ := Φ * s0 ^ 2
def y1 : ℝ := 51 / 2000
def ω1 : ℝ := (L + Φ * y1 ^ 2) / (1 - Φ * y1 ^ 2)
def y0 : ℝ := s0 * Real.exp (Real.pi / 2 * ω1)
def p : ℝ := (y0 / R) ^ 2

lemma ω1_eq : ω1 = 5101 / 997399 := by norm_num [ω1, L, Φ, s0, y1]

lemma exp_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + x + 3 / 4 * x ^ 2 := by
  have := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- `cub:lem:loc`: `L = 1/400`, `s₀ e^{πω₁} ≤ y₁`, `y₀ ≤ 0.02521`, `p ≤ 0.0993` (in fact
`p ≤ 0.0992412`). -/
lemma loc_numeric : L = 1 / 400 ∧ s0 * Real.exp (Real.pi * ω1) ≤ y1 ∧ y0 ≤ 2521 / 10 ^ 5 ∧
    p ≤ 992412 / 10 ^ 7 ∧ 0 ≤ p := by
  have hpi := Real.pi_lt_d4; have hpi0 := Real.pi_pos
  rw [show L = 1 / 400 by norm_num [L, Φ, s0]]
  have hx1 : Real.pi * ω1 ≤ 16068 / 10 ^ 6 := by rw [ω1_eq]; nlinarith
  have hx2 : Real.pi / 2 * ω1 ≤ 80336 / 10 ^ 7 := by rw [ω1_eq]; nlinarith
  have hω : 0 ≤ ω1 := by rw [ω1_eq]; norm_num
  have e1 := exp_le (Real.pi * ω1) (by positivity) (by linarith)
  have e2 := exp_le (Real.pi / 2 * ω1) (by positivity) (by linarith)
  have hy0 : y0 ≤ 1 / 40 * (1 + 80336 / 10 ^ 7 + 3 / 4 * (80336 / 10 ^ 7) ^ 2) := by
    unfold y0 s0
    have : Real.exp (Real.pi / 2 * ω1) ≤ 1 + 80336 / 10 ^ 7 + 3 / 4 * (80336 / 10 ^ 7) ^ 2 := by
      refine e2.trans ?_
      have : 0 ≤ Real.pi / 2 * ω1 := by positivity
      nlinarith
    linarith
  have hy00 : 0 ≤ y0 := by unfold y0 s0; positivity
  refine ⟨rfl, ?_, hy0.trans (by norm_num), ?_, by unfold p; positivity⟩
  · unfold s0 y1
    have : Real.exp (Real.pi * ω1) ≤ 1 + 16068 / 10 ^ 6 + 3 / 4 * (16068 / 10 ^ 6) ^ 2 := by
      refine e1.trans ?_
      have : 0 ≤ Real.pi * ω1 := by positivity
      nlinarith
    linarith
  · unfold p R
    rw [div_pow, div_le_iff₀ (by norm_num)]
    have : y0 ^ 2 ≤ (1 / 40 * (1 + 80336 / 10 ^ 7 + 3 / 4 * (80336 / 10 ^ 7) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hy00 hy0 2
    norm_num at this ⊢; linarith

lemma p_nonneg : 0 ≤ p := loc_numeric.2.2.2.2
lemma p_le : p ≤ 992412 / 10 ^ 7 := loc_numeric.2.2.2.1

/-- `cub:prop:division`, region I: `δ₃ ≤ 0.3283`, `κ ≤ 4.5·10⁻⁴`, `F ≤ 0.2347 < 1`. -/
lemma regI_numeric :
    (1 + p) ^ 3 - 1 ≤ 3283 / 10000 ∧
    max ((552 : ℝ) / 1000 - 962 / 10000) 0 * p ^ 3 ≤ 45 / 10 ^ 5 ∧
    0 < 1 - ((1 + p) ^ 3 - 1) - max ((552 : ℝ) / 1000 - 962 / 10000) 0 * p ^ 3 ∧
    (962 / 10000 * ((1 + p) ^ 3 - 1) + 1255 / 10000 +
      max ((552 : ℝ) / 1000 - 962 / 10000) 0 * p ^ 3) /
      (1 - ((1 + p) ^ 3 - 1) - max ((552 : ℝ) / 1000 - 962 / 10000) 0 * p ^ 3) ≤ 2347 / 10000 := by
  have h0 := p_nonneg; have h1 := p_le
  have hm : max ((552 : ℝ) / 1000 - 962 / 10000) 0 = 4558 / 10000 := by norm_num
  rw [hm]
  have hp3 : p ^ 3 ≤ (992412 / 10 ^ 7) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have hd : (1 + p) ^ 3 ≤ (1 + 992412 / 10 ^ 7) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hd0 : 1 ≤ (1 + p) ^ 3 := one_le_pow₀ (by linarith)
  have hp30 : 0 ≤ p ^ 3 := by positivity
  have hden : 0 < 1 - ((1 + p) ^ 3 - 1) - 4558 / 10000 * p ^ 3 := by norm_num at hd hp3 ⊢; linarith
  refine ⟨by norm_num at hd ⊢; linarith, by norm_num at hp3 ⊢; linarith, hden, ?_⟩
  rw [div_le_iff₀ hden]; norm_num at hd hp3 ⊢; nlinarith

/-- `cub:prop:division`, region II: `δ₅ ≤ 0.6050`, `κ ≤ 3.8·10⁻⁶`, `F ≤ 0.6879 < 1`. -/
lemma regII_numeric :
    (1 + p) ^ 5 - 1 ≤ 6050 / 10000 ∧
    max ((552 : ℝ) / 1000 - 1597 / 10000) 0 * p ^ 5 ≤ 38 / 10 ^ 7 ∧
    0 < 1 - ((1 + p) ^ 5 - 1) - max ((552 : ℝ) / 1000 - 1597 / 10000) 0 * p ^ 5 ∧
    (1597 / 10000 * ((1 + p) ^ 5 - 1) + 1751 / 10000 +
      max ((552 : ℝ) / 1000 - 1597 / 10000) 0 * p ^ 5) /
      (1 - ((1 + p) ^ 5 - 1) - max ((552 : ℝ) / 1000 - 1597 / 10000) 0 * p ^ 5) ≤ 6879 / 10000 := by
  have h0 := p_nonneg; have h1 := p_le
  have hm : max ((552 : ℝ) / 1000 - 1597 / 10000) 0 = 3923 / 10000 := by norm_num
  rw [hm]
  have hp5 : p ^ 5 ≤ (992412 / 10 ^ 7) ^ 5 := pow_le_pow_left₀ h0 h1 5
  have hd : (1 + p) ^ 5 ≤ (1 + 992412 / 10 ^ 7) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have hd0 : 1 ≤ (1 + p) ^ 5 := one_le_pow₀ (by linarith)
  have hp50 : 0 ≤ p ^ 5 := by positivity
  have hden : 0 < 1 - ((1 + p) ^ 5 - 1) - 3923 / 10000 * p ^ 5 := by norm_num at hd hp5 ⊢; linarith
  refine ⟨by norm_num at hd ⊢; linarith, by norm_num at hp5 ⊢; linarith, hden, ?_⟩
  rw [div_le_iff₀ hden]; norm_num at hd hp5 ⊢; nlinarith

end

end Cub

open Cub

/-- `l₀ = 2λ`, `l_i = t_i 𝔤_i R^{2i}`. -/
noncomputable def lvecC (lam : ℝ) (g t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2 * lam
  | i => t i * g i * Cub.R ^ (2 * i)

/-- `cub:prop:E` in a region with `n + 1` generators (`n + 1 = 3` region I, `5` region II), with
constants `e`, plus `D(0) = (2/π) sinh(πλ)` — **admis : certificat numérique + analyse**. -/
def CubE (n : ℕ) (e : ℕ → ℝ) (lam : ℝ) (g t : ℕ → ℝ) (D : ℝ[X]) : Prop :=
  (∃ E : ℝ[X], D = lead 1 (n + 1) (lvecC lam g t) + E ∧
    nrm E ≤ ∑ i ∈ range (n + 2), e i * |lvecC lam g t i|) ∧
  D.eval 0 = 2 / Real.pi * Real.sinh (Real.pi * lam)

/-- Region I: `e = (0.552, 0.0461, 0.0962, 0.1255)`, `t = (2, -2, -3/4)`. -/
noncomputable def eI : ℕ → ℝ := fun i => if i = 0 then 552 / 1000 else if i = 1 then 461 / 10000 else
  if i = 2 then 962 / 10000 else 1255 / 10000
noncomputable def tI : ℕ → ℝ := fun i => if i = 1 then 2 else if i = 2 then -2 else -(3 / 4)
/-- Region II: `e = (0.552, 0.0462, 0.0964, 0.1077, 0.1597, 0.1751)`,
`t = (2, -2, -1/4, -1, -1/3)`. -/
noncomputable def eII : ℕ → ℝ := fun i => if i = 0 then 552 / 1000 else if i = 1 then 462 / 10000 else
  if i = 2 then 964 / 10000 else if i = 3 then 1077 / 10000 else if i = 4 then 1597 / 10000
  else 1751 / 10000
noncomputable def tII : ℕ → ℝ := fun i => if i = 1 then 2 else if i = 2 then -2 else if i = 3 then -(1 / 4)
  else if i = 4 then -1 else -(1 / 3)

/-- Zeros `τ_k ∈ (0, p]` (`cub:lem:loc` + `cub:lem:zeros`) — **admis**. -/
def CubRoots (τ : ℕ → ℝ) : Prop := ∀ i, 0 < τ i ∧ τ i ≤ Cub.p

lemma abs_le_D0 (lam : ℝ) : |lvecC lam g t 0| ≤ |2 / Real.pi * Real.sinh (Real.pi * lam)| := by
  simp only [lvecC]
  have h : |2 / Real.pi * Real.sinh (Real.pi * lam)| = 2 / Real.pi * |Real.sinh (Real.pi * lam)| := by
    rw [abs_mul, abs_div, abs_two, abs_of_pos Real.pi_pos]
  rw [h, abs_mul, abs_two]
  have := abs_le_abs_sinh (Real.pi * lam)
  rw [abs_mul, abs_of_pos Real.pi_pos] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith [abs_nonneg lam]

/-- **`cub:prop:division`** (modèle polynomial), région I (`n = 3`) et région II (`n = 5`) :
`A_n > 0`, `‖G - l_n‖₁ ≤ F A_n`, `G` sans zéro dans le disque unité fermé (réel et complexe),
`A₀ ≤ (1+F) pⁿ A_n`, avec `F = 0.2347`, resp. `0.6879`. -/
theorem cub_division (N : ℕ) (hN : N = 2 ∨ N = 4) (e : ℕ → ℝ) (he : (N = 2 ∧ e = eI) ∨ (N = 4 ∧ e = eII))
    (lam : ℝ) (g t : ℕ → ℝ) (D : ℝ[X]) (τ : ℕ → ℝ) (hE : CubE N e lam g t D) (hr : CubRoots τ)
    (hDne : D ≠ 0) (hdiv : Rprod τ (N + 1) ∣ D) :
    ∃ G : ℝ[X], D = Rprod τ (N + 1) * G ∧ 0 < |lvecC lam g t (N + 1)| ∧
      (∀ x : ℝ, |x| ≤ 1 → G.eval x ≠ 0) ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z G ≠ 0) ∧
      |lvecC lam g t 0| ≤ (1 + (if N = 2 then 2347 / 10000 else 6879 / 10000)) * Cub.p ^ (N + 1) *
        |lvecC lam g t (N + 1)| := by
  obtain ⟨G, hG⟩ := hdiv
  obtain ⟨⟨E, hD, hEb⟩, hD0⟩ := hE
  have hp0 := p_nonneg
  have hτ : ∀ i, |τ i| ≤ Cub.p := fun i => by rw [abs_of_pos (hr i).1]; exact (hr i).2
  have hQ := Rprod_sub_bound τ Cub.p hτ (N + 1)
  have hQ' : nrm (Rprod τ (N + 1) - X ^ (1 * (N + 1))) ≤ (1 + Cub.p) ^ (N + 1) - 1 := by
    rwa [one_mul]
  have hD0' : |lvecC lam g t 0| ≤ |D.eval 0| := by rw [hD0]; exact abs_le_D0 lam
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨-, -, hden, hF⟩ := regI_numeric
    obtain ⟨hpos, -, hreal, hcpx, -, hA0⟩ := division_zero_free 1 2 (by norm_num) _ eI (962 / 10000)
      ((1 + Cub.p) ^ 3 - 1) Cub.p D E (Rprod τ 3) G hD hEb
      (fun i hi hi2 => by interval_cases i <;> norm_num [eI]) (by norm_num) (by norm_num) hQ'
      (fun j hj => Rprod_sub_coeff τ 3 j hj) (Rprod_eval_zero τ Cub.p hτ 3) hp0 hG hD0' hDne
      (by simpa [eI] using hden) (2347 / 10000) (by simpa [eI] using hF) (by norm_num)
    exact ⟨G, hG, hpos, hreal, hcpx, by simpa using hA0⟩
  · obtain ⟨-, -, hden, hF⟩ := regII_numeric
    obtain ⟨hpos, -, hreal, hcpx, -, hA0⟩ := division_zero_free 1 4 (by norm_num) _ eII
      (1597 / 10000) ((1 + Cub.p) ^ 5 - 1) Cub.p D E (Rprod τ 5) G hD hEb
      (fun i hi hi2 => by interval_cases i <;> norm_num [eII]) (by norm_num) (by norm_num) hQ'
      (fun j hj => Rprod_sub_coeff τ 5 j hj) (Rprod_eval_zero τ Cub.p hτ 5) hp0 hG hD0' hDne
      (by simpa [eII] using hden) (6879 / 10000) (by simpa [eII] using hF) (by norm_num)
    exact ⟨G, hG, hpos, hreal, hcpx, by simpa using hA0⟩

/-- **`thm:cubic`** (modèle polynomial) : région II (cas général) ⇒ multiplicité totale `≤ 5` ;
région I (`|A| ≤ |C|`) ⇒ `≤ 3`. Ici `m` unités de multiplicité donnent `m` zéros `τ_k ∈ (0,p]`
avec `P_m ∣ D`, `D ≢ 0`. -/
theorem thm_cubic (N : ℕ) (hN : N = 2 ∨ N = 4) (e : ℕ → ℝ)
    (he : (N = 2 ∧ e = eI) ∨ (N = 4 ∧ e = eII)) (lam : ℝ) (g t : ℕ → ℝ) (D : ℝ[X])
    (τ : ℕ → ℝ) (hE : CubE N e lam g t D) (hr : CubRoots τ) (hDne : D ≠ 0) (m : ℕ)
    (hm : Rprod τ m ∣ D) : m ≤ N + 1 := by
  by_contra h
  have hdiv : Rprod τ (N + 1) ∣ D :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (by omega))).trans hm
  obtain ⟨G, hG, -, hreal, -⟩ := cub_division N hN e he lam g t D τ hE hr hDne hdiv
  have hp1 : Cub.p ≤ 1 := p_le.trans (by norm_num)
  exact h (count_le_R τ (N + 1) m D G hG hreal
    (fun i => by rw [abs_of_pos (hr i).1]; exact (hr i).2.trans hp1) hm)

/-- **`cub:cor:five`** (modèle polynomial, région II) : cinq unités de multiplicité ⇒ `𝔤₅ ≠ 0`
et `|λ| ≤ (1/6)(1+F)p⁵R¹⁰|𝔤₅| ≤ 3·10⁻¹⁷|𝔤₅|` (avec `t₅ = -1/3`). La partie « `|C| < |A|` » est
`thm_cubic` en région I. -/
theorem cub_cor_five (lam : ℝ) (g : ℕ → ℝ) (D : ℝ[X]) (τ : ℕ → ℝ)
    (hE : CubE 4 eII lam g tII D) (hr : CubRoots τ) (hDne : D ≠ 0) (h5 : Rprod τ 5 ∣ D) :
    g 5 ≠ 0 ∧ |lam| ≤ 3 / 10 ^ 17 * |g 5| := by
  obtain ⟨G, -, hpos, -, -, hA0⟩ := cub_division 4 (Or.inr rfl) eII (Or.inr ⟨rfl, rfl⟩) lam g tII
    D τ hE hr hDne h5
  have e5 : |lvecC lam g tII 5| = 1 / 3 * Cub.R ^ 10 * |g 5| := by
    simp only [lvecC, tII]; norm_num [abs_mul, Cub.R]; ring
  have e0 : |lvecC lam g tII 0| = 2 * |lam| := by simp [lvecC, abs_mul]
  rw [e5] at hpos hA0; rw [e0] at hA0
  refine ⟨fun h => by rw [h, abs_zero, mul_zero] at hpos; exact lt_irrefl 0 hpos, ?_⟩
  have hp5 : Cub.p ^ 5 ≤ (992412 / 10 ^ 7) ^ 5 := pow_le_pow_left₀ p_nonneg p_le 5
  have hg := abs_nonneg (g 5)
  have : (1 + (if (4:ℕ) = 2 then (2347:ℝ) / 10000 else 6879 / 10000)) = 1 + 6879 / 10000 := by
    norm_num
  rw [this] at hA0
  have h2 : (1 + 6879 / 10000) * Cub.p ^ 5 * (1 / 3 * Cub.R ^ 10 * |g 5|) ≤
      (1 + 6879 / 10000) * (992412 / 10 ^ 7) ^ 5 * (1 / 3 * Cub.R ^ 10 * |g 5|) := by
    gcongr
  norm_num [Cub.R] at h2 hA0 ⊢
  linarith

end EffectiveBautin

#print axioms EffectiveBautin.Cub.loc_numeric
#print axioms EffectiveBautin.Cub.regI_numeric
#print axioms EffectiveBautin.Cub.regII_numeric
#print axioms EffectiveBautin.cub_division
#print axioms EffectiveBautin.thm_cubic
#print axioms EffectiveBautin.cub_cor_five
