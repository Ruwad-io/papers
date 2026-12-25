import EffectiveBautin.K_main
import EffectiveBautin.K

/-!
# Article K — section `sec:radius` : `thm:radius`, `rad:division`, `thm:hier-radius`,
`rad:cor-unique`, Lean 4 + Mathlib

Modèle polynomial (`K_div.lean`). Constantes : `R⋆ = 1/52`. Entrées admises (hypothèses
explicites) :
* `PropER` : `rad:E` (+ `rad:analytic`, `rad:lambda`, `rad:lyap`, …) avec les valeurs certifiées
  par `cert.py` (boules imprimées, bornées ici par la valeur imprimée plus une demi-unité du
  dernier chiffre) : `ẽ₀ ≤ 1.928375`, `ẽ₁ ≤ 0.05019545`, `ẽ₂ ≤ 0.04954465`, `ẽ₃ ≤ 0.03387855`,
  et `D̃(0) = sinh(2πλ)/π` — « admis : certificat numérique (arithmétique de boules) + analyse ».
* `RadRoots` : `rad:roots` + `rad:pass` (passe 2) : paires de zéros `α > 0 > β` avec
  `|α|,|β| ≤ q̃ ≤ 0.4867`, `|α+β| ≤ ς ≤ 7.210385·10⁻⁴`, `|αβ| ≤ p̃ ≤ 0.2279845` — « admis ».
Toutes les autres étapes (division, comptage, signes, élimination linéaire, constantes finales)
sont démontrées.
-/

namespace EffectiveBautin

open Polynomial Finset

namespace Rad

noncomputable section

def Rs : ℝ := 1 / 52
def E0 : ℝ := 1928375 / 10 ^ 6
def E1 : ℝ := 5019545 / 10 ^ 8
def E2 : ℝ := 4954465 / 10 ^ 8
def E3 : ℝ := 3387855 / 10 ^ 8
def ςr : ℝ := 7210385 / 10 ^ 10
def pr : ℝ := 2279845 / 10 ^ 7
def qr : ℝ := 4867 / 10 ^ 4

/-- `rad:pass`: `δ̃₃ = (1+ς+p̃)³ - 1 ≤ 0.8550`. -/
lemma δ3_le : (1 + ςr + pr) ^ 3 - 1 ≤ 8550 / 10000 := by norm_num [ςr, pr]

/-- `rad:division`: `κ̃ ≤ 0.02226`, `F̃ ≤ 0.8070 < 1`, `1 - δ̃₃ - κ̃ > 0`. -/
lemma F_le : (E1 * ((1 + ςr + pr) ^ 3 - 1) + E3 + max (E0 - E1) 0 * pr ^ 3) /
    (1 - ((1 + ςr + pr) ^ 3 - 1) - max (E0 - E1) 0 * pr ^ 3) ≤ 807 / 1000 ∧
    0 < 1 - ((1 + ςr + pr) ^ 3 - 1) - max (E0 - E1) 0 * pr ^ 3 := by
  have hm : max (E0 - E1) 0 = E0 - E1 := max_eq_left (by norm_num [E0, E1])
  rw [hm]
  have hd : 0 < 1 - ((1 + ςr + pr) ^ 3 - 1) - (E0 - E1) * pr ^ 3 := by norm_num [ςr, pr, E0, E1]
  refine ⟨?_, hd⟩
  rw [div_le_iff₀ hd]; norm_num [ςr, pr, E0, E1, E3]

end

end Rad

open Rad

/-- `rad:E` (+ `D̃(0) = sinh(2πλ)/π`), polynomial model — **admis : certificat numérique
(`cert.py`, arithmétique de boules) et analyse**. -/
def PropER (lam a b c d e : ℝ) (D : ℝ[X]) : Prop :=
  (∃ E : ℝ[X], D = lead 2 3 (lvec Rs lam a b c d e) + E ∧
    nrm E ≤ E0 * |lvec Rs lam a b c d e 0| + E1 * |lvec Rs lam a b c d e 1| +
      E2 * |lvec Rs lam a b c d e 2| + E3 * |lvec Rs lam a b c d e 3|) ∧
  D.eval 0 = Real.sinh (2 * Real.pi * lam) / Real.pi

/-- `rad:roots` + `rad:pass` (pass 2) — **admis**. -/
def RadRoots (α β : ℕ → ℝ) : Prop := Pairs α β qr ςr pr

lemma dom_of_propER {lam a b c d e : ℝ} {D : ℝ[X]} (h : PropER lam a b c d e D) :
    Dom (lvec Rs lam a b c d e) E0 E1 E2 E3 D :=
  ⟨h.1, by rw [h.2]; exact two_abs_le_sinh lam⟩

/-- **`thm:radius`(1)** (modèle polynomial) : les unités de multiplicité des cycles rencontrant
`|z| ≤ 1/120` donnent des paires de zéros (`RadRoots`, `Q_m ∣ D̃`) ; alors `m ≤ 3`. -/
theorem thm_radius_1 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ) (m : ℕ)
    (hE : PropER lam a b c d e D) (hL : RadRoots α β) (hDne : D ≠ 0) (hm : Qprod α β m ∣ D) :
    m ≤ 3 := by
  obtain ⟨hF, hden⟩ := F_le
  exact gen_count3 _ _ _ _ _ E1 qr ςr pr (807 / 1000) D α β (dom_of_propER hE) hL
    (by norm_num [qr]) hDne m hm le_rfl (by norm_num [E1, E2]) (by norm_num [E1])
    (by norm_num [E1]) hden hF (by norm_num)

/-- **`rad:division`** (modèle polynomial) : `Ã₃ > 0`, `G` sans zéro dans le disque unité fermé
(réel et complexe), signe de `G(0)`, `Ã₀ ≤ (1+F̃) p̃³ Ã₃` avec `F̃ = 0.807`. -/
theorem rad_division (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropER lam a b c d e D) (hL : RadRoots α β) (hDne : D ≠ 0) (h3 : Qprod α β 3 ∣ D) :
    ∃ G : ℝ[X], D = Qprod α β 3 * G ∧ 0 < |lvec Rs lam a b c d e 3| ∧
      (∀ x : ℝ, |x| ≤ 1 → G.eval x ≠ 0) ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z G ≠ 0) ∧
      0 < lvec Rs lam a b c d e 3 * G.eval 0 ∧
      |lvec Rs lam a b c d e 0| ≤ (1 + 807 / 1000) * pr ^ 3 * |lvec Rs lam a b c d e 3| := by
  obtain ⟨hF, hden⟩ := F_le
  exact gen_div3 _ _ _ _ _ E1 qr ςr pr (807 / 1000) D α β (dom_of_propER hE) hL hDne h3 le_rfl
    (by norm_num [E1, E2]) (by norm_num [E1]) (by norm_num [E1]) hden hF (by norm_num)

/-- **`thm:radius`(2)** (modèle polynomial) : avec trois paires, `D̃` n'a pas d'autre zéro réel
`s₁`, `|s₁| ≤ 1` (le passage « orbite rencontrant `|z| ≤ 1/64` ⇒ tel zéro » est admis). -/
theorem thm_radius_2 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropER lam a b c d e D) (hL : RadRoots α β) (hDne : D ≠ 0) (h3 : Qprod α β 3 ∣ D)
    (s₁ : ℝ) (hs : |s₁| ≤ 1) (hD : D.eval s₁ = 0) (hnew : ∀ i < 3, s₁ ≠ α i ∧ s₁ ≠ β i) :
    False := by
  obtain ⟨G, hG, -, hreal, -⟩ := rad_division lam a b c d e D α β hE hL hDne h3
  exact separation α β 3 D G hG hreal s₁ hs hD (Qprod_eval_ne α β 3 s₁ hnew)

/-- **`thm:radius`(3)** (modèle polynomial) : `g₃ ≠ 0`, `λg₃ > 0`,
`|a-2b| ≤ 6.64·10⁻⁴|b||b²-d²-e²|`, `|c| ≤ 8.18·10⁻⁸|be(2a+b)(b²-d²-e²)|`,
`|λ| ≤ 6.77·10⁻¹³|g₃|`. -/
theorem thm_radius_3 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropER lam a b c d e D) (hL : RadRoots α β) (hDne : D ≠ 0) (h3 : Qprod α β 3 ∣ D) :
    g3 a b d e ≠ 0 ∧ 0 < lam * g3 a b d e ∧
    |a - 2 * b| ≤ 664 / 10 ^ 6 * (|b| * |b ^ 2 - d ^ 2 - e ^ 2|) ∧
    |c| ≤ 818 / 10 ^ 10 * |b * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)| ∧
    |lam| ≤ 677 / 10 ^ 15 * |g3 a b d e| := by
  obtain ⟨G, hG, hpos, -, -, hsign, hA0⟩ := rad_division lam a b c d e D α β hE hL hDne h3
  set l := lvec Rs lam a b c d e with hl
  have hl3 : l 3 = -(5 / 4) * g3 a b d e * Rs ^ 6 := rfl
  have hg3 : g3 a b d e ≠ 0 := by
    intro h; rw [hl3, h] at hpos; simp at hpos
  have hsgn : 0 < lam * g3 a b d e := by
    have hQ0 : (Qprod α β 3).eval 0 < 0 := by
      rw [Qprod_eval_zero_eq]
      simp only [prod_range_succ, prod_range_zero, one_mul]
      have h0 := mul_neg_of_pos_of_neg (hL.pos 0) (hL.neg 0)
      have h1 := mul_neg_of_pos_of_neg (hL.pos 1) (hL.neg 1)
      have h2 := mul_neg_of_pos_of_neg (hL.pos 2) (hL.neg 2)
      nlinarith [mul_pos_of_neg_of_neg h0 h1]
    have hD0 : D.eval 0 = (Qprod α β 3).eval 0 * G.eval 0 := by rw [hG, eval_mul]
    have h1 : l 3 * D.eval 0 < 0 := by rw [hD0]; nlinarith
    rw [hE.2, hl3] at h1
    have h2 : 0 < g3 a b d e * Real.sinh (2 * Real.pi * lam) := by
      have hR : (0:ℝ) < Rs ^ 6 := by norm_num [Rs]
      have hpi := Real.pi_pos
      have : -(5 / 4) * g3 a b d e * Rs ^ 6 * (Real.sinh (2 * Real.pi * lam) / Real.pi) =
          -(5 / 4) * Rs ^ 6 / Real.pi * (g3 a b d e * Real.sinh (2 * Real.pi * lam)) := by
        field_simp
      rw [this] at h1
      have hc : -(5 / 4) * Rs ^ 6 / Real.pi < 0 := by
        apply div_neg_of_neg_of_pos _ hpi; nlinarith
      nlinarith
    have := sinh_mul_pos_iff (2 * Real.pi * lam) (g3 a b d e) h2
    have hpi := Real.pi_pos
    nlinarith [this]
  obtain ⟨Elo, Ehi, hElo, hEhi, hEsum, hlow, -⟩ := gen_low l E0 E1 E2 E3 qr ςr pr D α β
    (dom_of_propER hE) hL 3 h3 (by norm_num [ςr, pr])
  simp only [Finset.sum_filter, sum_range_succ, sum_range_zero] at hlow
  norm_num at hlow
  obtain ⟨eA0, eA1, eA2, eA3⟩ := lvec_abs Rs lam a b c d e (by norm_num [Rs])
  have hbe : 0 < |b * e * (2 * a + b)| := by
    apply abs_pos.mpr; intro h; apply hg3; unfold g3
    have : b * e * (2 * a + b) * b = 0 := by rw [h]; ring
    linear_combination (b ^ 2 - d ^ 2 - e ^ 2) * this
  have hb : 0 < |b| := by
    apply abs_pos.mpr; intro h; apply hg3; unfold g3; rw [h]; ring
  generalize |l 0| = A0 at *
  generalize |l 1| = A1 at *
  generalize |l 2| = A2 at *
  generalize |l 3| = A3 at *
  have hA1n : 0 ≤ A1 := by rw [eA1]; positivity
  have hA2n : 0 ≤ A2 := by rw [eA2]; positivity
  have hA3n : 0 ≤ A3 := by rw [eA3]; positivity
  have hd : (1 + ςr + pr) ^ 3 - 1 ≤ 1 := by norm_num [ςr, pr]
  have hdE : ((1 + ςr + pr) ^ 3 - 1) * Ehi ≤ Ehi := mul_le_of_le_one_left hEhi hd
  have hlow' : A0 + A1 + A2 ≤ E0 * A0 + E1 * A1 + E2 * A2 + E3 * A3 +
      ((1 + ςr + pr) ^ 3 - 1) * A3 := by nlinarith
  have hC : 0 ≤ (1 + ςr + pr) ^ 3 - 1 := by norm_num [ςr, pr]
  set C := E3 + ((1 + ςr + pr) ^ 3 - 1) + (E0 - 1) * (1 + 807 / 1000) * pr ^ 3 with hCdef
  have hK1 : (1 - E1) * A1 ≤ C * A3 := by
    have : (E0 - 1) * A0 ≤ (E0 - 1) * ((1 + 807 / 1000) * pr ^ 3 * A3) :=
      mul_le_mul_of_nonneg_left hA0 (by norm_num [E0])
    have : (E2 - 1) * A2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num [E2]) hA2n
    simp only [hCdef]; nlinarith
  have hK2 : (1 - E2) * A2 ≤ C * A3 := by
    have : (E0 - 1) * A0 ≤ (E0 - 1) * ((1 + 807 / 1000) * pr ^ 3 * A3) :=
      mul_le_mul_of_nonneg_left hA0 (by norm_num [E0])
    have : (E1 - 1) * A1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num [E1]) hA1n
    simp only [hCdef]; nlinarith
  obtain ⟨g3a, g3b⟩ := abs_g3 a b d e
  refine ⟨hg3, hsgn, ?_, ?_, ?_⟩
  · rw [eA2, eA3, abs_g2, g3b] at hK2
    have hYU := mul_nonneg (abs_nonneg (b * e * (2 * a + b)))
      (mul_nonneg (abs_nonneg b) (abs_nonneg (b ^ 2 - d ^ 2 - e ^ 2)))
    generalize |b * e * (2 * a + b)| = Y at *
    generalize |a - 2 * b| = Z at *
    generalize |b| * |b ^ 2 - d ^ 2 - e ^ 2| = U at *
    simp only [hCdef] at hK2
    norm_num [Rs, E0, E1, E2, E3, ςr, pr] at hK2
    have key : Y * Z ≤ Y * (664 / 10 ^ 6 * U) := by nlinarith
    exact le_of_mul_le_mul_left key hbe
  · rw [eA1, eA3, g3a, g1, abs_mul] at hK1
    have hbW := mul_nonneg (abs_nonneg b) (abs_nonneg (b * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)))
    generalize |b * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)| = W at *
    simp only [hCdef] at hK1
    norm_num [Rs, E0, E1, E2, E3, ςr, pr] at hK1
    have key : |b| * |c| ≤ |b| * (818 / 10 ^ 10 * W) := by nlinarith
    exact le_of_mul_le_mul_left key hb
  · rw [eA0, eA3] at hA0
    have hW := abs_nonneg (g3 a b d e)
    generalize |g3 a b d e| = W at *
    norm_num [Rs, pr] at hA0
    linarith

/-! ### `thm:hier-radius` and `rad:cor-unique` -/

/-- **`thm:hier-radius`(1)** (modèle polynomial) : une paire de zéros (`Q₁ ∣ D̃`) donne
`|λ| ≤ R⋆²(¾|g₁| + ¼R⋆²|g₂| + ½R⋆⁴|g₃|)`. -/
theorem thm_hier_radius_1 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropER lam a b c d e D) (hL : RadRoots α β) (h1 : Qprod α β 1 ∣ D) :
    |lam| ≤ Rs ^ 2 * (3 / 4 * |g1 b c| + 1 / 4 * Rs ^ 2 * |g2 a b e| +
      1 / 2 * Rs ^ 4 * |g3 a b d e|) := by
  obtain ⟨Elo, Ehi, hElo, hEhi, hEsum, -, hD0⟩ := gen_low (lvec Rs lam a b c d e) E0 E1 E2 E3
    qr ςr pr D α β (dom_of_propER hE) hL 1 h1 (by norm_num [ςr, pr])
  simp only [Finset.sum_filter, sum_range_succ, sum_range_zero] at hD0
  norm_num at hD0
  obtain ⟨eA0, eA1, eA2, eA3⟩ := lvec_abs Rs lam a b c d e (by norm_num [Rs])
  rw [eA0, eA1, eA2, eA3] at hD0 hEsum
  have hX1 := abs_nonneg (g1 b c); have hX2 := abs_nonneg (g2 a b e)
  have hX3 := abs_nonneg (g3 a b d e); have hl := abs_nonneg lam
  generalize |g1 b c| = X1 at *
  generalize |g2 a b e| = X2 at *
  generalize |g3 a b d e| = X3 at *
  generalize |lam| = l at *
  norm_num [Rs, E0, E1, E2, E3, ςr, pr] at hD0 hEsum ⊢
  linarith

/-- **`thm:hier-radius`(2)** (modèle polynomial) : deux paires (`Q₂ ∣ D̃`) donnent
`|g₁| ≤ R⋆²(¼|g₂| + (9/20)R⋆²|g₃|)` et `|λ| ≤ R⋆⁴((1/20)|g₂| + (1/11)R⋆²|g₃|)`. La déduction
linéaire finale est `hier_linear` (`K.lean`), appliquée aux constantes arrondies de l'article. -/
theorem thm_hier_radius_2 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropER lam a b c d e D) (hL : RadRoots α β) (h2 : Qprod α β 2 ∣ D) :
    |g1 b c| ≤ Rs ^ 2 * (1 / 4 * |g2 a b e| + 9 / 20 * Rs ^ 2 * |g3 a b d e|) ∧
    |lam| ≤ Rs ^ 4 * (1 / 20 * |g2 a b e| + 1 / 11 * Rs ^ 2 * |g3 a b d e|) := by
  obtain ⟨Elo, Ehi, hElo, hEhi, hEsum, hlow, hD0⟩ := gen_low (lvec Rs lam a b c d e) E0 E1 E2 E3
    qr ςr pr D α β (dom_of_propER hE) hL 2 h2 (by norm_num [ςr, pr])
  simp only [Finset.sum_filter, sum_range_succ, sum_range_zero] at hD0 hlow
  norm_num at hD0 hlow
  obtain ⟨eA0, eA1, eA2, eA3⟩ := lvec_abs Rs lam a b c d e (by norm_num [Rs])
  have hX1 := abs_nonneg (g1 b c); have hX2 := abs_nonneg (g2 a b e)
  have hX3 := abs_nonneg (g3 a b d e); have hl := abs_nonneg lam
  generalize |lvec Rs lam a b c d e 0| = A0 at *
  generalize |lvec Rs lam a b c d e 1| = A1 at *
  generalize |lvec Rs lam a b c d e 2| = A2 at *
  generalize |lvec Rs lam a b c d e 3| = A3 at *
  have h0 : 0 ≤ A0 := by rw [eA0]; positivity
  have h1 : 0 ≤ A1 := by rw [eA1]; positivity
  have h2' : 0 ≤ A2 := by rw [eA2]; positivity
  have h3 : 0 ≤ A3 := by rw [eA3]; positivity
  norm_num [ςr, pr, E0, E1, E2, E3] at hD0 hlow hEsum
  -- (H1), (H2) with the rounded constants of the article
  have H1 : A0 + A1 ≤ 1929 / 1000 * A0 + 502 / 10 ^ 4 * A1 + 496 / 10 ^ 4 * A2 +
      339 / 10 ^ 4 * A3 + ((1 + 7211 / 10 ^ 7 + 22799 / 10 ^ 5) ^ 2 - 1) * (A2 + A3) := by
    norm_num; nlinarith
  have H2 : A0 ≤ (22799 / 10 ^ 5) ^ 2 / (1 - ((1 + 7211 / 10 ^ 7 + 22799 / 10 ^ 5) ^ 2 - 1)) *
      (A2 + A3 + 1929 / 1000 * A0 + 502 / 10 ^ 4 * A1 + 496 / 10 ^ 4 * A2 + 339 / 10 ^ 4 * A3) := by
    norm_num; rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; nlinarith
  obtain ⟨hA1, hA0⟩ := hier_linear A0 A1 A2 A3 h0 h1 h2' h3 H1 H2
  subst eA0 eA1 eA2 eA3
  generalize |g1 b c| = X1 at *
  generalize |g2 a b e| = X2 at *
  generalize |g3 a b d e| = X3 at *
  generalize |lam| = l at *
  norm_num [Rs] at hA1 hA0 ⊢
  constructor <;> linarith

/-- **`rad:cor-unique`**, parties (a), (b) (modèle polynomial) : contraposées de
`thm:hier-radius`, et les seuils numériques `|λ| ≥ 2.78·10⁻⁴`, `|bc| ≥ 10⁻³` sur la boîte
(`|g₁| ≤ 1`, `|g₂| ≤ 10`, `|g₃| ≤ 5/2`, `box_g`). « Au plus un cycle » = au plus une paire
(`m ≤ 1`) ; l'hyperbolicité (zéro simple ⇒ dérivée du retour `≠ 1`) n'est pas formalisée. -/
theorem rad_cor_unique (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ) (m : ℕ)
    (hbox : Box a b c d e) (hE : PropER lam a b c d e D) (hL : RadRoots α β)
    (hm : Qprod α β m ∣ D) :
    ((Rs ^ 2 * (3 / 4 * |g1 b c| + 1 / 4 * Rs ^ 2 * |g2 a b e| + 1 / 2 * Rs ^ 4 * |g3 a b d e|)
        < |lam| ∨ 278 / 10 ^ 6 ≤ |lam|) → m = 0) ∧
    ((Rs ^ 2 * (1 / 4 * |g2 a b e| + 9 / 20 * Rs ^ 2 * |g3 a b d e|) < |b * c| ∨
        1 / 1000 ≤ |b * c|) → m ≤ 1) := by
  obtain ⟨hg1, hg2, hg3⟩ := box_g a b c d e hbox
  have hRHS1 : Rs ^ 2 * (3 / 4 * |g1 b c| + 1 / 4 * Rs ^ 2 * |g2 a b e| +
      1 / 2 * Rs ^ 4 * |g3 a b d e|) < 278 / 10 ^ 6 := by norm_num [Rs]; linarith
  have hRHS2 : Rs ^ 2 * (1 / 4 * |g2 a b e| + 9 / 20 * Rs ^ 2 * |g3 a b d e|) < 1 / 1000 := by
    norm_num [Rs]; linarith
  constructor
  · intro h
    by_contra hm0
    have h1 : Qprod α β 1 ∣ D :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (by omega))).trans hm
    have := thm_hier_radius_1 lam a b c d e D α β hE hL h1
    rcases h with h | h <;> linarith
  · intro h
    by_contra hm1
    have h2 : Qprod α β 2 ∣ D :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (by omega))).trans hm
    have := (thm_hier_radius_2 lam a b c d e D α β hE hL h2).1
    rw [g1] at this
    rcases h with h | h <;> linarith

/-- **`rad:cor-unique`(c)** (modèle polynomial) : avec `thm:hier` (`R = 1/110`) : `|bc| ≥ 4.14·10⁻⁴`
⇒ au plus une paire ; `|λ| ≥ 1.66·10⁻⁵` ⇒ aucune. -/
theorem rad_cor_unique_c (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ) (m : ℕ)
    (hbox : Box a b c d e) (hE : PropEQ lam a b c d e D) (hL : LocZeros α β)
    (hm : Qprod α β m ∣ D) :
    (414 / 10 ^ 6 ≤ |b * c| → m ≤ 1) ∧ (166 / 10 ^ 7 ≤ |lam| → m = 0) := by
  obtain ⟨hg1, hg2, hg3⟩ := box_g a b c d e hbox
  constructor
  · intro h
    by_contra hm1
    have h2 : Qprod α β 2 ∣ D :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (by omega))).trans hm
    have := (thm_hier_2 lam a b c d e D α β hE hL h2).1
    rw [g1] at this hg1
    norm_num [Quad.R] at this
    have e := abs_mul b c
    linarith
  · intro h
    by_contra hm0
    have h1 : Qprod α β 1 ∣ D :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (by omega))).trans hm
    have := thm_hier_1 lam a b c d e D α β hE hL h1
    norm_num [Quad.R] at this; linarith

end EffectiveBautin

#print axioms EffectiveBautin.Rad.F_le
#print axioms EffectiveBautin.thm_radius_1
#print axioms EffectiveBautin.rad_division
#print axioms EffectiveBautin.thm_radius_2
#print axioms EffectiveBautin.thm_radius_3
#print axioms EffectiveBautin.thm_hier_radius_1
#print axioms EffectiveBautin.thm_hier_radius_2
#print axioms EffectiveBautin.rad_cor_unique
#print axioms EffectiveBautin.rad_cor_unique_c
