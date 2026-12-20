import EffectiveBautin.K_gen

/-!
# Article K — `thm:main`, `thm:hier`, `cor:invariant` (partie paramètres), constantes de
`lem:loc`, `sec:div`, Lean 4 + Mathlib

Constantes de l'article (`sec:est`) : `R = 1/110`, `s₀ = 1/360`, `y₀ = 3/1000`, `Φ = 79/20`,
`L = Φ s₀`, `J₀ = y₀(L+Φy₀)/(1-Φy₀)`, `p = (y₀/R)²`, `δ_j = (1+πJ₀/R+p)^j - 1`. Toutes les
inégalités numériques sur ces constantes sont démontrées ici (`norm_num` avec `π < 3.1416`).

Entrées admises (hypothèses explicites, jamais `axiom`) :
* `PropEQ` : `prop:E` (domination par les générateurs, avec les constantes certifiées
  `e₀ ≤ 1.26`, `e₁ ≤ 0.13`, `e₂ ≤ 0.24`, `e₃ ≤ 0.385`) et `D(0) = sinh(2πλ)/π`, dans le modèle
  polynomial — statut « admis : certificat numérique (arithmétique rationnelle exacte) + analyse
  (EDO) ».
* `LocZeros` : les conclusions de `lem:loc` + `lem:zeros` pour les cycles : chaque unité de
  multiplicité donne une paire de zéros `α > 0 > β` de `D` avec `|α|, |β| ≤ y₀/R`,
  `|α+β| ≤ πJ₀/R`, et `Q_m ∣ D` — statut « admis : analyse (EDO, application de premier retour) ».
-/

namespace EffectiveBautin

open Polynomial Finset

/-- Żołądek's generators with `B = b` real. -/
def g1 (b c : ℝ) : ℝ := b * c
def g2 (a b e : ℝ) : ℝ := b * e * (2 * a + b) * (a - 2 * b)
def g3 (a b d e : ℝ) : ℝ := b ^ 2 * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)

/-- `l_i = α_i g_i R^{2i}`, `α = (2, -2, -2/3, -5/4)` (`g₀ = λ`). -/
noncomputable def lvec (R lam a b c d e : ℝ) : ℕ → ℝ
  | 0 => 2 * lam
  | 1 => -2 * g1 b c * R ^ 2
  | 2 => -(2 / 3) * g2 a b e * R ^ 4
  | 3 => -(5 / 4) * g3 a b d e * R ^ 6
  | _ => 0

lemma lvec_abs (R lam a b c d e : ℝ) (hR : 0 < R) :
    |lvec R lam a b c d e 0| = 2 * |lam| ∧ |lvec R lam a b c d e 1| = 2 * R ^ 2 * |g1 b c| ∧
    |lvec R lam a b c d e 2| = 2 / 3 * R ^ 4 * |g2 a b e| ∧
    |lvec R lam a b c d e 3| = 5 / 4 * R ^ 6 * |g3 a b d e| := by
  have hR' : |R| = R := abs_of_pos hR
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [lvec, abs_mul, abs_neg, abs_pow, hR'] <;> norm_num <;> ring

lemma abs_g2 (a b e : ℝ) : |g2 a b e| = |b * e * (2 * a + b)| * |a - 2 * b| := by
  rw [g2, abs_mul]

lemma abs_g3 (a b d e : ℝ) :
    |g3 a b d e| = |b| * |b * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)| ∧
    |g3 a b d e| = |b * e * (2 * a + b)| * (|b| * |b ^ 2 - d ^ 2 - e ^ 2|) := by
  constructor <;> (simp only [← abs_mul]; unfold g3; congr 1; ring)

/-- The normalisation box `eq:box`. -/
def Box (a b c d e : ℝ) : Prop := |a| ≤ 2 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧ |d| ≤ 1 / 2 ∧ |e| ≤ 1 / 2

/-- Bounds of the generators on the box (used in `rad:pass` and `rad:cor-unique`). -/
theorem box_g (a b c d e : ℝ) (h : Box a b c d e) :
    |g1 b c| ≤ 1 ∧ |g2 a b e| ≤ 10 ∧ |g3 a b d e| ≤ 5 / 2 := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  have h2ab : |2 * a + b| ≤ 5 := (abs_add_le _ _).trans (by rw [abs_mul]; norm_num; linarith)
  have ha2b : |a - 2 * b| ≤ 4 := (abs_sub _ _).trans (by rw [abs_mul]; norm_num; linarith)
  have hq : |b ^ 2 - d ^ 2 - e ^ 2| ≤ 1 := by
    have hb2 : b ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
    have hd2 : d ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg d]
    have he2 : e ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg e]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg b, sq_nonneg d, sq_nonneg e]
  refine ⟨?_, ?_, ?_⟩
  · rw [g1, abs_mul]; nlinarith [abs_nonneg b, abs_nonneg c]
  · rw [g2, abs_mul, abs_mul, abs_mul]
    have h1 : |b| * |e| ≤ 1 / 2 := by nlinarith [abs_nonneg b, abs_nonneg e]
    have h2 : |b| * |e| * |2 * a + b| ≤ 5 / 2 := by
      nlinarith [abs_nonneg b, abs_nonneg e, abs_nonneg (2 * a + b), mul_nonneg (abs_nonneg b) (abs_nonneg e)]
    nlinarith [abs_nonneg (a - 2 * b), mul_nonneg (mul_nonneg (abs_nonneg b) (abs_nonneg e)) (abs_nonneg (2 * a + b))]
  · rw [g3, abs_mul, abs_mul, abs_mul, abs_pow]
    have h1 : |b| ^ 2 * |e| ≤ 1 / 2 := by
      have : |b| ^ 2 ≤ 1 := by nlinarith [abs_nonneg b]
      nlinarith [abs_nonneg e, sq_nonneg |b|]
    have h2 : |b| ^ 2 * |e| * |2 * a + b| ≤ 5 / 2 := by
      nlinarith [abs_nonneg (2 * a + b), mul_nonneg (sq_nonneg |b|) (abs_nonneg e)]
    nlinarith [abs_nonneg (b ^ 2 - d ^ 2 - e ^ 2),
      mul_nonneg (mul_nonneg (sq_nonneg |b|) (abs_nonneg e)) (abs_nonneg (2 * a + b))]

/-! ### `cor:invariant`: normalisation of the parameters -/

/-- A rotation makes `B` real: `e^{-i arg B} B = |B|`. -/
theorem rotate_B_real (B : ℂ) : (Complex.exp (-(B.arg : ℂ) * Complex.I) * B).im = 0 := by
  have hB := Complex.norm_mul_exp_arg_mul_I B
  set θ := B.arg
  have : Complex.exp (-(θ : ℂ) * Complex.I) * B = ↑‖B‖ := by
    conv_lhs => arg 2; rw [← hB]
    rw [show Complex.exp (-(θ : ℂ) * Complex.I) * (↑‖B‖ * Complex.exp (↑θ * Complex.I)) =
      ↑‖B‖ * (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (↑θ * Complex.I)) by ring,
      ← Complex.exp_add]
    simp
  rw [this]; simp

/-- `cor:invariant`, parameter part: with `B` real and `K = max(|A|,|B|,2|C|) > 0`, the homothety
by `K` gives a normalised field; `K_box ≤ K`, and the homothety by `K_box` also gives a
normalised field. -/
theorem cor_invariant_params (A B C : ℂ) (hB : B.im = 0)
    (hK : 0 < max (max ‖A‖ ‖B‖) (2 * ‖C‖)) :
    let K := max (max ‖A‖ ‖B‖) (2 * ‖C‖)
    let Kb := max (max (max (|A.re| / 2) |A.im|) |B.re|) (max (2 * |C.re|) (2 * |C.im|))
    Box (A.re / K) (B.re / K) (A.im / K) (C.re / K) (C.im / K) ∧ Kb ≤ K ∧ 0 < Kb ∧
    Box (A.re / Kb) (B.re / Kb) (A.im / Kb) (C.re / Kb) (C.im / Kb) := by
  intro K Kb
  have hA1 : |A.re| ≤ ‖A‖ := Complex.abs_re_le_norm A
  have hA2 : |A.im| ≤ ‖A‖ := Complex.abs_im_le_norm A
  have hB1 : |B.re| = ‖B‖ := by
    rw [← Complex.re_add_im B, hB]; simp
  have hC1 : |C.re| ≤ ‖C‖ := Complex.abs_re_le_norm C
  have hC2 : |C.im| ≤ ‖C‖ := Complex.abs_im_le_norm C
  have hKA : ‖A‖ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKB : ‖B‖ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKC : 2 * ‖C‖ ≤ K := le_max_right _ _
  have hKbK : Kb ≤ K := by
    simp only [Kb]
    refine max_le (max_le (max_le ?_ ?_) ?_) (max_le ?_ ?_) <;> linarith [norm_nonneg A]
  have hKb0 : 0 < Kb := by
    by_contra h
    push Not at h
    have h1 : |A.re| / 2 ≤ 0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) h)
    have h2 : |A.im| ≤ 0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) h)
    have h3 : |B.re| ≤ 0 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
    have h4 : 2 * |C.re| ≤ 0 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h)
    have h5 : 2 * |C.im| ≤ 0 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h)
    have eA : A = 0 := Complex.ext (abs_nonpos_iff.mp (by linarith))
      (abs_nonpos_iff.mp (by linarith))
    have eB : B = 0 := Complex.ext (abs_nonpos_iff.mp h3) hB
    have eC : C = 0 := Complex.ext (abs_nonpos_iff.mp (by linarith))
      (abs_nonpos_iff.mp (by linarith))
    simp [eA, eB, eC] at hK
  have hKbA1 : |A.re| / 2 ≤ Kb := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)
  have hKbA2 : |A.im| ≤ Kb := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_left _ _)
  have hKbB : |B.re| ≤ Kb := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKbC1 : 2 * |C.re| ≤ Kb := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKbC2 : 2 * |C.im| ≤ Kb := le_trans (le_max_right _ _) (le_max_right _ _)
  have hK' : 0 < K := hK
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hKbK, hKb0, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first
    | (rw [abs_div, abs_of_pos hK', div_le_iff₀ hK']; linarith)
    | (rw [abs_div, abs_of_pos hKb0, div_le_iff₀ hKb0]; linarith)

/-! ### Constants of `sec:est`, `lem:loc`, `sec:div` -/

namespace Quad

noncomputable section

def R : ℝ := 1 / 110
def s0 : ℝ := 1 / 360
def y0 : ℝ := 3 / 1000
def Φ : ℝ := 79 / 20
def L : ℝ := Φ * s0
def J0 : ℝ := y0 * (L + Φ * y0) / (1 - Φ * y0)
/-- bound `|α|, |β| ≤ y₀/R` in the variable `s`. -/
def q : ℝ := y0 / R
def p : ℝ := q ^ 2
/-- bound `|α+β| ≤ πJ₀/R`. -/
def ς : ℝ := Real.pi * J0 / R
def δ (j : ℕ) : ℝ := (1 + ς + p) ^ j - 1

lemma q_eq : q = 33 / 100 := by norm_num [q, y0, R]
lemma p_eq : p = 1089 / 10000 := by norm_num [p, q_eq]
lemma J0_bounds : 0 ≤ J0 ∧ J0 ≤ 6929 / 10 ^ 8 := by
  constructor <;> norm_num [J0, y0, L, Φ, s0]

lemma ς_nonneg : 0 ≤ ς := by
  unfold ς; have := J0_bounds.1; have := Real.pi_pos; unfold R; positivity

lemma ς_le : ς ≤ 2395 / 100000 := by
  unfold ς
  have := Real.pi_lt_d4; have := Real.pi_pos; obtain ⟨h0, h1⟩ := J0_bounds
  rw [div_le_iff₀ (by norm_num [R])]; norm_num [R]; nlinarith

lemma δ_le (j : ℕ) : δ j ≤ (1 + 2395 / 100000 + 1089 / 10000) ^ j - 1 := by
  unfold δ; rw [p_eq]
  have := ς_le; have := ς_nonneg
  gcongr

lemma δ_nonneg (j : ℕ) : 0 ≤ δ j := by
  unfold δ; rw [p_eq]
  have := ς_nonneg
  have : 1 ≤ (1 + ς + 1089 / 10000) ^ j := one_le_pow₀ (by linarith)
  linarith

lemma δ1_le : δ 1 ≤ 1329 / 10000 := (δ_le 1).trans (by norm_num)
lemma δ2_le : δ 2 ≤ 2834 / 10000 := (δ_le 2).trans (by norm_num)
/-- `sec:div`, proof of `prop:division`: `δ₃ ≤ 0.454`. -/
lemma δ3_le : δ 3 ≤ 454 / 1000 := (δ_le 3).trans (by norm_num)

/-- `prop:division`: `κ = (e₀ - e_*)₊ p³ ≤ 0.0014` and `F ≤ 0.91` (`e_* = 0.24`). -/
lemma kappa_le : max ((126 : ℝ) / 100 - 24 / 100) 0 * p ^ 3 ≤ 14 / 10000 := by
  rw [p_eq]; norm_num

lemma F_le : (24 / 100 * δ 3 + 385 / 1000 + max ((126 : ℝ) / 100 - 24 / 100) 0 * p ^ 3) /
    (1 - δ 3 - max ((126 : ℝ) / 100 - 24 / 100) 0 * p ^ 3) ≤ 91 / 100 ∧
    0 < 1 - δ 3 - max ((126 : ℝ) / 100 - 24 / 100) 0 * p ^ 3 := by
  have h3 := δ3_le; have h0 := δ_nonneg 3
  rw [p_eq]
  have hm : max ((126 : ℝ) / 100 - 24 / 100) 0 = 102 / 100 := by norm_num
  rw [hm]
  have hd : 0 < 1 - δ 3 - 102 / 100 * (1089 / 10000 : ℝ) ^ 3 := by norm_num; linarith
  refine ⟨?_, hd⟩
  rw [div_le_iff₀ hd]; norm_num; linarith

/-- `lem:loc`, numerical part: `s₀ + πJ₀ < y₀`, `Φy₀ < 1`, `L = Φ s₀`. -/
lemma loc_numeric : s0 + Real.pi * J0 < y0 ∧ Φ * y0 < 1 := by
  have := Real.pi_lt_d4; have := Real.pi_pos; obtain ⟨h0, h1⟩ := J0_bounds
  constructor
  · norm_num [s0, y0]; nlinarith
  · norm_num [Φ, y0]

/-- Proof of `thm:main`(2), numerical part: `ω = (L+ΦR)/(1-ΦR)`, `(π/2)ω ≤ 0.0765`,
`1/(1-0.0765) < 120/110`, and `e^{(π/2)ω} ≤ 1/(1-0.0765)`. -/
lemma sep_numeric :
    Real.pi / 2 * ((L + Φ * R) / (1 - Φ * R)) ≤ 765 / 10000 ∧
    (1 : ℝ) / (1 - 765 / 10000) < 120 / 110 ∧
    Real.exp (Real.pi / 2 * ((L + Φ * R) / (1 - Φ * R))) ≤ 1 / (1 - 765 / 10000) := by
  have hpi := Real.pi_lt_d4
  have h1 : Real.pi / 2 * ((L + Φ * R) / (1 - Φ * R)) ≤ 765 / 10000 := by
    norm_num [L, Φ, R, s0]; nlinarith
  refine ⟨h1, by norm_num, ?_⟩
  set x := Real.pi / 2 * ((L + Φ * R) / (1 - Φ * R))
  have hx := Real.add_one_le_exp (-x)
  have hex := Real.exp_pos x
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

end

end Quad

open Quad

/-! ### Admitted analytic input -/

/-- `prop:E` (+ `D(0) = sinh(2πλ)/π`), polynomial model — **admis : certificat numérique
(arithmétique rationnelle exacte, `sec:computer`) et analyse (EDO)**. -/
def PropEQ (lam a b c d e : ℝ) (D : ℝ[X]) : Prop :=
  (∃ E : ℝ[X], D = lead 2 3 (lvec R lam a b c d e) + E ∧
    nrm E ≤ 126 / 100 * |lvec R lam a b c d e 0| + 13 / 100 * |lvec R lam a b c d e 1| +
      24 / 100 * |lvec R lam a b c d e 2| + 385 / 1000 * |lvec R lam a b c d e 3|) ∧
  D.eval 0 = Real.sinh (2 * Real.pi * lam) / Real.pi

/-- `lem:loc` + `lem:zeros`: the units of multiplicity of the cycles meeting `|z| ≤ 1/360` give pairs
of zeros `α_k > 0 > β_k` of `D = D_λ(R ·)` with `|α_k|, |β_k| ≤ y₀/R`, `|α_k+β_k| ≤ πJ₀/R`
— **admis : analyse (EDO)**. -/
def LocZeros (α β : ℕ → ℝ) : Prop :=
  (∀ i, 0 < α i) ∧ (∀ i, β i < 0) ∧ (∀ i, |α i| ≤ q) ∧ (∀ i, |β i| ≤ q) ∧
  (∀ i, |α i + β i| ≤ ς)

lemma pairs_of_loc {α β : ℕ → ℝ} (h : LocZeros α β) : Pairs α β q ς p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun i => ?_⟩
  rw [abs_mul, p, sq]
  exact mul_le_mul (h3 i) (h4 i) (abs_nonneg _) ((abs_nonneg _).trans (h3 i))

lemma dom_of_propE {lam a b c d e : ℝ} {D : ℝ[X]} (h : PropEQ lam a b c d e D) :
    Dom (lvec R lam a b c d e) (126 / 100) (13 / 100) (24 / 100) (385 / 1000) D :=
  ⟨h.1, by rw [h.2]; exact two_abs_le_sinh lam⟩

/-! ### `thm:main` -/

/-- **`thm:main`(1)** (modèle polynomial, entrées analytiques admises). Énoncé de l'article : les
cycles limites rencontrant `|z| ≤ 1/360` ont une multiplicité totale `≤ 3`. Ici : si `m` unités de
multiplicité donnent `m` paires de zéros (`LocZeros`, `Q_m ∣ D`) de la fonction de déplacement
`D ≢ 0` vérifiant `prop:E`, alors `m ≤ 3`. -/
theorem thm_main_1 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ) (m : ℕ)
    (hE : PropEQ lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0) (hm : Qprod α β m ∣ D) :
    m ≤ 3 := by
  obtain ⟨hF, hden⟩ := F_le
  exact gen_count3 _ _ _ _ _ (24 / 100) q ς p (91 / 100) D α β (dom_of_propE hE) (pairs_of_loc hL)
    (by rw [q_eq]; norm_num) hDne m hm (by norm_num) le_rfl (by norm_num) (by norm_num) hden hF
    (by norm_num)

/-- `prop:division` (modèle polynomial) : `A₃ > 0`, `‖G - l₃‖₁ ≤ 0.91 A₃`, `G` sans zéro dans
le disque unité fermé (réel et complexe), signe de `G(0)`, `A₀ ≤ (1+F)p³A₃` avec `F = 0.91`. -/
theorem prop_division (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropEQ lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0) (h3 : Qprod α β 3 ∣ D) :
    ∃ G : ℝ[X], D = Qprod α β 3 * G ∧ 0 < |lvec R lam a b c d e 3| ∧
      (∀ x : ℝ, |x| ≤ 1 → G.eval x ≠ 0) ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z G ≠ 0) ∧
      0 < lvec R lam a b c d e 3 * G.eval 0 ∧
      |lvec R lam a b c d e 0| ≤ (1 + 91 / 100) * p ^ 3 * |lvec R lam a b c d e 3| := by
  obtain ⟨hF, hden⟩ := F_le
  exact gen_div3 _ _ _ _ _ (24 / 100) q ς p (91 / 100) D α β (dom_of_propE hE) (pairs_of_loc hL)
    hDne h3 (by norm_num) le_rfl (by norm_num) (by norm_num) hden hF (by norm_num)

lemma Qprod_eval_ne (α β : ℕ → ℝ) (n : ℕ) (s : ℝ) (h : ∀ i < n, s ≠ α i ∧ s ≠ β i) :
    (Qprod α β n).eval s ≠ 0 := by
  rw [Qprod, eval_prod, prod_ne_zero_iff]
  intro i hi
  have := h i (mem_range.mp hi)
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  exact mul_ne_zero (sub_ne_zero.mpr this.1) (sub_ne_zero.mpr this.2)

/-- **`thm:main`(2)** (modèle polynomial). Énoncé : si la multiplicité totale vaut trois, toute
autre orbite périodique évite `|z| ≤ 1/120`. Ici : sous les hypothèses de `thm_main_1` avec trois
paires, `D` n'a pas d'autre zéro réel `s₁`, `|s₁| ≤ 1`, que les `α_k, β_k`. Le passage
« orbite rencontrant `|z| ≤ 1/120` ⇒ zéro `s₁` de `D` avec `|s₁| ≤ 1` » est l'argument géométrique
de la preuve (admis), dont la partie numérique est `Quad.sep_numeric`. -/
theorem thm_main_2 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropEQ lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0) (h3 : Qprod α β 3 ∣ D)
    (s₁ : ℝ) (hs : |s₁| ≤ 1) (hD : D.eval s₁ = 0) (hnew : ∀ i < 3, s₁ ≠ α i ∧ s₁ ≠ β i) :
    False := by
  obtain ⟨G, hG, -, hreal, -⟩ := prop_division lam a b c d e D α β hE hL hDne h3
  exact separation α β 3 D G hG hreal s₁ hs hD (Qprod_eval_ne α β 3 s₁ hnew)

/-- **`thm:main`(3)** (modèle polynomial). Énoncé : `g₃ ≠ 0`, `λg₃ > 0`,
`|a-2b| ≤ |b||b²-d²-e²|/5800`, `|c| ≤ |be(2a+b)(b²-d²-e²)|/(2.4·10⁸)`, `|λ| ≤ 10⁻¹⁵|g₃|`. -/
theorem thm_main_3 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropEQ lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0) (h3 : Qprod α β 3 ∣ D) :
    g3 a b d e ≠ 0 ∧ 0 < lam * g3 a b d e ∧
    |a - 2 * b| ≤ |b| * |b ^ 2 - d ^ 2 - e ^ 2| / 5800 ∧
    |c| ≤ |b * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)| / (24 * 10 ^ 7) ∧
    |lam| ≤ |g3 a b d e| / 10 ^ 15 := by
  obtain ⟨G, hG, hpos, -, -, hsign, hA0⟩ := prop_division lam a b c d e D α β hE hL hDne h3
  set l := lvec R lam a b c d e with hl
  have hl0 : l 0 = 2 * lam := rfl
  have hl1 : l 1 = -2 * g1 b c * R ^ 2 := rfl
  have hl2 : l 2 = -(2 / 3) * g2 a b e * R ^ 4 := rfl
  have hl3 : l 3 = -(5 / 4) * g3 a b d e * R ^ 6 := rfl
  have hg3 : g3 a b d e ≠ 0 := by
    intro h; rw [hl3, h] at hpos; simp at hpos
  -- sign
  have hsgn : 0 < lam * g3 a b d e := by
    have hQ0 : (Qprod α β 3).eval 0 < 0 := by
      rw [Qprod_eval_zero_eq]
      simp only [prod_range_succ, prod_range_zero, one_mul]
      have h0 := mul_neg_of_pos_of_neg (hL.1 0) (hL.2.1 0)
      have h1 := mul_neg_of_pos_of_neg (hL.1 1) (hL.2.1 1)
      have h2 := mul_neg_of_pos_of_neg (hL.1 2) (hL.2.1 2)
      nlinarith [mul_pos_of_neg_of_neg h0 h1]
    have hD0 : D.eval 0 = (Qprod α β 3).eval 0 * G.eval 0 := by rw [hG, eval_mul]
    have h1 : l 3 * D.eval 0 < 0 := by
      rw [hD0]; nlinarith
    rw [hE.2, hl3] at h1
    have h2 : 0 < g3 a b d e * Real.sinh (2 * Real.pi * lam) := by
      have hR : (0:ℝ) < R ^ 6 := by norm_num [R]
      have hpi := Real.pi_pos
      have : -(5 / 4) * g3 a b d e * R ^ 6 * (Real.sinh (2 * Real.pi * lam) / Real.pi) =
          -(5 / 4) * R ^ 6 / Real.pi * (g3 a b d e * Real.sinh (2 * Real.pi * lam)) := by
        field_simp
      rw [this] at h1
      have hc : -(5 / 4) * R ^ 6 / Real.pi < 0 := by
        apply div_neg_of_neg_of_pos _ hpi; nlinarith
      nlinarith
    have := sinh_mul_pos_iff (2 * Real.pi * lam) (g3 a b d e) h2
    have hpi := Real.pi_pos
    nlinarith [this]
  -- low part with three pairs
  obtain ⟨Elo, Ehi, hElo, hEhi, hEsum, hlow, -⟩ := gen_low l (126 / 100) (13 / 100) (24 / 100)
    (385 / 1000) q ς p D α β (dom_of_propE hE) (pairs_of_loc hL) 3 h3
    (by have := δ3_le; unfold δ at this; linarith)
  simp only [Finset.sum_filter, sum_range_succ, sum_range_zero] at hlow
  norm_num at hlow
  have hd3 := δ3_le; have hd0 := δ_nonneg 3
  unfold δ at hd3 hd0
  have hp3 : p ^ 3 = (1089 / 10000) ^ 3 := by rw [p_eq]
  rw [hp3] at hA0
  obtain ⟨eA0, eA1, eA2, eA3⟩ := lvec_abs R lam a b c d e (by norm_num [R])
  have hbe : 0 < |b * e * (2 * a + b)| := by
    apply abs_pos.mpr; intro h; apply hg3; unfold g3
    have : b * e * (2 * a + b) * b = 0 := by rw [h]; ring
    linear_combination (b ^ 2 - d ^ 2 - e ^ 2) * this
  have hb : 0 < |b| := by
    apply abs_pos.mpr; intro h; apply hg3; unfold g3; rw [h]; ring
  generalize (1 + ς + p) ^ 3 - 1 = d3 at hlow hd3 hd0
  generalize |l 0| = A0 at *
  generalize |l 1| = A1 at *
  generalize |l 2| = A2 at *
  generalize |l 3| = A3 at *
  have hA1n : 0 ≤ A1 := by rw [eA1]; positivity
  have hA2n : 0 ≤ A2 := by rw [eA2]; positivity
  have hA3n : 0 ≤ A3 := by rw [eA3]; positivity
  have hdE : d3 * Ehi ≤ Ehi := mul_le_of_le_one_left hEhi (by linarith)
  have hdA : d3 * A3 ≤ 454 / 1000 * A3 := mul_le_mul_of_nonneg_right hd3 hA3n
  have hlow' : A0 + A1 + A2 ≤ 126 / 100 * A0 + 13 / 100 * A1 + 24 / 100 * A2 +
      385 / 1000 * A3 + 454 / 1000 * A3 := by nlinarith
  have hK1 : 87 / 100 * A1 ≤ 8397 / 10000 * A3 := by norm_num at hA0; nlinarith
  have hK2 : 76 / 100 * A2 ≤ 8397 / 10000 * A3 := by norm_num at hA0; nlinarith
  obtain ⟨g3a, g3b⟩ := abs_g3 a b d e
  refine ⟨hg3, hsgn, ?_, ?_, ?_⟩
  · -- `|a - 2b|`
    rw [eA2, eA3, abs_g2, g3b] at hK2
    have hYU := mul_nonneg (abs_nonneg (b * e * (2 * a + b)))
      (mul_nonneg (abs_nonneg b) (abs_nonneg (b ^ 2 - d ^ 2 - e ^ 2)))
    generalize |b * e * (2 * a + b)| = Y at *
    generalize |a - 2 * b| = Z at *
    generalize |b| * |b ^ 2 - d ^ 2 - e ^ 2| = U at *
    norm_num [R] at hK2
    have key : Y * Z ≤ Y * (U / 5800) := by nlinarith
    exact le_of_mul_le_mul_left key hbe
  · -- `|c|`
    rw [eA1, eA3, g3a, g1, abs_mul] at hK1
    have hbW := mul_nonneg (abs_nonneg b) (abs_nonneg (b * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)))
    generalize |b * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)| = W at *
    norm_num [R] at hK1
    have key : |b| * |c| ≤ |b| * (W / (24 * 10 ^ 7)) := by nlinarith
    exact le_of_mul_le_mul_left key hb
  · -- `|λ|`
    rw [eA0, eA3] at hA0
    have hW := abs_nonneg (g3 a b d e)
    generalize |g3 a b d e| = W at *
    norm_num [R] at hA0
    linarith

/-! ### `thm:hier` -/

/-- **`thm:hier`(1)** (modèle polynomial). Énoncé : si un cycle limite rencontre `|z| ≤ 1/360`,
`|λ| ≤ (R²/5)(|g₁| + R²|g₂| + R⁴|g₃|)`. Ici : une paire de zéros (`Q₁ ∣ D`). -/
theorem thm_hier_1 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropEQ lam a b c d e D) (hL : LocZeros α β) (h1 : Qprod α β 1 ∣ D) :
    |lam| ≤ R ^ 2 / 5 * (|g1 b c| + R ^ 2 * |g2 a b e| + R ^ 4 * |g3 a b d e|) := by
  obtain ⟨Elo, Ehi, hElo, hEhi, hEsum, -, hD0⟩ := gen_low (lvec R lam a b c d e) (126 / 100)
    (13 / 100) (24 / 100) (385 / 1000) q ς p D α β (dom_of_propE hE) (pairs_of_loc hL) 1 h1
    (by have := δ1_le; unfold δ at this; linarith)
  simp only [Finset.sum_filter, sum_range_succ, sum_range_zero] at hD0
  norm_num at hD0
  have hd1 := δ1_le; unfold δ at hd1
  rw [p_eq] at hD0 hd1
  obtain ⟨eA0, eA1, eA2, eA3⟩ := lvec_abs R lam a b c d e (by norm_num [R])
  rw [eA0, eA1, eA2, eA3] at hD0 hEsum
  have hX1 := abs_nonneg (g1 b c); have hX2 := abs_nonneg (g2 a b e)
  have hX3 := abs_nonneg (g3 a b d e); have hl := abs_nonneg lam
  generalize |g1 b c| = X1 at *
  generalize |g2 a b e| = X2 at *
  generalize |g3 a b d e| = X3 at *
  generalize |lam| = l at *
  simp only [pow_one] at hd1
  generalize 1 + ς + 1089 / 10000 - 1 = d1 at hd1 hD0
  have hm : (1 - 1329 / 10000) * (2 * l) ≤ (1 - d1) * (2 * l) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  norm_num [R] at hD0 hEsum hm ⊢
  linarith

/-- **`thm:hier`(2)** (modèle polynomial). Énoncé : si la multiplicité totale est `≥ 2`,
`|g₁| ≤ (R²/2)(|g₂| + R²|g₃|)` et `|λ| ≤ (R⁴/50)(|g₂| + R²|g₃|)`. Ici : deux paires (`Q₂ ∣ D`). -/
theorem thm_hier_2 (lam a b c d e : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hE : PropEQ lam a b c d e D) (hL : LocZeros α β) (h2 : Qprod α β 2 ∣ D) :
    |g1 b c| ≤ R ^ 2 / 2 * (|g2 a b e| + R ^ 2 * |g3 a b d e|) ∧
    |lam| ≤ R ^ 4 / 50 * (|g2 a b e| + R ^ 2 * |g3 a b d e|) := by
  obtain ⟨Elo, Ehi, hElo, hEhi, hEsum, hlow, hD0⟩ := gen_low (lvec R lam a b c d e) (126 / 100)
    (13 / 100) (24 / 100) (385 / 1000) q ς p D α β (dom_of_propE hE) (pairs_of_loc hL) 2 h2
    (by have := δ2_le; unfold δ at this; linarith)
  simp only [Finset.sum_filter, sum_range_succ, sum_range_zero] at hD0 hlow
  norm_num at hD0 hlow
  have hd2 := δ2_le; have hd0 := δ_nonneg 2; unfold δ at hd2 hd0
  rw [p_eq] at hD0 hd2 hd0 hlow
  obtain ⟨eA0, eA1, eA2, eA3⟩ := lvec_abs R lam a b c d e (by norm_num [R])
  have hX1 := abs_nonneg (g1 b c); have hX2 := abs_nonneg (g2 a b e)
  have hX3 := abs_nonneg (g3 a b d e); have hl := abs_nonneg lam
  generalize (1 + ς + 1089 / 10000) ^ 2 - 1 = d2 at *
  generalize |lvec R lam a b c d e 0| = A0 at *
  generalize |lvec R lam a b c d e 1| = A1 at *
  generalize |lvec R lam a b c d e 2| = A2 at *
  generalize |lvec R lam a b c d e 3| = A3 at *
  have h0 : 0 ≤ A0 := by rw [eA0]; positivity
  have h1 : 0 ≤ A1 := by rw [eA1]; positivity
  have h2' : 0 ≤ A2 := by rw [eA2]; positivity
  have h3 : 0 ≤ A3 := by rw [eA3]; positivity
  have H1 : A0 + A1 ≤ 126 / 100 * A0 + 13 / 100 * A1 + 24 / 100 * A2 + 385 / 1000 * A3 +
      2834 / 10000 * (A2 + A3) := by
    have : d2 * (A2 + A3 + Ehi) ≤ 2834 / 10000 * (A2 + A3) + Ehi := by nlinarith
    linarith
  have H2 : (1 - 2834 / 10000) * A0 ≤ (1089 / 10000) ^ 2 * (A2 + A3 + 126 / 100 * A0 +
      13 / 100 * A1 + 24 / 100 * A2 + 385 / 1000 * A3) := by
    have : (1 - 2834 / 10000) * A0 ≤ (1 - d2) * A0 := by nlinarith
    linarith
  have hA1 : A1 ≤ 6082 / 10000 * A2 + 7757 / 10000 * A3 := by nlinarith
  have hA0 : A0 ≤ 22293 / 1000000 * A2 + 25112 / 1000000 * A3 := by nlinarith
  subst eA0 eA1 eA2 eA3
  generalize |g1 b c| = X1 at *
  generalize |g2 a b e| = X2 at *
  generalize |g3 a b d e| = X3 at *
  generalize |lam| = l at *
  norm_num [R] at hA1 hA0 ⊢
  constructor <;> linarith

end EffectiveBautin

#print axioms EffectiveBautin.box_g
#print axioms EffectiveBautin.cor_invariant_params
#print axioms EffectiveBautin.rotate_B_real
#print axioms EffectiveBautin.Quad.F_le
#print axioms EffectiveBautin.Quad.loc_numeric
#print axioms EffectiveBautin.Quad.sep_numeric
#print axioms EffectiveBautin.thm_main_1
#print axioms EffectiveBautin.prop_division
#print axioms EffectiveBautin.thm_main_2
#print axioms EffectiveBautin.thm_main_3
#print axioms EffectiveBautin.thm_hier_1
#print axioms EffectiveBautin.thm_hier_2
