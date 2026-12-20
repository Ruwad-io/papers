import EffectiveBautin.K_series
import EffectiveBautin.K_radius
import EffectiveBautin.K_cubic

/-!
# Article K — théorèmes principaux pour la fonction de déplacement **analytique** (séries)

Ce fichier remplace le « modèle polynomial » des fichiers `K_main`, `K_radius`, `K_cubic` par
des séries `D : PowerSeries ℝ` de norme `ℓ¹` finie sur le disque unité fermé (ce que donne
l'analyticité sur `|s| < R'/R`, resp. `|s| < 1.02`, `|τ| < (R'/R)²`, dans `prop:E`, `rad:E`,
`cub:prop:E`). Les zéros comptés avec multiplicité sont exprimés par `D = Q_m H`, `H ∈ ℓ¹`
(« les racines de `Q_m` sont des zéros de `D` d'ordre au moins égal », `lem:pairs`) ; pour des zéros
simples cette factorisation est *démontrée* (`Ser.factor_of_pairs`, `Ser.factor_of_roots`).

* Avec exactement les constantes de l'article (passage à la limite) : `prop_division_ser`,
  `thm_main_1_ser`, `thm_main_2_ser`, `rad_division_ser`, `thm_radius_1_ser`, `thm_radius_2_ser`,
  `cub_division_ser`, `thm_cubic_ser`, `cub_cor_five_ser`.
* Avec une marge stricte sur les `e_i` (les valeurs calculées dans la preuve de `prop:E` :
  `e₀ = 1.2502…`, `e₁ = 0.1289…`, `e₂ = 0.2350…`, `e₃ = 0.3840…`, majorées par
  `1.2503, 0.129, 0.2351, 0.3841`, strictement sous les valeurs publiées) : `thm_main_3_ser`,
  `thm_hier_1_ser`, `thm_hier_2_ser` (transfert exact vers le modèle polynomial).
-/

namespace EffectiveBautin

open Polynomial Finset Ser

local notation "PS" => PowerSeries ℝ

/-- Domination by the generators for a series (`prop:E`, `rad:E`), constants `e₀..e₃`. -/
structure DomS (l : ℕ → ℝ) (e0 e1 e2 e3 : ℝ) (D : PS) : Prop where
  ex : SB (D - (lead 2 3 l : PS)) (e0 * |l 0| + e1 * |l 1| + e2 * |l 2| + e3 * |l 3|)
  h0 : |l 0| ≤ |PowerSeries.coeff 0 D|

lemma DomS.ex' {l : ℕ → ℝ} {e0 e1 e2 e3 : ℝ} {D : PS} (h : DomS l e0 e1 e2 e3 D) :
    SB (D - (lead 2 (2 + 1) l : PS)) (∑ i ∈ range (2 + 2),
      (fun i => if i = 0 then e0 else if i = 1 then e1 else if i = 2 then e2 else e3) i * |l i|) := by
  have := h.ex
  rw [show 2 + 2 = 4 from rfl, sum4]; simpa using this

/-- Generic division with three pairs, series (`prop:division`, `rad:division`). -/
theorem ser_gen_div3 (l : ℕ → ℝ) (e0 e1 e2 e3 es q ς p F : ℝ) (D G : PS) (α β : ℕ → ℝ)
    (hdom : DomS l e0 e1 e2 e3 D) (hP : Pairs α β q ς p) (hDne : D ≠ 0)
    (hDG : D = (Qprod α β 3 : PS) * G) (hG : L1 G) (he1 : e1 ≤ es) (he2 : e2 ≤ es)
    (hes0 : 0 ≤ es) (hes1 : es < 1)
    (hden : 0 < 1 - ((1 + ς + p) ^ 3 - 1) - max (e0 - es) 0 * p ^ 3)
    (hF : (es * ((1 + ς + p) ^ 3 - 1) + e3 + max (e0 - es) 0 * p ^ 3) /
      (1 - ((1 + ς + p) ^ 3 - 1) - max (e0 - es) 0 * p ^ 3) ≤ F) (hF1 : F < 1) :
    0 < |l 3| ∧ (∀ M, ∑ j ∈ range M, |vco G (l 3) j| ≤ F * |l 3|) ∧
      0 < l 3 * PowerSeries.coeff 0 G ∧ |l 0| ≤ (1 + F) * p ^ 3 * |l 3| := by
  have hp0 : 0 ≤ p := (abs_nonneg _).trans (hP.prod 0)
  exact ser_division_zero_free 2 2 (by norm_num) l _ es ((1 + ς + p) ^ 3 - 1) p D G
    (Qprod α β 3) hdom.ex'
    (fun i hi hi2 => by
      interval_cases i
      · simpa using he1
      · simpa using he2) hes0 hes1
    (Qprod_sub_bound α β ς p hP.sum hP.prod 3) (fun j hj => Qprod_sub_coeff α β 3 j hj)
    (Qprod_eval_zero α β p hP.prod 3) hp0 hDG hG hdom.h0 hDne (by simpa using hden) F
    (by simpa using hF) hF1

/-- From `Q_m H`, `m ≥ j`, extract `Q_j G` with `G ∈ ℓ¹`. -/
lemma Qprod_split (α β : ℕ → ℝ) (j m : ℕ) (hjm : j ≤ m) (D H : PS) (hH : L1 H)
    (hm : D = (Qprod α β m : PS) * H) : ∃ G, L1 G ∧ D = (Qprod α β j : PS) * G := by
  refine ⟨((∏ i ∈ Ico j m, ((X - C (α i)) * (X - C (β i))) : ℝ[X]) : PS) * H,
    L1_poly_mul _ H hH, ?_⟩
  rw [hm, ← mul_assoc, ← Polynomial.coe_mul, Qprod, Qprod, Finset.prod_range_mul_prod_Ico _ hjm]

/-- Generic count, series (`thm:main`(1), `thm:radius`(1)). -/
theorem ser_gen_count3 (l : ℕ → ℝ) (e0 e1 e2 e3 es q ς p F : ℝ) (D H : PS) (α β : ℕ → ℝ)
    (hdom : DomS l e0 e1 e2 e3 D) (hP : Pairs α β q ς p) (hq : q ≤ 1) (hDne : D ≠ 0)
    (m : ℕ) (hm : D = (Qprod α β m : PS) * H) (hH : L1 H) (he1 : e1 ≤ es) (he2 : e2 ≤ es)
    (hes0 : 0 ≤ es) (hes1 : es < 1)
    (hden : 0 < 1 - ((1 + ς + p) ^ 3 - 1) - max (e0 - es) 0 * p ^ 3)
    (hF : (es * ((1 + ς + p) ^ 3 - 1) + e3 + max (e0 - es) 0 * p ^ 3) /
      (1 - ((1 + ς + p) ^ 3 - 1) - max (e0 - es) 0 * p ^ 3) ≤ F) (hF1 : F < 1) : m ≤ 3 := by
  by_contra h
  obtain ⟨G, hG, hDG⟩ := Qprod_split α β 3 m (by omega) D H hH hm
  obtain ⟨hpos, hV, -⟩ := ser_gen_div3 l e0 e1 e2 e3 es q ς p F D G α β hdom hP hDne hDG hG he1
    he2 hes0 hes1 hden hF hF1
  exact h (ser_count α β 3 m D G H (l 3) F hpos hF1 hDG hV (fun i => (hP.qa i).trans hq) hH hm)

/-- Generic separation, series (`thm:main`(2), `thm:radius`(2)): a zero `s₁` (`Σ D_j s₁^j = 0`)
with `|s₁| ≤ 1` which is not a root of `Q₃` is impossible. -/
theorem ser_gen_sep (α β : ℕ → ℝ) (D G : PS) (hDG : D = (Qprod α β 3 : PS) * G) (hG : L1 G)
    (c F : ℝ) (hc : 0 < |c|) (hF : F < 1) (hV : ∀ M, ∑ j ∈ range M, |vco G c j| ≤ F * |c|)
    (s₁ : ℝ) (hs : |s₁| ≤ 1) (hD : HasSum (fun j => PowerSeries.coeff j D * s₁ ^ j) 0)
    (hnew : ∀ i < 3, s₁ ≠ α i ∧ s₁ ≠ β i) : False := by
  have h1 := hasSum_polymul (Qprod α β 3) G hG s₁ hs
  rw [← hDG] at h1
  have h2 := hD.unique h1
  have h3 := (ser_eval_ne (𝕜 := ℝ) G c F hc hF hV s₁ hs).2
  simp only [RCLike.ofReal_real_eq_id, id] at h3
  rcases mul_eq_zero.mp h2.symm with h | h
  · exact Qprod_eval_ne α β 3 s₁ hnew h
  · exact h3 h

/-! ### `thm:main` -/

open Quad

/-- `prop:E` for the displacement series `D = D_λ(R·)` (published constants
`1.26, 0.13, 0.24, 0.385`) and `D(0) = sinh(2πλ)/π` — **admis : certificat numérique + analyse**. -/
def PropES (lam a b c d e : ℝ) (D : PS) : Prop :=
  SB (D - (lead 2 3 (lvec R lam a b c d e) : PS))
    (126 / 100 * |lvec R lam a b c d e 0| + 13 / 100 * |lvec R lam a b c d e 1| +
      24 / 100 * |lvec R lam a b c d e 2| + 385 / 1000 * |lvec R lam a b c d e 3|) ∧
  PowerSeries.coeff 0 D = Real.sinh (2 * Real.pi * lam) / Real.pi

lemma domS_of_propES {lam a b c d e : ℝ} {D : PS} (h : PropES lam a b c d e D) :
    DomS (lvec R lam a b c d e) (126 / 100) (13 / 100) (24 / 100) (385 / 1000) D :=
  ⟨h.1, by rw [h.2]; exact two_abs_le_sinh lam⟩

/-- **`prop:division`** for the analytic displacement function: `D = Q₃ G` (`G ∈ ℓ¹`) ⇒ `A₃ > 0`,
`‖G - l₃‖₁ ≤ 0.91 A₃`, `G` has no zero in the closed unit disc (real and complex values of the
series), `sign G(0) = sign l₃`, `A₀ ≤ 1.91 p³ A₃`. -/
theorem prop_division_ser (lam a b c d e : ℝ) (D G : PS) (α β : ℕ → ℝ)
    (hE : PropES lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0)
    (hDG : D = (Qprod α β 3 : PS) * G) (hG : L1 G) :
    0 < |lvec R lam a b c d e 3| ∧
    (∀ M, ∑ j ∈ range M, |vco G (lvec R lam a b c d e 3) j| ≤
      91 / 100 * |lvec R lam a b c d e 3|) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' j, ((PowerSeries.coeff j G : ℝ) : ℂ) * z ^ j ≠ 0) ∧
    (∀ x : ℝ, |x| ≤ 1 → sval G x ≠ 0) ∧
    0 < lvec R lam a b c d e 3 * PowerSeries.coeff 0 G ∧
    |lvec R lam a b c d e 0| ≤ (1 + 91 / 100) * p ^ 3 * |lvec R lam a b c d e 3| := by
  obtain ⟨hF, hden⟩ := Quad.F_le
  obtain ⟨hpos, hV, hsg, hA0⟩ := ser_gen_div3 _ _ _ _ _ (24 / 100) q ς p (91 / 100) D G α β
    (domS_of_propES hE) (pairs_of_loc hL) hDne hDG hG (by norm_num) le_rfl (by norm_num)
    (by norm_num) hden hF (by norm_num)
  refine ⟨hpos, hV, fun z hz => (ser_eval_ne G _ _ hpos (by norm_num) hV z hz).2,
    fun x hx => ?_, hsg, hA0⟩
  have := (ser_eval_ne (𝕜 := ℝ) G _ _ hpos (by norm_num) hV x (by simpa using hx)).2
  simpa [sval] using this

/-- **`thm:main`(1)** for the analytic displacement function: if `m` units of multiplicity give
`m` pairs of zeros (`D = Q_m H`, `H ∈ ℓ¹`), then `m ≤ 3`. -/
theorem thm_main_1_ser (lam a b c d e : ℝ) (D H : PS) (α β : ℕ → ℝ) (m : ℕ)
    (hE : PropES lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0)
    (hm : D = (Qprod α β m : PS) * H) (hH : L1 H) : m ≤ 3 := by
  obtain ⟨hF, hden⟩ := Quad.F_le
  exact ser_gen_count3 _ _ _ _ _ (24 / 100) q ς p (91 / 100) D H α β (domS_of_propES hE)
    (pairs_of_loc hL) (by rw [q_eq]; norm_num) hDne m hm hH (by norm_num) le_rfl (by norm_num)
    (by norm_num) hden hF (by norm_num)

/-- **`thm:main`(2)** for the analytic displacement function: with three pairs, `D` has no other
zero `s₁` (value of the series), `|s₁| ≤ 1`. -/
theorem thm_main_2_ser (lam a b c d e : ℝ) (D G : PS) (α β : ℕ → ℝ)
    (hE : PropES lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0)
    (hDG : D = (Qprod α β 3 : PS) * G) (hG : L1 G)
    (s₁ : ℝ) (hs : |s₁| ≤ 1) (hD : HasSum (fun j => PowerSeries.coeff j D * s₁ ^ j) 0)
    (hnew : ∀ i < 3, s₁ ≠ α i ∧ s₁ ≠ β i) : False := by
  obtain ⟨hpos, hV, -⟩ := prop_division_ser lam a b c d e D G α β hE hL hDne hDG hG
  exact ser_gen_sep α β D G hDG hG _ (91 / 100) hpos (by norm_num) hV s₁ hs hD hnew

/-- `prop:E` with the values computed in its proof (`e₀ = 1.2502…, e₁ = 0.1289…, e₂ = 0.2350…,
e₃ = 0.3840…`), bounded by `1.2503, 0.129, 0.2351, 0.3841` — **admis : certificat numérique**. -/
def PropEScert (lam a b c d e : ℝ) (D : PS) : Prop :=
  SB (D - (lead 2 3 (lvec R lam a b c d e) : PS))
    (12503 / 10000 * |lvec R lam a b c d e 0| + 129 / 1000 * |lvec R lam a b c d e 1| +
      2351 / 10000 * |lvec R lam a b c d e 2| + 3841 / 10000 * |lvec R lam a b c d e 3|) ∧
  PowerSeries.coeff 0 D = Real.sinh (2 * Real.pi * lam) / Real.pi

lemma PropEScert.propES {lam a b c d e : ℝ} {D : PS} (h : PropEScert lam a b c d e D) :
    PropES lam a b c d e D := by
  refine ⟨fun M => (h.1 M).trans ?_, h.2⟩
  have := abs_nonneg (lvec R lam a b c d e 0); have := abs_nonneg (lvec R lam a b c d e 1)
  have := abs_nonneg (lvec R lam a b c d e 2); have := abs_nonneg (lvec R lam a b c d e 3)
  nlinarith

/-- If `SB (D - L) 0` with `L = 0` then `D = 0`. -/
lemma eq_zero_of_SB_zero (D : PS) (h : SB D 0) : D = 0 := by
  ext j
  have h2 : |PowerSeries.coeff j D| ≤ 0 := le_trans (Finset.single_le_sum
    (f := fun i => |PowerSeries.coeff i D|) (fun i _ => abs_nonneg _)
    (Finset.self_mem_range_succ j)) (h (j + 1))
  simpa using abs_nonpos_iff.mp h2

/-- **Transfer to the polynomial model** (`thm:main`): from `PropEScert` and `D = Q G`, a
polynomial `P = Q · T`, `P ≠ 0`, satisfying `PropEQ` exactly. -/
theorem to_poly_main (lam a b c d e : ℝ) (D G : PS) (Q : ℝ[X]) (hQ : Q ≠ 0)
    (hE : PropEScert lam a b c d e D) (hDne : D ≠ 0) (hDG : D = (Q : PS) * G) (hG : L1 G) :
    ∃ P : ℝ[X], P ≠ 0 ∧ Q ∣ P ∧ PropEQ lam a b c d e P := by
  set l := lvec R lam a b c d e
  have h0 := abs_nonneg (l 0); have h1 := abs_nonneg (l 1)
  have h2 := abs_nonneg (l 2); have h3 := abs_nonneg (l 3)
  -- the four `A_i` are not all zero
  have hS : 0 < |l 0| + |l 1| + |l 2| + |l 3| := by
    rcases (by positivity : (0:ℝ) ≤ |l 0| + |l 1| + |l 2| + |l 3|).lt_or_eq with h | h
    · exact h
    exfalso
    have e0 : l 0 = 0 := abs_eq_zero.mp (by linarith)
    have e1 : l 1 = 0 := abs_eq_zero.mp (by linarith)
    have e2 : l 2 = 0 := abs_eq_zero.mp (by linarith)
    have e3 : l 3 = 0 := abs_eq_zero.mp (by linarith)
    have hlead : lead 2 3 l = 0 := by
      simp [lead, Finset.sum_range_succ, e0, e1, e2, e3]
    have := hE.1
    rw [show (lead 2 3 (lvec R lam a b c d e)) = lead 2 3 l from rfl, hlead] at this
    simp only [l] at e0 e1 e2 e3
    rw [e0, e1, e2, e3] at this
    simp only [Polynomial.coe_zero, sub_zero, abs_zero, mul_zero, add_zero] at this
    exact hDne (eq_zero_of_SB_zero D this)
  have hGne : G ≠ 0 := fun h => hDne (by rw [hDG, h, mul_zero])
  obtain ⟨j0, hj0⟩ : ∃ j, PowerSeries.coeff j G ≠ 0 := by
    by_contra h; push Not at h; exact hGne (PowerSeries.ext fun j => by simpa using h j)
  obtain ⟨N, hN, hnrm⟩ := transfer Q (lead 2 3 l) D G hDG hG _
    (126 / 100 * |l 0| + 13 / 100 * |l 1| + 24 / 100 * |l 2| + 385 / 1000 * |l 3|) hE.1
    (by nlinarith) (j0 + 1)
  set P := Q * PowerSeries.trunc N G
  refine ⟨P, ?_, dvd_mul_right _ _, ⟨P - lead 2 3 l, by ring, hnrm⟩, ?_⟩
  · refine mul_ne_zero hQ fun h => hj0 ?_
    have := congrArg (fun F : ℝ[X] => F.coeff j0) h
    simp only [PowerSeries.coeff_trunc, Polynomial.coeff_zero] at this
    rwa [if_pos (by omega)] at this
  · rw [Polynomial.eval_mul, eval_zero_trunc G N (by omega), ← coeff_zero_polymul, ← hDG, hE.2]

/-- **`thm:main`(3)** for the analytic displacement function (certified values of `prop:E`):
`g₃ ≠ 0`, `λg₃ > 0`, `|a-2b| ≤ |b||b²-d²-e²|/5800`, `|c| ≤ |be(2a+b)(b²-d²-e²)|/(2.4·10⁸)`,
`|λ| ≤ 10⁻¹⁵|g₃|`. -/
theorem thm_main_3_ser (lam a b c d e : ℝ) (D G : PS) (α β : ℕ → ℝ)
    (hE : PropEScert lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0)
    (hDG : D = (Qprod α β 3 : PS) * G) (hG : L1 G) :
    g3 a b d e ≠ 0 ∧ 0 < lam * g3 a b d e ∧
    |a - 2 * b| ≤ |b| * |b ^ 2 - d ^ 2 - e ^ 2| / 5800 ∧
    |c| ≤ |b * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)| / (24 * 10 ^ 7) ∧
    |lam| ≤ |g3 a b d e| / 10 ^ 15 := by
  obtain ⟨P, hP, hQP, hPE⟩ := to_poly_main lam a b c d e D G _ (Qprod_ne_zero α β 3) hE hDne
    hDG hG
  exact thm_main_3 lam a b c d e P α β hPE hL hP hQP

/-- **`thm:hier`(1)** for the analytic displacement function (one pair, `D = Q₁ G`). -/
theorem thm_hier_1_ser (lam a b c d e : ℝ) (D G : PS) (α β : ℕ → ℝ)
    (hE : PropEScert lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0)
    (hDG : D = (Qprod α β 1 : PS) * G) (hG : L1 G) :
    |lam| ≤ R ^ 2 / 5 * (|g1 b c| + R ^ 2 * |g2 a b e| + R ^ 4 * |g3 a b d e|) := by
  obtain ⟨P, -, hQP, hPE⟩ := to_poly_main lam a b c d e D G _ (Qprod_ne_zero α β 1) hE hDne
    hDG hG
  exact thm_hier_1 lam a b c d e P α β hPE hL hQP

/-- **`thm:hier`(2)** for the analytic displacement function (two pairs, `D = Q₂ G`). -/
theorem thm_hier_2_ser (lam a b c d e : ℝ) (D G : PS) (α β : ℕ → ℝ)
    (hE : PropEScert lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0)
    (hDG : D = (Qprod α β 2 : PS) * G) (hG : L1 G) :
    |g1 b c| ≤ R ^ 2 / 2 * (|g2 a b e| + R ^ 2 * |g3 a b d e|) ∧
    |lam| ≤ R ^ 4 / 50 * (|g2 a b e| + R ^ 2 * |g3 a b d e|) := by
  obtain ⟨P, -, hQP, hPE⟩ := to_poly_main lam a b c d e D G _ (Qprod_ne_zero α β 2) hE hDne
    hDG hG
  exact thm_hier_2 lam a b c d e P α β hPE hL hQP

/-- `D ∈ ℓ¹` as soon as `D - L ∈ ℓ¹` for a polynomial `L`. -/
lemma L1_of_SB_sub (D : PS) (L : ℝ[X]) (B : ℝ) (h : SB (D - (L : PS)) B) : L1 D := by
  refine ⟨B + nrm L, fun M => ?_⟩
  calc ∑ k ∈ range M, |PowerSeries.coeff k D|
      ≤ ∑ k ∈ range M, (|PowerSeries.coeff k (D - (L : PS))| + |L.coeff k|) :=
        Finset.sum_le_sum fun k _ => by
          rw [map_sub, Polynomial.coeff_coe]
          have := abs_sub_abs_le_abs_sub (PowerSeries.coeff k D) (L.coeff k); linarith
    _ ≤ B + nrm L := by rw [Finset.sum_add_distrib]; exact add_le_add (h M) (sum_abs_coeff_le_nrm _ _)

/-- **`thm:main`(1), simple zeros, no factorisation hypothesis**: if the displacement series
vanishes at `2m` distinct points `α_k, β_k` given by `lem:loc` (values of the series), then `m ≤ 3`.
The factorisation `D = Q_m H`, `H ∈ ℓ¹`, is proved (`Ser.factor_of_pairs`). -/
theorem thm_main_1_simple (lam a b c d e : ℝ) (D : PS) (α β : ℕ → ℝ) (m : ℕ)
    (hE : PropES lam a b c d e D) (hL : LocZeros α β) (hDne : D ≠ 0)
    (hinj : ∀ i < 2 * m, ∀ j < 2 * m, ilv α β i = ilv α β j → i = j)
    (hz : ∀ j < 2 * m, HasSum (fun k => PowerSeries.coeff k D * ilv α β j ^ k) 0) : m ≤ 3 := by
  have hq : ∀ j, |ilv α β j| < 1 := fun j => by
    have hq1 : q < 1 := by rw [q_eq]; norm_num
    unfold ilv; split_ifs
    · exact lt_of_le_of_lt (hL.2.2.1 _) hq1
    · exact lt_of_le_of_lt (hL.2.2.2.1 _) hq1
  obtain ⟨H, hH, hDH⟩ := factor_of_pairs D (L1_of_SB_sub D _ _ hE.1) α β m (fun j _ => hq j)
    hinj hz
  exact thm_main_1_ser lam a b c d e D H α β m hE hL hDne hDH hH

/-! ### `thm:radius` -/

section radius
open Rad

/-- `rad:E` for the series `D̃(R⋆·)` (certified constants of `cert.py`, as in `PropER`) and
`D̃(0) = sinh(2πλ)/π` — **admis : certificat numérique + analyse**. -/
def PropERS (lam a b c d e : ℝ) (D : PS) : Prop :=
  SB (D - (lead 2 3 (lvec Rs lam a b c d e) : PS))
    (E0 * |lvec Rs lam a b c d e 0| + E1 * |lvec Rs lam a b c d e 1| +
      E2 * |lvec Rs lam a b c d e 2| + E3 * |lvec Rs lam a b c d e 3|) ∧
  PowerSeries.coeff 0 D = Real.sinh (2 * Real.pi * lam) / Real.pi

lemma domS_of_propERS {lam a b c d e : ℝ} {D : PS} (h : PropERS lam a b c d e D) :
    DomS (lvec Rs lam a b c d e) E0 E1 E2 E3 D :=
  ⟨h.1, by rw [h.2]; exact two_abs_le_sinh lam⟩

/-- **`rad:division`** for the analytic function `D̃`: `Ã₃ > 0`, `‖G - l̃₃‖₁ ≤ 0.807 Ã₃`, `G`
zero-free on the closed unit disc, sign of `G(0)`, `Ã₀ ≤ 1.807 p̃³ Ã₃`. -/
theorem rad_division_ser (lam a b c d e : ℝ) (D G : PS) (α β : ℕ → ℝ)
    (hE : PropERS lam a b c d e D) (hL : RadRoots α β) (hDne : D ≠ 0)
    (hDG : D = (Qprod α β 3 : PS) * G) (hG : L1 G) :
    0 < |lvec Rs lam a b c d e 3| ∧
    (∀ M, ∑ j ∈ range M, |vco G (lvec Rs lam a b c d e 3) j| ≤
      807 / 1000 * |lvec Rs lam a b c d e 3|) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' j, ((PowerSeries.coeff j G : ℝ) : ℂ) * z ^ j ≠ 0) ∧
    0 < lvec Rs lam a b c d e 3 * PowerSeries.coeff 0 G ∧
    |lvec Rs lam a b c d e 0| ≤ (1 + 807 / 1000) * pr ^ 3 * |lvec Rs lam a b c d e 3| := by
  obtain ⟨hF, hden⟩ := Rad.F_le
  obtain ⟨hpos, hV, hsg, hA0⟩ := ser_gen_div3 _ _ _ _ _ E1 qr ςr pr (807 / 1000) D G α β
    (domS_of_propERS hE) hL hDne hDG hG le_rfl (by norm_num [E1, E2]) (by norm_num [E1])
    (by norm_num [E1]) hden hF (by norm_num)
  exact ⟨hpos, hV, fun z hz => (ser_eval_ne G _ _ hpos (by norm_num) hV z hz).2, hsg, hA0⟩

/-- **`thm:radius`(1)** for the analytic function `D̃`: `m ≤ 3`. -/
theorem thm_radius_1_ser (lam a b c d e : ℝ) (D H : PS) (α β : ℕ → ℝ) (m : ℕ)
    (hE : PropERS lam a b c d e D) (hL : RadRoots α β) (hDne : D ≠ 0)
    (hm : D = (Qprod α β m : PS) * H) (hH : L1 H) : m ≤ 3 := by
  obtain ⟨hF, hden⟩ := Rad.F_le
  exact ser_gen_count3 _ _ _ _ _ E1 qr ςr pr (807 / 1000) D H α β (domS_of_propERS hE) hL
    (by norm_num [qr]) hDne m hm hH le_rfl (by norm_num [E1, E2]) (by norm_num [E1])
    (by norm_num [E1]) hden hF (by norm_num)

/-- **`thm:radius`(2)** for the analytic function `D̃`: no other zero `s₁`, `|s₁| ≤ 1`. -/
theorem thm_radius_2_ser (lam a b c d e : ℝ) (D G : PS) (α β : ℕ → ℝ)
    (hE : PropERS lam a b c d e D) (hL : RadRoots α β) (hDne : D ≠ 0)
    (hDG : D = (Qprod α β 3 : PS) * G) (hG : L1 G)
    (s₁ : ℝ) (hs : |s₁| ≤ 1) (hD : HasSum (fun j => PowerSeries.coeff j D * s₁ ^ j) 0)
    (hnew : ∀ i < 3, s₁ ≠ α i ∧ s₁ ≠ β i) : False := by
  obtain ⟨hpos, hV, -⟩ := rad_division_ser lam a b c d e D G α β hE hL hDne hDG hG
  exact ser_gen_sep α β D G hDG hG _ (807 / 1000) hpos (by norm_num) hV s₁ hs hD hnew

end radius

/-! ### `thm:cubic` -/

section cubic
open Cub

/-- `cub:prop:E` for the series `D(τ)` and `D(0) = (2/π) sinh(πλ)` — **admis**. -/
def CubES (n : ℕ) (e : ℕ → ℝ) (lam : ℝ) (g t : ℕ → ℝ) (D : PS) : Prop :=
  SB (D - (lead 1 (n + 1) (lvecC lam g t) : PS)) (∑ i ∈ range (n + 2), e i * |lvecC lam g t i|) ∧
  PowerSeries.coeff 0 D = 2 / Real.pi * Real.sinh (Real.pi * lam)

/-- **`cub:prop:division`** for the analytic function `D(τ)`, regions I (`N = 2`) and II (`N = 4`). -/
theorem cub_division_ser (N : ℕ) (e : ℕ → ℝ) (he : (N = 2 ∧ e = eI) ∨ (N = 4 ∧ e = eII))
    (lam : ℝ) (g t : ℕ → ℝ) (D G : PS) (τ : ℕ → ℝ) (hE : CubES N e lam g t D)
    (hr : CubRoots τ) (hDne : D ≠ 0) (hDG : D = (Rprod τ (N + 1) : PS) * G) (hG : L1 G) :
    0 < |lvecC lam g t (N + 1)| ∧
    (∀ M, ∑ j ∈ range M, |vco G (lvecC lam g t (N + 1)) j| ≤
      (if N = 2 then 2347 / 10000 else 6879 / 10000) * |lvecC lam g t (N + 1)|) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → ∑' j, ((PowerSeries.coeff j G : ℝ) : ℂ) * z ^ j ≠ 0) ∧
    |lvecC lam g t 0| ≤ (1 + (if N = 2 then 2347 / 10000 else 6879 / 10000)) * Cub.p ^ (N + 1) *
      |lvecC lam g t (N + 1)| := by
  obtain ⟨hEb, hD0⟩ := hE
  have hp0 := p_nonneg
  have hτ : ∀ i, |τ i| ≤ Cub.p := fun i => by rw [abs_of_pos (hr i).1]; exact (hr i).2
  have hQ := Rprod_sub_bound τ Cub.p hτ (N + 1)
  have hQ' : nrm (Rprod τ (N + 1) - X ^ (1 * (N + 1))) ≤ (1 + Cub.p) ^ (N + 1) - 1 := by
    rwa [one_mul]
  have hD0' : |lvecC lam g t 0| ≤ |PowerSeries.coeff 0 D| := by rw [hD0]; exact abs_le_D0 lam
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨-, -, hden, hF⟩ := regI_numeric
    obtain ⟨hpos, hV, -, hA0⟩ := ser_division_zero_free 1 2 (by norm_num) _ eI (962 / 10000)
      ((1 + Cub.p) ^ 3 - 1) Cub.p D G (Rprod τ 3) hEb
      (fun i hi hi2 => by interval_cases i <;> norm_num [eI]) (by norm_num) (by norm_num) hQ'
      (fun j hj => Rprod_sub_coeff τ 3 j hj) (Rprod_eval_zero τ Cub.p hτ 3) hp0 hDG hG hD0' hDne
      (by simpa [eI] using hden) (2347 / 10000) (by simpa [eI] using hF) (by norm_num)
    exact ⟨hpos, by simpa using hV,
      fun z hz => (ser_eval_ne G _ _ hpos (by norm_num) hV z hz).2, by simpa using hA0⟩
  · obtain ⟨-, -, hden, hF⟩ := regII_numeric
    obtain ⟨hpos, hV, -, hA0⟩ := ser_division_zero_free 1 4 (by norm_num) _ eII (1597 / 10000)
      ((1 + Cub.p) ^ 5 - 1) Cub.p D G (Rprod τ 5) hEb
      (fun i hi hi2 => by interval_cases i <;> norm_num [eII]) (by norm_num) (by norm_num) hQ'
      (fun j hj => Rprod_sub_coeff τ 5 j hj) (Rprod_eval_zero τ Cub.p hτ 5) hp0 hDG hG hD0' hDne
      (by simpa [eII] using hden) (6879 / 10000) (by simpa [eII] using hF) (by norm_num)
    exact ⟨hpos, by simpa using hV,
      fun z hz => (ser_eval_ne G _ _ hpos (by norm_num) hV z hz).2, by simpa using hA0⟩

/-- **`thm:cubic`** for the analytic function `D(τ)`: `m` simple zeros `τ_k ∈ (0, p]` with
`D = P_m H` (`H ∈ ℓ¹`) ⇒ `m ≤ N + 1` (`≤ 3` in region I, `≤ 5` in region II). -/
theorem thm_cubic_ser (N : ℕ) (e : ℕ → ℝ) (he : (N = 2 ∧ e = eI) ∨ (N = 4 ∧ e = eII))
    (lam : ℝ) (g t : ℕ → ℝ) (D H : PS) (τ : ℕ → ℝ) (hE : CubES N e lam g t D)
    (hr : CubRoots τ) (hDne : D ≠ 0) (m : ℕ) (hm : D = (Rprod τ m : PS) * H) (hH : L1 H) :
    m ≤ N + 1 := by
  by_contra h
  have hsplit : D = (Rprod τ (N + 1) : PS) * (((∏ i ∈ Ico (N + 1) m, (X - C (τ i)) : ℝ[X]) : PS) * H) := by
    rw [hm, ← mul_assoc, ← Polynomial.coe_mul, Rprod, Rprod,
      Finset.prod_range_mul_prod_Ico _ (show N + 1 ≤ m by omega)]
  have hG := L1_poly_mul (∏ i ∈ Ico (N + 1) m, (X - C (τ i))) H hH
  obtain ⟨hpos, hV, -⟩ := cub_division_ser N e he lam g t D _ τ hE hr hDne hsplit hG
  have hp1 : Cub.p ≤ 1 := p_le.trans (by norm_num)
  have hF1 : (if N = 2 then (2347 : ℝ) / 10000 else 6879 / 10000) < 1 := by split_ifs <;> norm_num
  exact h (ser_count_R τ (N + 1) m D _ H _ _ hpos hF1 hsplit hV
    (fun i => by rw [abs_of_pos (hr i).1]; exact (hr i).2.trans hp1) hH hm)

/-- **`cub:cor:five`** for the analytic function `D(τ)` (region II, five units). -/
theorem cub_cor_five_ser (lam : ℝ) (g : ℕ → ℝ) (D G : PS) (τ : ℕ → ℝ)
    (hE : CubES 4 eII lam g tII D) (hr : CubRoots τ) (hDne : D ≠ 0)
    (hDG : D = (Rprod τ 5 : PS) * G) (hG : L1 G) :
    g 5 ≠ 0 ∧ |lam| ≤ 3 / 10 ^ 17 * |g 5| := by
  obtain ⟨hpos, -, -, hA0⟩ := cub_division_ser 4 eII (Or.inr ⟨rfl, rfl⟩) lam g tII D G τ hE hr
    hDne hDG hG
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

end cubic

end EffectiveBautin

#print axioms EffectiveBautin.Ser.ser_division_zero_free
#print axioms EffectiveBautin.Ser.factor_of_root
#print axioms EffectiveBautin.Ser.factor_of_pairs
#print axioms EffectiveBautin.Ser.hasSum_polymul
#print axioms EffectiveBautin.prop_division_ser
#print axioms EffectiveBautin.thm_main_1_ser
#print axioms EffectiveBautin.thm_main_1_simple
#print axioms EffectiveBautin.thm_main_2_ser
#print axioms EffectiveBautin.thm_main_3_ser
#print axioms EffectiveBautin.thm_hier_1_ser
#print axioms EffectiveBautin.thm_hier_2_ser
#print axioms EffectiveBautin.rad_division_ser
#print axioms EffectiveBautin.thm_radius_1_ser
#print axioms EffectiveBautin.thm_radius_2_ser
#print axioms EffectiveBautin.cub_division_ser
#print axioms EffectiveBautin.thm_cubic_ser
#print axioms EffectiveBautin.cub_cor_five_ser
