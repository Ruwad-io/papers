import EffectiveBautin.K_div

/-!
# Article K — schéma générique des preuves de `thm:main`, `thm:hier`, `thm:radius`,
`thm:hier-radius` (quatre coefficients `l₀, …, l₃` en degrés `0, 2, 4, 6`)

Modèle polynomial (voir `K_div.lean`). Les données analytiques admises sont regroupées dans
`Dom` (décomposition `prop:E`/`rad:E` avec les constantes `e_i` et `|l₀| ≤ |D(0)|`) et dans
`Pairs` (les zéros `α_k > 0 > β_k` fournis par `lem:loc`/`lem:zeros` ou `rad:roots`).
-/

namespace EffectiveBautin

open Polynomial Finset

/-- Domination by the generators (`prop:E`, `rad:E`), polynomial model:
`D(s) = Σ_{i ≤ 3} l_i s^{2i} + E(s)`, `‖E‖₁ ≤ Σ e_i A_i`, and `A₀ ≤ |D(0)|`. -/
structure Dom (l : ℕ → ℝ) (e0 e1 e2 e3 : ℝ) (D : ℝ[X]) : Prop where
  ex : ∃ E : ℝ[X], D = lead 2 3 l + E ∧
    nrm E ≤ e0 * |l 0| + e1 * |l 1| + e2 * |l 2| + e3 * |l 3|
  h0 : |l 0| ≤ |D.eval 0|

/-- Pairs of zeros (`lem:loc` + `lem:zeros`, or `rad:roots`): `α_i > 0 > β_i`, `|α_i|, |β_i| ≤ q`,
`|α_i + β_i| ≤ ς`, `|α_i β_i| ≤ p`. -/
structure Pairs (α β : ℕ → ℝ) (q ς p : ℝ) : Prop where
  pos : ∀ i, 0 < α i
  neg : ∀ i, β i < 0
  qa : ∀ i, |α i| ≤ q
  qb : ∀ i, |β i| ≤ q
  sum : ∀ i, |α i + β i| ≤ ς
  prod : ∀ i, |α i * β i| ≤ p

lemma sum4 (f : ℕ → ℝ) : ∑ i ∈ range 4, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [sum_range_succ]

/-- Generic division with three pairs (`prop:division`, `rad:division`). -/
theorem gen_div3 (l : ℕ → ℝ) (e0 e1 e2 e3 es q ς p F : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hdom : Dom l e0 e1 e2 e3 D) (hP : Pairs α β q ς p) (hDne : D ≠ 0)
    (h3 : Qprod α β 3 ∣ D) (he1 : e1 ≤ es) (he2 : e2 ≤ es) (hes0 : 0 ≤ es) (hes1 : es ≤ 1)
    (hden : 0 < 1 - ((1 + ς + p) ^ 3 - 1) - max (e0 - es) 0 * p ^ 3)
    (hF : (es * ((1 + ς + p) ^ 3 - 1) + e3 + max (e0 - es) 0 * p ^ 3) /
      (1 - ((1 + ς + p) ^ 3 - 1) - max (e0 - es) 0 * p ^ 3) ≤ F) (hF1 : F < 1) :
    ∃ G : ℝ[X], D = Qprod α β 3 * G ∧ 0 < |l 3| ∧ (∀ x : ℝ, |x| ≤ 1 → G.eval x ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z G ≠ 0) ∧ 0 < l 3 * G.eval 0 ∧
      |l 0| ≤ (1 + F) * p ^ 3 * |l 3| := by
  obtain ⟨G, hG⟩ := h3
  obtain ⟨E, hD, hE⟩ := hdom.ex
  have hp0 : 0 ≤ p := (abs_nonneg _).trans (hP.prod 0)
  let e : ℕ → ℝ := fun i => if i = 0 then e0 else if i = 1 then e1 else if i = 2 then e2 else e3
  have hE' : nrm E ≤ ∑ i ∈ range (2 + 2), e i * |l i| := by
    rw [show 2 + 2 = 4 from rfl, sum4]; simpa [e] using hE
  obtain ⟨hpos, -, hreal, hcpx, hsign, hA0⟩ := division_zero_free 2 2 (by norm_num) l e es
    ((1 + ς + p) ^ 3 - 1) p D E (Qprod α β 3) G hD hE'
    (fun i hi hi2 => by
      interval_cases i
      · simpa [e] using he1
      · simpa [e] using he2) hes0 hes1
    (Qprod_sub_bound α β ς p hP.sum hP.prod 3) (fun j hj => Qprod_sub_coeff α β 3 j hj)
    (Qprod_eval_zero α β p hP.prod 3) hp0 hG hdom.h0 hDne (by simpa [e] using hden) F
    (by simpa [e] using hF) hF1
  exact ⟨G, hG, hpos, hreal, hcpx, hsign, hA0⟩

/-- Generic count (`thm:main`(1), `thm:radius`(1)): at most three units of multiplicity. -/
theorem gen_count3 (l : ℕ → ℝ) (e0 e1 e2 e3 es q ς p F : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hdom : Dom l e0 e1 e2 e3 D) (hP : Pairs α β q ς p) (hq : q ≤ 1) (hDne : D ≠ 0)
    (m : ℕ) (hm : Qprod α β m ∣ D) (he1 : e1 ≤ es) (he2 : e2 ≤ es) (hes0 : 0 ≤ es)
    (hes1 : es ≤ 1)
    (hden : 0 < 1 - ((1 + ς + p) ^ 3 - 1) - max (e0 - es) 0 * p ^ 3)
    (hF : (es * ((1 + ς + p) ^ 3 - 1) + e3 + max (e0 - es) 0 * p ^ 3) /
      (1 - ((1 + ς + p) ^ 3 - 1) - max (e0 - es) 0 * p ^ 3) ≤ F) (hF1 : F < 1) : m ≤ 3 := by
  by_contra h
  have h3 : Qprod α β 3 ∣ D :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (by omega))).trans hm
  obtain ⟨G, hG, -, hreal, -⟩ := gen_div3 l e0 e1 e2 e3 es q ς p F D α β hdom hP hDne h3 he1 he2
    hes0 hes1 hden hF hF1
  exact h (count_le α β 3 m D G hG hreal (fun i => (hP.qa i).trans hq) hm)

/-- Low part with `j` pairs (`j = 1, 2, 3`): consequence of `lem:pairs`. Returns
`Σ_{i<j} A_i ≤ ‖E_lo‖ + δ_j (Σ_{i ≥ j} A_i + ‖E_hi‖)` and
`(1-δ_j) |D(0)| ≤ p^j (Σ_{i ≥ j} A_i + ‖E‖)`, packaged with `‖E_lo‖ + ‖E_hi‖ = ‖E‖`. -/
theorem gen_low (l : ℕ → ℝ) (e0 e1 e2 e3 q ς p : ℝ) (D : ℝ[X]) (α β : ℕ → ℝ)
    (hdom : Dom l e0 e1 e2 e3 D) (hP : Pairs α β q ς p) (j : ℕ) (hj : Qprod α β j ∣ D)
    (hδ : (1 + ς + p) ^ j - 1 < 1) :
    ∃ Elo Ehi : ℝ, 0 ≤ Elo ∧ 0 ≤ Ehi ∧
      Elo + Ehi ≤ e0 * |l 0| + e1 * |l 1| + e2 * |l 2| + e3 * |l 3| ∧
      ∑ i ∈ (range 4).filter (fun i => 2 * i < 2 * j), |l i| ≤
        Elo + ((1 + ς + p) ^ j - 1) *
          (∑ i ∈ (range 4).filter (fun i => ¬ 2 * i < 2 * j), |l i| + Ehi) ∧
      (1 - ((1 + ς + p) ^ j - 1)) * |l 0| ≤
        p ^ j * (∑ i ∈ (range 4).filter (fun i => ¬ 2 * i < 2 * j), |l i| + Ehi) := by
  obtain ⟨G, hG⟩ := hj
  obtain ⟨E, hD, hE⟩ := hdom.ex
  have hς0 : 0 ≤ ς := (abs_nonneg _).trans (hP.sum 0)
  have hp0 : 0 ≤ p := (abs_nonneg _).trans (hP.prod 0)
  have hδ0 : 0 ≤ (1 + ς + p) ^ j - 1 := by
    have : 1 ≤ (1 + ς + p) ^ j := one_le_pow₀ (by linarith)
    linarith
  obtain ⟨h1, h2⟩ := lowpart_bound 2 3 (2 * j) (by norm_num) l ((1 + ς + p) ^ j - 1) D E
    (Qprod α β j) G hD hG hδ0 hδ (Qprod_sub_bound α β ς p hP.sum hP.prod j)
  refine ⟨nrmLo (2 * j) E, nrmHi (2 * j) E, nrmP_nonneg _ _, nrmP_nonneg _ _,
    by rw [← nrm_split]; exact hE, h1, ?_⟩
  have hQ0 := Qprod_eval_zero α β p hP.prod j
  have hS : 0 ≤ ∑ i ∈ (range 4).filter (fun i => ¬ 2 * i < 2 * j), |l i| + nrmHi (2 * j) E :=
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (nrmP_nonneg _ _)
  calc (1 - ((1 + ς + p) ^ j - 1)) * |l 0| ≤ (1 - ((1 + ς + p) ^ j - 1)) * |D.eval 0| :=
        mul_le_mul_of_nonneg_left hdom.h0 (by linarith)
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ0 hS

/-- Sign of `D(0) = sinh(2πλ)/π` and `2|λ| ≤ |D(0)|`. -/
lemma abs_le_abs_sinh (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
    exact Real.self_le_sinh_iff.mpr hx
  · have h := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hx)
    rw [Real.sinh_neg] at h
    rw [abs_of_nonpos hx, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx)]
    exact h

lemma two_abs_le_sinh (lam : ℝ) : |2 * lam| ≤ |Real.sinh (2 * Real.pi * lam) / Real.pi| := by
  rw [abs_div, abs_of_pos Real.pi_pos, le_div_iff₀ Real.pi_pos]
  have := abs_le_abs_sinh (2 * Real.pi * lam)
  rw [abs_mul (2 * Real.pi), abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at this
  rw [abs_mul, abs_two]; nlinarith [abs_nonneg lam]

lemma sinh_mul_pos_iff (x y : ℝ) (h : 0 < y * Real.sinh x) : 0 < y * x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have := Real.sinh_neg_iff.mpr hx
    nlinarith [(mul_pos_iff.mp h)]
  · subst hx; simp at h
  · have := Real.sinh_pos_iff.mpr hx
    nlinarith [(mul_pos_iff.mp h)]

end EffectiveBautin
