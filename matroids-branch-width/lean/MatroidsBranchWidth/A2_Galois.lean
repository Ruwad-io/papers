/-
# Article A, partie A2 — `lem:galois` : `σ_q(n) ≤ 8 q^{n²/4}`

`σ_q(n)` est le nombre de sous-espaces de `𝔽_q^n` : ici `MatroidsBranchWidth.σ K n = Nat.card (Submodule K (Fin n → K))`
(défini dans `A2_DP`), pour un corps fini `K` à `q` éléments.

* `MatroidsBranchWidth.Ngr_mul` : `N_k · ∏_{i<k} (q^k - q^i) = ∏_{i<k} (q^n - q^i)` (`N_k` = nombre de sous-espaces de
  dimension `k`), d'où le coefficient `q`-binomial de la preuve ;
* `MatroidsBranchWidth.prod_half_ge` : `∏_{t=1}^{k} (1 - 2^{-t}) ≥ 0.28` pour tout `k` (l'article : `> 0.2887` pour le
  produit infini ; `0.28` suffit) ;
* `MatroidsBranchWidth.galois` : **`lem:galois`**, `σ_q(n) ≤ 8 q^{n²/4}` (puissance réelle) ;
* `MatroidsBranchWidth.galois_sq` : `σ_q(n)² ≤ 64 q^{n²/2}`, et `MatroidsBranchWidth.bw_upper_explicit` : la seconde inégalité de
  `thm:bw-upper`, `(m-1) σ_q(k-1)² ≤ 64 (m-1) q^{(k-1)²/2}`, combinée au programme dynamique.

Écart : les constantes intermédiaires diffèrent de celles de l'article (`0.28` au lieu de `0.2887`, sommes
`15/7` et `38/15` au lieu de `2.13`), la conclusion `8 q^{n²/4}` est la même.
-/
import MatroidsBranchWidth.A2_DP

open Finset Submodule

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace MatroidsBranchWidth

variable {K : Type} [Field K] [Fintype K]

/-- Nombre de sous-espaces de dimension `k` de `K^n`. -/
noncomputable def Ngr (K : Type) [Field K] (n k : ℕ) : ℕ :=
  Nat.card {S : Submodule K (Fin n → K) // Module.finrank K S = k}

/-- Fibre de « `s ↦ ⟨s⟩` » au-dessus de `S` : les familles libres de `k` vecteurs de `S`. -/
noncomputable def fiberEquiv (n k : ℕ) (S : {S : Submodule K (Fin n → K) // Module.finrank K S = k}) :
    {s : {s : Fin k → (Fin n → K) // LinearIndependent K s} //
        (⟨span K (Set.range s.1), by rw [finrank_span_eq_card s.2]; simp⟩ :
          {S : Submodule K (Fin n → K) // Module.finrank K S = k}) = S} ≃
      {t : Fin k → S.1 // LinearIndependent K t} where
  toFun x := ⟨fun i => ⟨x.1.1 i, by
      have h := congrArg Subtype.val x.2
      simp only at h
      rw [← h]; exact subset_span (Set.mem_range_self i)⟩, by
      apply LinearIndependent.of_comp S.1.subtype
      exact x.1.2⟩
  invFun t := ⟨⟨S.1.subtype ∘ t.1, t.2.map' _ (ker_subtype _)⟩, by
      apply Subtype.ext
      simp only
      rw [Set.range_comp, ← Submodule.map_span, LinearIndependent.span_eq_top_of_card_eq_finrank' t.2
        (by simp [S.2]), Submodule.map_subtype_top]⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv t := by apply Subtype.ext; rfl

/-- `N_k · ∏_{i<k} (q^k - q^i) = ∏_{i<k} (q^n - q^i)`. -/
theorem Ngr_mul (n k : ℕ) (hk : k ≤ n) :
    Ngr K n k * ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ (i : ℕ)) =
      ∏ i : Fin k, (Fintype.card K ^ n - Fintype.card K ^ (i : ℕ)) := by
  classical
  let G := {S : Submodule K (Fin n → K) // Module.finrank K S = k}
  have : Fintype G := Fintype.ofFinite _
  let f : {s : Fin k → (Fin n → K) // LinearIndependent K s} → G :=
    fun s => ⟨span K (Set.range s.1), by rw [finrank_span_eq_card s.2]; simp⟩
  have h1 : Nat.card {s : Fin k → (Fin n → K) // LinearIndependent K s} =
      ∏ i : Fin k, (Fintype.card K ^ n - Fintype.card K ^ (i : ℕ)) := by
    rw [card_linearIndependent (by simpa using hk)]; simp
  have h2 : Nat.card {s : Fin k → (Fin n → K) // LinearIndependent K s} =
      ∑ S : G, Nat.card {s // f s = S} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have h3 : ∀ S : G, Nat.card {s // f s = S} =
      ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ (i : ℕ)) := by
    intro S
    rw [Nat.card_congr (fiberEquiv n k S), card_linearIndependent (by rw [S.2])]
    simp [S.2]
  rw [← h1, h2, Finset.sum_congr rfl (fun S _ => h3 S), sum_const, card_univ, smul_eq_mul, Ngr,
    Nat.card_eq_fintype_card]

/-! ## Le produit `∏ (1 - 2^{-t})` -/

theorem prod_one_sub_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      rw [sum_insert hj, prod_insert hj]
      have hs := ih (fun i hi => h i (mem_insert_of_mem hi))
      obtain ⟨h0, h1⟩ := h j (mem_insert_self j s)
      have hS : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => (h i (mem_insert_of_mem hi)).1
      nlinarith

theorem prod_le_one' {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - a i) ∧ ∏ i ∈ s, (1 - a i) ≤ 1 :=
  ⟨prod_nonneg fun i hi => by linarith [(h i hi).2],
    prod_le_one₀ (fun i hi => by linarith [(h i hi).2]) (fun i hi => by linarith [(h i hi).1])⟩

/-- `∏_{t=1}^{k} (1 - 2^{-t}) ≥ 0.28` pour tout `k`. -/
theorem prod_half_ge (k : ℕ) : (0.28 : ℝ) ≤ ∏ j ∈ range k, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
  have hb : ∀ j, 0 ≤ (1 / 2 : ℝ) ^ (j + 1) ∧ (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := fun j =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have P5 : (0.2977 : ℝ) ≤ ∏ j ∈ range 5, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
    simp [prod_range_succ]; norm_num
  rcases le_or_gt 5 k with hk | hk
  · rw [← prod_range_mul_prod_Ico _ hk]
    have hI := prod_one_sub_ge (Ico 5 k) (fun j => (1 / 2 : ℝ) ^ (j + 1)) (fun j _ => hb j)
    have hsum : ∑ j ∈ Ico 5 k, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 32 := by
      rw [sum_Ico_eq_sum_range]
      have : ∑ j ∈ range (k - 5), (1 / 2 : ℝ) ^ (5 + j + 1) =
          (1 / 64) * ∑ j ∈ range (k - 5), (1 / 2 : ℝ) ^ j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; rw [show 5 + j + 1 = 6 + j by ring, pow_add]; norm_num
      rw [this]
      have hg : ∑ j ∈ range (k - 5), (1 / 2 : ℝ) ^ j ≤ 2 := by
        rw [geom_sum_eq (by norm_num)]
        have : 0 < (1 / 2 : ℝ) ^ (k - 5) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
      linarith
    have hP5 := (prod_le_one' (range 5) (fun j => (1 / 2 : ℝ) ^ (j + 1)) (fun j _ => hb j)).1
    nlinarith
  · have := prod_range_mul_prod_Ico (fun j => 1 - (1 / 2 : ℝ) ^ (j + 1)) hk.le
    have h1 := prod_le_one' (Ico k 5) (fun j => (1 / 2 : ℝ) ^ (j + 1)) (fun j _ => hb j)
    have h2 := (prod_le_one' (range k) (fun j => (1 / 2 : ℝ) ^ (j + 1)) (fun j _ => hb j)).1
    nlinarith

/-! ## Majoration de `N_k` -/

theorem Ngr_le (n k : ℕ) (hk : k ≤ n) :
    (Ngr K n k : ℝ) ≤ (Fintype.card K : ℝ) ^ (k * (n - k)) / 0.28 := by
  set q := Fintype.card K
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < q := by linarith
  have hmul := Ngr_mul (K := K) n k hk
  have hcast : (Ngr K n k : ℝ) * ∏ i : Fin k, ((q : ℝ) ^ k - (q : ℝ) ^ (i : ℕ)) =
      ∏ i : Fin k, ((q : ℝ) ^ n - (q : ℝ) ^ (i : ℕ)) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hmul
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    have hqpos : 0 < Fintype.card K := Fintype.card_pos
    rw [prod_congr rfl (fun i _ => Nat.cast_sub (Nat.pow_le_pow_right hqpos (by have := i.isLt; omega))),
      prod_congr rfl (fun i _ => Nat.cast_sub (Nat.pow_le_pow_right hqpos (by have := i.isLt; omega)))]
      at this
    simpa using this
  -- numérateur `≤ q^{nk}`
  have hnum : ∏ i : Fin k, ((q : ℝ) ^ n - (q : ℝ) ^ (i : ℕ)) ≤ (q : ℝ) ^ (n * k) := by
    calc ∏ i : Fin k, ((q : ℝ) ^ n - (q : ℝ) ^ (i : ℕ)) ≤ ∏ _i : Fin k, (q : ℝ) ^ n := by
          apply prod_le_prod₀
          · intro i _
            have : (q : ℝ) ^ (i : ℕ) ≤ (q : ℝ) ^ n :=
              pow_le_pow_right₀ (by linarith) (by omega)
            linarith
          · intro i _; have : 0 < (q : ℝ) ^ (i : ℕ) := by positivity
            linarith
      _ = (q : ℝ) ^ (n * k) := by simp [pow_mul]
  -- dénominateur `≥ 0.28 q^{k²}`
  have hden : 0.28 * (q : ℝ) ^ (k * k) ≤ ∏ i : Fin k, ((q : ℝ) ^ k - (q : ℝ) ^ (i : ℕ)) := by
    have hfac : ∀ i : Fin k, (q : ℝ) ^ k - (q : ℝ) ^ (i : ℕ) =
        (q : ℝ) ^ k * (1 - (1 / (q : ℝ)) ^ (k - 1 - (i : ℕ) + 1)) := by
      intro i
      have hi : (i : ℕ) + (k - 1 - (i : ℕ) + 1) = k := by have := i.isLt; omega
      have hk' : (q : ℝ) ^ k = (q : ℝ) ^ (i : ℕ) * (q : ℝ) ^ (k - 1 - (i : ℕ) + 1) := by
        rw [← pow_add, hi]
      have hm : (0 : ℝ) < (q : ℝ) ^ (k - 1 - (i : ℕ) + 1) := by positivity
      rw [div_pow, one_pow, hk']
      field_simp
    rw [prod_congr rfl (fun i _ => hfac i), prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, ← pow_mul]
    rw [Fin.prod_univ_eq_prod_range (fun j => 1 - (1 / (q : ℝ)) ^ (k - 1 - j + 1)),
      prod_range_reflect (fun j => 1 - (1 / (q : ℝ)) ^ (j + 1)) k]
    have hcmp : ∏ j ∈ range k, (1 - (1 / 2 : ℝ) ^ (j + 1)) ≤ ∏ j ∈ range k, (1 - (1 / (q : ℝ)) ^ (j + 1)) := by
      apply prod_le_prod₀
      · intro j _; have : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      · intro j _
        have : (1 / (q : ℝ)) ^ (j + 1) ≤ (1 / 2) ^ (j + 1) :=
          pow_le_pow_left₀ (by positivity) (by rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith) _
        linarith
    have := prod_half_ge k
    have hqk : 0 < (q : ℝ) ^ (k * k) := by positivity
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (this.trans hcmp) hqk.le
  have hNn : (0 : ℝ) ≤ Ngr K n k := Nat.cast_nonneg _
  have hpow : (q : ℝ) ^ (n * k) = (q : ℝ) ^ (k * (n - k)) * (q : ℝ) ^ (k * k) := by
    rw [← pow_add]; congr 1
    obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
    simp only [Nat.add_sub_cancel_left]; ring
  rw [le_div_iff₀ (by norm_num)]
  have hqk : 0 < (q : ℝ) ^ (k * k) := by positivity
  have key : (Ngr K n k : ℝ) * (0.28 * (q : ℝ) ^ (k * k)) ≤ (q : ℝ) ^ (k * (n - k)) * (q : ℝ) ^ (k * k) := by
    calc (Ngr K n k : ℝ) * (0.28 * (q : ℝ) ^ (k * k))
        ≤ (Ngr K n k : ℝ) * ∏ i : Fin k, ((q : ℝ) ^ k - (q : ℝ) ^ (i : ℕ)) :=
          mul_le_mul_of_nonneg_left hden hNn
      _ = ∏ i : Fin k, ((q : ℝ) ^ n - (q : ℝ) ^ (i : ℕ)) := hcast
      _ ≤ (q : ℝ) ^ (n * k) := hnum
      _ = _ := hpow
  nlinarith

/-! ## `σ_q(n) = ∑_k N_k` -/

theorem sigma_eq_sum (n : ℕ) : (σ K n : ℝ) = ∑ k ∈ range (n + 1), (Ngr K n k : ℝ) := by
  classical
  let f : Submodule K (Fin n → K) → Fin (n + 1) := fun S =>
    ⟨Module.finrank K S, Nat.lt_succ_of_le ((Submodule.finrank_le S).trans (by simp))⟩
  have h1 : Nat.card (Submodule K (Fin n → K)) = ∑ b : Fin (n + 1), Nat.card {S // f S = b} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have h2 : ∀ b : Fin (n + 1), Nat.card {S // f S = b} = Ngr K n b := by
    intro b
    rw [Ngr]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun S => by simp [f, Fin.ext_iff]))
  rw [σ, h1]
  push_cast
  rw [Finset.sum_congr rfl (fun b _ => congrArg (fun x : ℕ => (x : ℝ)) (h2 b))]
  exact Fin.sum_univ_eq_sum_range (fun k => (Ngr K n k : ℝ)) (n + 1)

/-! ## La somme `∑_k q^{k(n-k)}` -/

/-- `q^a = q^M (1/q)^b` si `a + b = M`. -/
theorem pow_split (q : ℝ) (hq : 0 < q) (a b M : ℕ) (h : a + b = M) : q ^ a = q ^ M * (1 / q) ^ b := by
  rw [← h, pow_add, div_pow, one_pow]; field_simp

theorem sum_geom_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (m : ℕ) :
    ∑ j ∈ range m, r ^ j ≤ 1 / (1 - r) := by
  have hr : (0 : ℝ) < 1 - r := by linarith
  have e : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
    rw [div_eq_div_iff (by linarith) hr.ne']; ring
  rw [geom_sum_eq h1.ne, e]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 m]) hr.le

theorem sum_pow_le (n : ℕ) :
    ∑ k ∈ range (n + 1), (Fintype.card K : ℝ) ^ (k * (n - k)) ≤
      2.24 * (Fintype.card K : ℝ) ^ ((n : ℝ) ^ 2 / 4) := by
  set q := Fintype.card K
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < q := by linarith
  have hy : (1 / (q : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
  have hy0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- n = 2m
    have hsplit : ∑ k ∈ range (2 * m + 1), (q : ℝ) ^ (k * (2 * m - k)) =
        (q : ℝ) ^ (m * m) + ∑ j ∈ range m, ((q : ℝ) ^ ((m - 1 - j) * (2 * m - (m - 1 - j))) +
          (q : ℝ) ^ ((m + (j + 1)) * (2 * m - (m + (j + 1))))) := by
      rw [show 2 * m + 1 = m + (m + 1) by ring, sum_range_add, sum_range_succ', sum_add_distrib,
        ← sum_range_reflect (fun k => (q : ℝ) ^ (k * (2 * m - k))) m]
      simp only [add_zero, show 2 * m - m = m by omega]
      ring
    rw [hsplit]
    have hterm : ∀ j ∈ range m, (q : ℝ) ^ ((m - 1 - j) * (2 * m - (m - 1 - j))) +
        (q : ℝ) ^ ((m + (j + 1)) * (2 * m - (m + (j + 1)))) ≤ (q : ℝ) ^ (m * m) * (1 / 8) ^ j := by
      intro j hj
      rw [mem_range] at hj
      obtain ⟨t, rfl⟩ : ∃ t, m = j + 1 + t := ⟨m - (j + 1), by omega⟩
      have e1 : (j + 1 + t - 1 - j) * (2 * (j + 1 + t) - (j + 1 + t - 1 - j)) + (j + 1) ^ 2 =
          (j + 1 + t) * (j + 1 + t) := by
        rw [show j + 1 + t - 1 - j = t by omega, show 2 * (j + 1 + t) - t = t + 2 * j + 2 by omega]; ring
      have e2 : (j + 1 + t + (j + 1)) * (2 * (j + 1 + t) - (j + 1 + t + (j + 1))) + (j + 1) ^ 2 =
          (j + 1 + t) * (j + 1 + t) := by
        rw [show 2 * (j + 1 + t) - (j + 1 + t + (j + 1)) = t by omega]; ring
      rw [pow_split _ hq0 _ _ _ e1, pow_split _ hq0 _ _ _ e2]
      have hb : (1 / (q : ℝ)) ^ ((j + 1) ^ 2) ≤ (1 / 2) * (1 / 8) ^ j := by
        calc (1 / (q : ℝ)) ^ ((j + 1) ^ 2) ≤ (1 / 2) ^ ((j + 1) ^ 2) := pow_le_pow_left₀ hy0 hy _
          _ ≤ (1 / 2) ^ (3 * j + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith [Nat.le_mul_self j])
          _ = (1 / 2) * (1 / 8) ^ j := by rw [pow_succ, pow_mul]; norm_num [mul_comm]
      have hM : 0 ≤ (q : ℝ) ^ ((j + 1 + t) * (j + 1 + t)) := by positivity
      nlinarith
    have hsum := sum_le_sum hterm
    rw [← mul_sum] at hsum
    have hg := sum_geom_le (1 / 8 : ℝ) (by norm_num) (by norm_num) m
    have hM : 0 ≤ (q : ℝ) ^ (m * m) := by positivity
    have hrp : (q : ℝ) ^ (((2 * m : ℕ) : ℝ) ^ 2 / 4) = (q : ℝ) ^ (m * m) := by
      rw [show (((2 * m : ℕ) : ℝ) ^ 2 / 4) = ((m * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hrp]
    have : (q : ℝ) ^ (m * m) * ∑ j ∈ range m, (1 / 8 : ℝ) ^ j ≤ (q : ℝ) ^ (m * m) * (8 / 7) := by
      apply mul_le_mul_of_nonneg_left _ hM; convert hg using 1; norm_num
    nlinarith
  · -- n = 2m+1
    have hsplit : ∑ k ∈ range (2 * m + 1 + 1), (q : ℝ) ^ (k * (2 * m + 1 - k)) =
        ∑ j ∈ range (m + 1), ((q : ℝ) ^ ((m + 1 - 1 - j) * (2 * m + 1 - (m + 1 - 1 - j))) +
          (q : ℝ) ^ ((m + 1 + j) * (2 * m + 1 - (m + 1 + j)))) := by
      rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by ring, sum_range_add, sum_add_distrib,
        ← sum_range_reflect (fun k => (q : ℝ) ^ (k * (2 * m + 1 - k))) (m + 1)]
    rw [hsplit]
    have hterm : ∀ j ∈ range (m + 1), (q : ℝ) ^ ((m + 1 - 1 - j) * (2 * m + 1 - (m + 1 - 1 - j))) +
        (q : ℝ) ^ ((m + 1 + j) * (2 * m + 1 - (m + 1 + j))) ≤
          2 * (q : ℝ) ^ (m * (m + 1)) * (1 / 2 : ℝ) ^ (j * (j + 1)) := by
      intro j hj
      rw [mem_range] at hj
      obtain ⟨t, rfl⟩ : ∃ t, m = j + t := ⟨m - j, by omega⟩
      have e1 : (j + t + 1 - 1 - j) * (2 * (j + t) + 1 - (j + t + 1 - 1 - j)) + j * (j + 1) =
          (j + t) * (j + t + 1) := by
        rw [show j + t + 1 - 1 - j = t by omega, show 2 * (j + t) + 1 - t = t + 2 * j + 1 by omega]; ring
      have e2 : (j + t + 1 + j) * (2 * (j + t) + 1 - (j + t + 1 + j)) + j * (j + 1) =
          (j + t) * (j + t + 1) := by
        rw [show 2 * (j + t) + 1 - (j + t + 1 + j) = t by omega]; ring
      rw [pow_split _ hq0 _ _ _ e1, pow_split _ hq0 _ _ _ e2]
      have hb : (1 / (q : ℝ)) ^ (j * (j + 1)) ≤ (1 / 2) ^ (j * (j + 1)) := pow_le_pow_left₀ hy0 hy _
      have hM : 0 ≤ (q : ℝ) ^ ((j + t) * (j + t + 1)) := by positivity
      nlinarith
    have hsum := sum_le_sum hterm
    rw [← mul_sum] at hsum
    have hS : ∑ j ∈ range (m + 1), (1 / 2 : ℝ) ^ (j * (j + 1)) ≤ 19 / 15 := by
      rw [sum_range_succ']
      have hterm2 : ∀ j ∈ range m, (1 / 2 : ℝ) ^ ((j + 1) * (j + 1 + 1)) ≤ (1 / 4) * (1 / 16) ^ j := by
        intro j _
        calc (1 / 2 : ℝ) ^ ((j + 1) * (j + 1 + 1)) ≤ (1 / 2) ^ (4 * j + 2) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith [Nat.le_mul_self j])
          _ = (1 / 4) * (1 / 16) ^ j := by rw [pow_add, pow_mul]; norm_num [mul_comm]
      have h1 := sum_le_sum hterm2
      rw [← mul_sum] at h1
      have hg := sum_geom_le (1 / 16 : ℝ) (by norm_num) (by norm_num) m
      have : (1 / 4 : ℝ) * ∑ j ∈ range m, (1 / 16 : ℝ) ^ j ≤ (1 / 4) * (16 / 15) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); convert hg using 1; norm_num
      simp only [zero_mul, pow_zero]
      linarith
    have hM : 0 ≤ (q : ℝ) ^ (m * (m + 1)) := by positivity
    -- `q^{n²/4} = q^{m(m+1)} q^{1/4}` et `q^{1/4} ≥ 1.15`
    have hrp : (q : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) ^ 2 / 4) = (q : ℝ) ^ (m * (m + 1)) * (q : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (((2 * m + 1 : ℕ) : ℝ) ^ 2 / 4) = ((m * (m + 1) : ℕ) : ℝ) + 1 / 4 by push_cast; ring,
        Real.rpow_add hq0, Real.rpow_natCast]
    have h14 : (1.15 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (1.15 : ℝ) = ((1.15 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
    rw [hrp]
    have : 2 * (q : ℝ) ^ (m * (m + 1)) * ∑ j ∈ range (m + 1), (1 / 2 : ℝ) ^ (j * (j + 1)) ≤
        2 * (q : ℝ) ^ (m * (m + 1)) * (19 / 15) := mul_le_mul_of_nonneg_left hS (by positivity)
    nlinarith

/-- **`lem:galois`.**  `σ_q(n) ≤ 8 q^{n²/4}` pour tout `n ≥ 0` et tout corps fini à `q` éléments. -/
theorem galois (n : ℕ) : (σ K n : ℝ) ≤ 8 * (Fintype.card K : ℝ) ^ ((n : ℝ) ^ 2 / 4) := by
  rw [sigma_eq_sum]
  calc ∑ k ∈ range (n + 1), (Ngr K n k : ℝ)
      ≤ ∑ k ∈ range (n + 1), (Fintype.card K : ℝ) ^ (k * (n - k)) / 0.28 := by
        apply sum_le_sum; intro k hk; exact Ngr_le n k (by rw [mem_range] at hk; omega)
    _ = (∑ k ∈ range (n + 1), (Fintype.card K : ℝ) ^ (k * (n - k))) / 0.28 := by rw [sum_div]
    _ ≤ 2.24 * (Fintype.card K : ℝ) ^ ((n : ℝ) ^ 2 / 4) / 0.28 := by
        apply div_le_div_of_nonneg_right (sum_pow_le n) (by norm_num)
    _ = 8 * (Fintype.card K : ℝ) ^ ((n : ℝ) ^ 2 / 4) := by ring

/-- `σ_q(n)² ≤ 64 q^{n²/2}`. -/
theorem galois_sq (n : ℕ) : ((σ K n : ℝ)) ^ 2 ≤ 64 * (Fintype.card K : ℝ) ^ ((n : ℝ) ^ 2 / 2) := by
  have h := galois (K := K) n
  have h0 : (0 : ℝ) ≤ σ K n := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have : (8 * (Fintype.card K : ℝ) ^ ((n : ℝ) ^ 2 / 4)) ^ 2 = 64 * (Fintype.card K : ℝ) ^ ((n : ℝ) ^ 2 / 2) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hq0.le]; norm_num; ring_nf
  rw [← this]
  exact pow_le_pow_left₀ h0 h 2

/-- **`thm:bw-upper`, forme explicite** : au plus `(m-1) σ_q(k-1)² ≤ 64 (m-1) q^{(k-1)²/2}` portes `+`. -/
theorem bw_upper_explicit {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {E : Type} [Fintype E] [DecidableEq E] (v : E → W) (t : BTree E) (hv : t.Valid)
    (hc : t.elems = univ) (k : ℕ) (hw : WidthLe (K := K) v k t) :
    ∃ s : ℕ, (s : ℝ) ≤ ((Fintype.card E - 1 : ℕ) : ℝ) * 64 * (Fintype.card K : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / 2) ∧
      ∃ fs, Circ s fs ∧ ∃ f ∈ fs, ∀ w : E → ℝ, 0 ≤ w → f w = fM (K := K) v w := by
  obtain ⟨s, hs, rest⟩ := bw_upper v t hv hc k hw
  refine ⟨s, ?_, rest⟩
  have hs' : (s : ℝ) ≤ ((Fintype.card E - 1 : ℕ) : ℝ) * (σ K (k - 1) : ℝ) ^ 2 := by exact_mod_cast hs
  have hg := galois_sq (K := K) (k - 1)
  have hm : (0 : ℝ) ≤ ((Fintype.card E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (s : ℝ) ≤ ((Fintype.card E - 1 : ℕ) : ℝ) * (σ K (k - 1) : ℝ) ^ 2 := hs'
    _ ≤ ((Fintype.card E - 1 : ℕ) : ℝ) * (64 * (Fintype.card K : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hg hm
    _ = _ := by ring

end MatroidsBranchWidth

#print axioms MatroidsBranchWidth.galois
#print axioms MatroidsBranchWidth.galois_sq
#print axioms MatroidsBranchWidth.bw_upper_explicit
