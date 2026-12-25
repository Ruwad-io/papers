import EffectiveBautin.K_gen

/-!
# Article K — passage des séries analytiques aux polynômes (Lean 4 + Mathlib)

Dans l'article, la fonction de déplacement `D` est une série convergente sur un disque de rayon
`> 1` (`prop:E` : « `D_λ(Rs)` analytique sur `|s| < R'/R` »), et les zéros `α_k, β_k` comptés avec
multiplicité donnent une factorisation `D = Q_j G` avec `G` analytique sur le même disque
(`lem:pairs` : « `G` est analytique car les racines de `Q_j` sont des zéros de `D` d'ordre au moins
égal »). Les fichiers `K_div`/`K_gen` traitent le modèle polynomial. Ici :

* les séries sont des `PowerSeries ℝ` ; « norme `ℓ¹` sur le disque unité fermé `≤ B` » est
  `SB f B : ∀ M, Σ_{k<M} |f_k| ≤ B` ; `L1 f := ∃ B, SB f B` (conséquence de l'analyticité sur un
  disque de rayon `> 1`) ;
* `approx` : pour `D = Q G`, le polynôme `P_N = Q · trunc_N G` vérifie
  `‖P_N - L‖₁ ≤ Σ_{k<N} |D_k - L_k| + ‖Q‖₁ Σ_{N-deg Q ≤ k < N} |G_k|` ;
* `window_small` (tiroirs) : la fenêtre est arbitrairement petite pour des `N` arbitrairement grands ;
* `ser_division_core`, `ser_division_zero_free` : **`prop:division` pour des séries**, avec
  exactement les mêmes constantes que dans le modèle polynomial (passage à la limite `η → 0`) ;
* `ser_eval_ne` : `G` n'a pas de zéro dans le disque unité fermé (somme de la série, réelle ou
  complexe) ; `ser_no_extra_zero`, `ser_count`, `ser_count_R` : comptage des multiplicités ;
* `factor_of_root` : **un zéro `a`, `|a| < 1`, d'une série `ℓ¹` se factorise** : `f = (X - a) g`
  avec `g` dans `ℓ¹` (la « division par les racines » de `lem:pairs`, prouvée) ;
* `transfer` : si la domination a une marge stricte, il existe un polynôme `P = Q·T` satisfaisant
  exactement les hypothèses du modèle polynomial (utilisé pour `thm:main`(3), `thm:hier`).
-/

namespace EffectiveBautin

open Polynomial Finset

namespace Ser

local notation "PS" => PowerSeries ℝ

/-- `ℓ¹` bound on the closed unit disc, by partial sums: `Σ_{k<M} |f_k| ≤ B` for all `M`. -/
def SB (f : PS) (B : ℝ) : Prop := ∀ M, ∑ k ∈ range M, |PowerSeries.coeff k f| ≤ B

/-- Finite `ℓ¹` norm on the closed unit disc. -/
def L1 (f : PS) : Prop := ∃ B, SB f B

lemma SB_nonneg {f : PS} {B : ℝ} (h : SB f B) : 0 ≤ B := by simpa using h 0

lemma sum_abs_coeff_le_nrm (F : ℝ[X]) (s : Finset ℕ) : ∑ k ∈ s, |F.coeff k| ≤ nrm F := by
  calc ∑ k ∈ s, |F.coeff k| = ∑ k ∈ s.filter (· ∈ F.support), |F.coeff k| := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with h
        · rfl
        · simp [Polynomial.notMem_support_iff.mp h]
    _ ≤ ∑ k ∈ F.support, |F.coeff k| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.mp hk).2)
          (fun _ _ _ => abs_nonneg _)

lemma nrm_le_of_coeff_le (F G : ℝ[X]) (h : ∀ k, |F.coeff k| ≤ |G.coeff k|) : nrm F ≤ nrm G :=
  (Finset.sum_le_sum fun k _ => h k).trans (sum_abs_coeff_le_nrm G _)

/-- Splitting the norm at `N`. -/
lemma nrm_le_split (F H : ℝ[X]) (N : ℕ) (h : ∀ k, N ≤ k → |F.coeff k| ≤ |H.coeff k|) :
    nrm F ≤ ∑ k ∈ range N, |F.coeff k| + nrm H := by
  unfold nrm
  rw [← Finset.sum_filter_add_sum_filter_not F.support (· < N)]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ => abs_nonneg _)) ?_
  calc ∑ k ∈ F.support.filter (fun k => ¬ k < N), |F.coeff k|
        ≤ ∑ k ∈ F.support.filter (fun k => ¬ k < N), |H.coeff k| :=
          Finset.sum_le_sum fun k hk => h k (by have := (Finset.mem_filter.mp hk).2; omega)
      _ ≤ nrm H := sum_abs_coeff_le_nrm H _

lemma nrm_trunc (f : PS) (N : ℕ) :
    nrm (PowerSeries.trunc N f) = ∑ k ∈ range N, |PowerSeries.coeff k f| := by
  rw [nrm_eq_of_support_subset _ (range N)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [PowerSeries.coeff_trunc]; simp [Finset.mem_range.mp hk]
  · intro k hk
    rw [Polynomial.mem_support_iff, PowerSeries.coeff_trunc] at hk
    split_ifs at hk with h
    · exact Finset.mem_range.mpr h
    · exact absurd rfl hk

/-- Coefficients below `N` of `P · trunc_N H` are those of `P H`. -/
lemma coeff_mul_trunc (P : ℝ[X]) (H : PS) (N k : ℕ) (hk : k < N) :
    (P * PowerSeries.trunc N H).coeff k = PowerSeries.coeff k ((P : PS) * H) := by
  have h := congrArg (fun F : ℝ[X] => F.coeff k) (PowerSeries.trunc_trunc_mul (n := N) H (P : PS))
  simp only [PowerSeries.coeff_trunc, hk, ite_true] at h
  rw [← Polynomial.coeff_coe, Polynomial.coe_mul, mul_comm, h, mul_comm]

/-- Multiplication by a polynomial is bounded on `ℓ¹`. -/
lemma SB_poly_mul (P : ℝ[X]) (H : PS) (B : ℝ) (hH : SB H B) : SB ((P : PS) * H) (nrm P * B) := by
  intro M
  calc ∑ k ∈ range M, |PowerSeries.coeff k ((P : PS) * H)|
        = ∑ k ∈ range M, |(P * PowerSeries.trunc M H).coeff k| :=
          Finset.sum_congr rfl fun k hk => by rw [coeff_mul_trunc P H M k (Finset.mem_range.mp hk)]
    _ ≤ nrm (P * PowerSeries.trunc M H) := sum_abs_coeff_le_nrm _ _
    _ ≤ nrm P * nrm (PowerSeries.trunc M H) := nrm_mul_le _ _
    _ ≤ nrm P * B := by
        rw [nrm_trunc]; exact mul_le_mul_of_nonneg_left (hH M) (nrm_nonneg P)

lemma L1_poly_mul (P : ℝ[X]) (H : PS) (hH : L1 H) : L1 ((P : PS) * H) :=
  let ⟨B, hB⟩ := hH; ⟨_, SB_poly_mul P H B hB⟩

/-- **Approximation by polynomials.** If `D = Q G`, `deg Q ≤ N` and `L` has degree `< N`, then
`‖Q · trunc_N G - L‖₁ ≤ Σ_{k<N} |D_k - L_k| + ‖Q‖₁ Σ_{N - deg Q ≤ k < N} |G_k|`. -/
theorem approx (Q L : ℝ[X]) (D G : PS) (hDQ : D = (Q : PS) * G) (N : ℕ)
    (hN : Q.natDegree ≤ N) (hL : ∀ k, N ≤ k → L.coeff k = 0) :
    nrm (Q * PowerSeries.trunc N G - L) ≤
      ∑ k ∈ range N, |PowerSeries.coeff k D - L.coeff k| +
        nrm Q * ∑ k ∈ Ico (N - Q.natDegree) N, |PowerSeries.coeff k G| := by
  set d := Q.natDegree
  set W : ℝ[X] := PowerSeries.trunc N G - PowerSeries.trunc (N - d) G with hW
  have hW0 : ∀ k, (Q * PowerSeries.trunc (N - d) G).coeff k = 0 ∨ k < N := by
    intro k
    by_cases hk : k < N
    · exact Or.inr hk
    left
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : d < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
    · rw [PowerSeries.coeff_trunc, if_neg (by omega), mul_zero]
  have hcoef : ∀ k, N ≤ k → (Q * PowerSeries.trunc N G - L).coeff k = (Q * W).coeff k := by
    intro k hk
    have h0 := (hW0 k).resolve_right (by omega)
    rw [Polynomial.coeff_sub, hL k hk, sub_zero, hW, mul_sub, Polynomial.coeff_sub, h0, sub_zero]
  calc nrm (Q * PowerSeries.trunc N G - L)
      ≤ ∑ k ∈ range N, |(Q * PowerSeries.trunc N G - L).coeff k| + nrm (Q * W) :=
        nrm_le_split _ _ N fun k hk => by rw [hcoef k hk]
    _ ≤ ∑ k ∈ range N, |PowerSeries.coeff k D - L.coeff k| + nrm Q * nrm W := by
        refine add_le_add (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) (nrm_mul_le _ _)
        rw [Polynomial.coeff_sub, coeff_mul_trunc Q G N k (Finset.mem_range.mp hk), hDQ]
    _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_eq ?_) (nrm_nonneg Q))
        rw [nrm_eq_of_support_subset W (Ico (N - d) N)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have := Finset.mem_Ico.mp hk
          rw [hW, Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
            if_pos this.2, if_neg (by omega), sub_zero]
        · intro k hk
          rw [Polynomial.mem_support_iff, hW, Polynomial.coeff_sub, PowerSeries.coeff_trunc,
            PowerSeries.coeff_trunc] at hk
          rw [Finset.mem_Ico]
          by_contra hc
          apply hk
          by_cases h1 : k < N
          · rw [if_pos h1, if_pos (by omega), sub_self]
          · rw [if_neg h1, if_neg (by omega), sub_zero]

lemma sum_windows (f : ℕ → ℝ) (d T K : ℕ) :
    ∑ t ∈ range K, ∑ k ∈ Ico (d * (T + t)) (d * (T + t + 1)), f k =
      ∑ k ∈ Ico (d * T) (d * (T + K)), f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, ← add_assoc,
      Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_left d (by omega))
        (Nat.mul_le_mul_left d (by omega))]

/-- **Pigeonhole**: windows of length `d` of an `ℓ¹` series are arbitrarily small, arbitrarily far. -/
theorem window_small (g : PS) (B : ℝ) (hg : SB g B) (d T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, T ≤ N ∧ d ≤ N ∧ ∑ k ∈ Ico (N - d) N, |PowerSeries.coeff k g| ≤ ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨T, le_rfl, Nat.zero_le _, by simp; exact hε.le⟩
  set K := ⌈B / ε⌉₊ + 1
  have hK : (0 : ℕ) < K := Nat.succ_pos _
  have hKB : B ≤ ∑ _t ∈ range K, ε := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : B / ε ≤ ⌈B / ε⌉₊ := Nat.le_ceil _
    have h2 : (K : ℝ) = ⌈B / ε⌉₊ + 1 := by simp [K]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  have hsum : ∑ t ∈ range K, ∑ k ∈ Ico (d * (T + t)) (d * (T + t + 1)),
      |PowerSeries.coeff k g| ≤ ∑ _t ∈ range K, ε := by
    rw [sum_windows]
    refine le_trans ?_ hKB
    refine le_trans ?_ (hg (d * (T + K)))
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega) (fun _ _ _ => abs_nonneg _)
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hK.ne') hsum
  refine ⟨d * (T + t + 1), by nlinarith, by nlinarith, ?_⟩
  have : d * (T + t + 1) - d = d * (T + t) := by rw [Nat.mul_succ]; omega
  rw [this]; exact ht

lemma le_of_forall_eta {y b c η₀ : ℝ} (hη₀ : 0 < η₀) (hc : 0 ≤ c)
    (h : ∀ η, 0 < η → η < η₀ → y ≤ b + η * c) : y ≤ b := by
  by_contra hyb
  push Not at hyb
  set η := min (η₀ / 2) ((y - b) / (2 * (c + 1)))
  have hη : 0 < η := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have h1 := h η hη (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have h2 : η * c ≤ (y - b) / (2 * (c + 1)) * c :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hc
  have h3 : (y - b) / (2 * (c + 1)) * c < y - b := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-- Coefficients of `V = G - c`. -/
noncomputable def vco (G : PS) (c : ℝ) (j : ℕ) : ℝ :=
  PowerSeries.coeff j G - if j = 0 then c else 0

lemma coeff_zero_polymul (Q : ℝ[X]) (G : PS) :
    PowerSeries.coeff 0 ((Q : PS) * G) = Q.eval 0 * PowerSeries.coeff 0 G := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_mul]
  simp

lemma eval_zero_trunc (G : PS) (N : ℕ) (hN : 0 < N) :
    (PowerSeries.trunc N G).eval 0 = PowerSeries.coeff 0 G := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc, if_pos hN]

/-- **Core of `prop:division` for series** (same constants as the polynomial `division_core`).
`D = Q G` with `G ∈ ℓ¹`, `D - Σ l_i s^{ki}` of `ℓ¹` norm `≤ Σ e_i A_i`, … Conclusion: `A_{n+1} > 0`
and every partial sum of `‖V‖₁`, `V = G - l_{n+1}`, satisfies `‖V‖ (1-δ-κ) ≤ (e_*δ+e_{n+1}+κ)A_{n+1}`.
The only extra hypothesis compared with the polynomial case is `e_* < 1` (instead of `≤ 1`). -/
theorem ser_division_core (k n : ℕ) (hk : 0 < k) (l e : ℕ → ℝ) (es δ p : ℝ) (D G : PS)
    (Q : ℝ[X])
    (hD : SB (D - (lead k (n + 1) l : PS)) (∑ i ∈ range (n + 2), e i * |l i|))
    (hes : ∀ i, 0 < i → i ≤ n → e i ≤ es) (hes0 : 0 ≤ es) (hes1 : es < 1)
    (hQ : nrm (Q - X ^ (k * (n + 1))) ≤ δ)
    (hQdeg : ∀ j, k * (n + 1) ≤ j → (Q - X ^ (k * (n + 1))).coeff j = 0)
    (hQ0 : |Q.eval 0| ≤ p ^ (n + 1)) (hp : 0 ≤ p)
    (hDQ : D = (Q : PS) * G) (hG : L1 G) (hD0 : |l 0| ≤ |PowerSeries.coeff 0 D|)
    (hDne : D ≠ 0) (hden : 0 < 1 - δ - max (e 0 - es) 0 * p ^ (n + 1)) :
    0 < |l (n + 1)| ∧ ∀ M, (∑ j ∈ range M, |vco G (l (n + 1)) j|) *
      (1 - δ - max (e 0 - es) 0 * p ^ (n + 1)) ≤
      (es * δ + e (n + 1) + max (e 0 - es) 0 * p ^ (n + 1)) * |l (n + 1)| := by
  obtain ⟨BG, hBG⟩ := hG
  set m := k * (n + 1) with hm
  set S := ∑ i ∈ range (n + 2), |l i| with hS
  set κ := max (e 0 - es) 0 * p ^ (n + 1) with hκ
  have hδ0 : 0 ≤ δ := (nrm_nonneg _).trans hQ
  have hQm : Q.coeff m = 1 := by
    have := hQdeg m le_rfl
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self] at this; linarith
  have hQne : Q ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at hQm; exact zero_ne_one hQm
  have hGne : G ≠ 0 := fun h => hDne (by rw [hDQ, h, mul_zero])
  obtain ⟨j0, hj0⟩ : ∃ j, PowerSeries.coeff j G ≠ 0 := by
    by_contra h; push Not at h; exact hGne (PowerSeries.ext fun j => by simpa using h j)
  have hS0 : 0 < S := by
    rcases (Finset.sum_nonneg (fun i _ => abs_nonneg (l i)) : 0 ≤ S).lt_or_eq with h | h
    · exact h
    exfalso
    have hl : ∀ i ∈ range (n + 2), l i = 0 := fun i hi => abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (l i))).mp h.symm i hi)
    have hlead : lead k (n + 1) l = 0 := by
      rw [lead]; exact Finset.sum_eq_zero fun i hi => by rw [hl i hi, C_0, zero_mul]
    have hB0 : ∑ i ∈ range (n + 2), e i * |l i| = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hl i hi, abs_zero, mul_zero]
    rw [hlead, hB0, Polynomial.coe_zero, sub_zero] at hD
    apply hDne
    ext j
    have h2 : |PowerSeries.coeff j D| ≤ 0 := le_trans (Finset.single_le_sum
      (f := fun i => |PowerSeries.coeff i D|) (fun i _ => abs_nonneg _)
      (Finset.self_mem_range_succ j)) (hD (j + 1))
    simpa using abs_nonpos_iff.mp h2
  have key : ∀ η, 0 < η → η < 1 - es → ∀ M, 0 < |l (n + 1)| ∧
      (∑ j ∈ range M, |vco G (l (n + 1)) j|) * (1 - δ - κ) ≤
        (es * δ + e (n + 1) + κ) * |l (n + 1)| + η * ((δ + 1) * |l (n + 1)|) := by
    intro η hη hη1 M
    have hQn := nrm_nonneg Q
    obtain ⟨N, hTN, hdN, hwin⟩ := window_small G BG hBG Q.natDegree
      (M + j0 + 1 + k * (n + 2)) (η * S / (nrm Q + 1)) (by positivity)
    set P := Q * PowerSeries.trunc N G with hP
    have hLN : ∀ j, N ≤ j → (lead k (n + 1) l).coeff j = 0 := fun j hj =>
      lead_coeff_ge k (n + 1) hk l j (by nlinarith)
    have hap := approx Q (lead k (n + 1) l) D G hDQ N hdN hLN
    have hE' : nrm (P - lead k (n + 1) l) ≤ ∑ i ∈ range (n + 2), (e i + η) * |l i| := by
      have h1 : ∑ j ∈ range N, |PowerSeries.coeff j D - (lead k (n + 1) l).coeff j| ≤
          ∑ i ∈ range (n + 2), e i * |l i| := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hD N)
        rw [map_sub, Polynomial.coeff_coe]
      have h2 : nrm Q * ∑ j ∈ Ico (N - Q.natDegree) N, |PowerSeries.coeff j G| ≤ η * S := by
        calc nrm Q * ∑ j ∈ Ico (N - Q.natDegree) N, |PowerSeries.coeff j G|
            ≤ nrm Q * (η * S / (nrm Q + 1)) := mul_le_mul_of_nonneg_left hwin hQn
          _ ≤ η * S := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith)]
              nlinarith [mul_pos hη hS0]
      have h3 : ∑ i ∈ range (n + 2), (e i + η) * |l i| =
          ∑ i ∈ range (n + 2), e i * |l i| + η * S := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h3]; linarith
    have hD0' : |l 0| ≤ |P.eval 0| := by
      rw [hP, Polynomial.eval_mul, eval_zero_trunc G N (by omega), ← coeff_zero_polymul, ← hDQ]
      exact hD0
    have hPne : P ≠ 0 := by
      refine mul_ne_zero hQne fun h => hj0 ?_
      have := congrArg (fun F : ℝ[X] => F.coeff j0) h
      simp only [PowerSeries.coeff_trunc, Polynomial.coeff_zero] at this
      rwa [if_pos (by omega)] at this
    have hκ' : max (e 0 + η - (es + η)) 0 * p ^ (n + 1) = κ := by
      rw [hκ, show e 0 + η - (es + η) = e 0 - es by ring]
    obtain ⟨hpos, hb⟩ := division_core k n hk l (fun i => e i + η) (es + η) δ p P
      (P - lead k (n + 1) l) Q (PowerSeries.trunc N G) (by ring) hE'
      (fun i hi hin => by have := hes i hi hin; linarith) (by linarith) (by linarith)
      hQ hQdeg hQ0 hp rfl hD0' hPne (by rw [hκ']; exact hden)
    rw [hκ'] at hb
    refine ⟨hpos, ?_⟩
    have hsum : ∑ j ∈ range M, |vco G (l (n + 1)) j| ≤
        nrm (PowerSeries.trunc N G - C (l (n + 1))) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (sum_abs_coeff_le_nrm _ _)
      have hjN : j < N := by have := Finset.mem_range.mp hj; omega
      rw [vco, Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hjN, Polynomial.coeff_C]
    have hden' : 0 ≤ 1 - δ - κ := hden.le
    calc (∑ j ∈ range M, |vco G (l (n + 1)) j|) * (1 - δ - κ)
        ≤ nrm (PowerSeries.trunc N G - C (l (n + 1))) * (1 - δ - κ) :=
          mul_le_mul_of_nonneg_right hsum hden'
      _ ≤ ((es + η) * δ + (e (n + 1) + η) + κ) * |l (n + 1)| := hb
      _ = _ := by ring
  have hη0 : 0 < (1 - es) / 2 := by linarith
  refine ⟨(key _ hη0 (by linarith) 0).1, fun M => ?_⟩
  exact le_of_forall_eta (by linarith : (0 : ℝ) < 1 - es)
    (mul_nonneg (by linarith) (abs_nonneg _)) fun η hη hη1 => (key η hη hη1 M).2

/-- **`prop:division` for series**: with `F = (e_*δ+e_{n+1}+κ)/(1-δ-κ) < 1`: `A_{n+1} > 0`,
`‖G - l_{n+1}‖₁ ≤ F A_{n+1}` (all partial sums), `G(0)` has the sign of `l_{n+1}`, and
`A₀ ≤ (1+F) p^{n+1} A_{n+1}`. -/
theorem ser_division_zero_free (k n : ℕ) (hk : 0 < k) (l e : ℕ → ℝ) (es δ p : ℝ) (D G : PS)
    (Q : ℝ[X])
    (hD : SB (D - (lead k (n + 1) l : PS)) (∑ i ∈ range (n + 2), e i * |l i|))
    (hes : ∀ i, 0 < i → i ≤ n → e i ≤ es) (hes0 : 0 ≤ es) (hes1 : es < 1)
    (hQ : nrm (Q - X ^ (k * (n + 1))) ≤ δ)
    (hQdeg : ∀ j, k * (n + 1) ≤ j → (Q - X ^ (k * (n + 1))).coeff j = 0)
    (hQ0 : |Q.eval 0| ≤ p ^ (n + 1)) (hp : 0 ≤ p)
    (hDQ : D = (Q : PS) * G) (hG : L1 G) (hD0 : |l 0| ≤ |PowerSeries.coeff 0 D|)
    (hDne : D ≠ 0) (hden : 0 < 1 - δ - max (e 0 - es) 0 * p ^ (n + 1)) (F : ℝ)
    (hF : (es * δ + e (n + 1) + max (e 0 - es) 0 * p ^ (n + 1)) /
      (1 - δ - max (e 0 - es) 0 * p ^ (n + 1)) ≤ F) (hF1 : F < 1) :
    0 < |l (n + 1)| ∧ (∀ M, ∑ j ∈ range M, |vco G (l (n + 1)) j| ≤ F * |l (n + 1)|) ∧
    0 < l (n + 1) * PowerSeries.coeff 0 G ∧ |l 0| ≤ (1 + F) * p ^ (n + 1) * |l (n + 1)| := by
  obtain ⟨hpos, hcore⟩ := ser_division_core k n hk l e es δ p D G Q hD hes hes0 hes1 hQ hQdeg hQ0
    hp hDQ hG hD0 hDne hden
  set A := |l (n + 1)|
  set den := 1 - δ - max (e 0 - es) 0 * p ^ (n + 1)
  have hnum : es * δ + e (n + 1) + max (e 0 - es) 0 * p ^ (n + 1) ≤ F * den := by
    rwa [div_le_iff₀ hden] at hF
  have hV : ∀ M, ∑ j ∈ range M, |vco G (l (n + 1)) j| ≤ F * A := fun M => by
    have h1 := hcore M
    have h2 : (es * δ + e (n + 1) + max (e 0 - es) 0 * p ^ (n + 1)) * A ≤ F * den * A :=
      mul_le_mul_of_nonneg_right hnum (abs_nonneg _)
    by_contra h
    push Not at h
    have : F * A * den < (∑ j ∈ range M, |vco G (l (n + 1)) j|) * den :=
      mul_lt_mul_of_pos_right h hden
    linarith
  have h0 := hV 1
  simp only [Finset.sum_range_one, vco, if_true] at h0
  have hFA : F * A < A := by nlinarith
  have hg0 : |PowerSeries.coeff 0 G - l (n + 1)| < |l (n + 1)| := lt_of_le_of_lt h0 hFA
  refine ⟨hpos, hV, ?_, ?_⟩
  · rcases lt_trichotomy (l (n + 1)) 0 with h | h | h
    · rw [abs_of_neg h, abs_lt] at hg0; nlinarith
    · simp [A, h] at hpos
    · rw [abs_of_pos h, abs_lt] at hg0; nlinarith
  · have hD0' : |PowerSeries.coeff 0 D| = |Q.eval 0| * |PowerSeries.coeff 0 G| := by
      rw [hDQ, coeff_zero_polymul, abs_mul]
    have hg : |PowerSeries.coeff 0 G| ≤ (1 + F) * A := by
      have := abs_sub_abs_le_abs_sub (PowerSeries.coeff 0 G) (l (n + 1)); linarith
    calc |l 0| ≤ |Q.eval 0| * |PowerSeries.coeff 0 G| := hD0.trans hD0'.le
      _ ≤ p ^ (n + 1) * ((1 + F) * A) :=
          mul_le_mul hQ0 hg (abs_nonneg _) (pow_nonneg hp _)
      _ = _ := by ring

lemma summable_abs_of_SB (f : PS) (B : ℝ) (h : SB f B) :
    Summable (fun j => |PowerSeries.coeff j f|) :=
  summable_of_sum_range_le (fun _ => abs_nonneg _) h

lemma summable_abs_vco (G : PS) (c F : ℝ) (hV : ∀ M, ∑ j ∈ range M, |vco G c j| ≤ F * |c|) :
    Summable (fun j => |vco G c j|) :=
  summable_of_sum_range_le (fun _ => abs_nonneg _) hV

/-- **`G` has no zero in the closed unit disc** (real or complex `z`, value of the series):
if `‖G - c‖₁ ≤ F|c|`, `F < 1`, `c ≠ 0`, then `Σ G_j z^j` converges and is `≠ 0` for `‖z‖ ≤ 1`. -/
theorem ser_eval_ne {𝕜 : Type*} [RCLike 𝕜] (G : PS) (c F : ℝ) (hc : 0 < |c|) (hF : F < 1)
    (hV : ∀ M, ∑ j ∈ range M, |vco G c j| ≤ F * |c|) (z : 𝕜) (hz : ‖z‖ ≤ 1) :
    Summable (fun j => ((PowerSeries.coeff j G : ℝ) : 𝕜) * z ^ j) ∧
      ∑' j, ((PowerSeries.coeff j G : ℝ) : 𝕜) * z ^ j ≠ 0 := by
  have hsv := summable_abs_vco G c F hV
  have hzj : ∀ j : ℕ, ‖z ^ j‖ ≤ 1 := fun j => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hterm : ∀ j, ((PowerSeries.coeff j G : ℝ) : 𝕜) * z ^ j =
      (vco G c j : 𝕜) * z ^ j + (if j = 0 then (c : 𝕜) else 0) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [vco]
    · simp [vco, hj.ne']
  have hbv : ∀ j, ‖(vco G c j : 𝕜) * z ^ j‖ ≤ |vco G c j| := fun j => by
    rw [norm_mul, RCLike.norm_ofReal]
    exact mul_le_of_le_one_right (abs_nonneg _) (hzj j)
  have hs1 : Summable (fun j => (vco G c j : 𝕜) * z ^ j) := Summable.of_norm_bounded hsv hbv
  have hs2 : Summable (fun j : ℕ => if j = 0 then (c : 𝕜) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => by simp at hj; simp [hj]
  have hsum : Summable (fun j => ((PowerSeries.coeff j G : ℝ) : 𝕜) * z ^ j) := by
    simp_rw [hterm]; exact hs1.add hs2
  refine ⟨hsum, ?_⟩
  have hval : ∑' j, ((PowerSeries.coeff j G : ℝ) : 𝕜) * z ^ j =
      ∑' j, (vco G c j : 𝕜) * z ^ j + c := by
    simp_rw [hterm]; rw [hs1.tsum_add hs2, tsum_ite_eq]
  have hnv : ‖∑' j, (vco G c j : 𝕜) * z ^ j‖ ≤ F * |c| := by
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbv hsv)).trans ?_
    refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun M => ?_
    exact (Finset.sum_le_sum fun j _ => hbv j).trans (hV M)
  rw [hval]
  intro h0
  have : ‖(c : 𝕜)‖ ≤ F * |c| := by
    have := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_neg] at this; rw [this]; exact hnv
  rw [RCLike.norm_ofReal] at this
  nlinarith

/-- **No further zero** (proof of the counts): if `G = (X - a) K` with `K ∈ ℓ¹`, `|a| ≤ 1`, then
`‖G - c‖₁ ≤ F|c|` with `F < 1`, `c ≠ 0` is impossible. -/
theorem ser_no_extra_zero (G K : PS) (a c F : ℝ) (hc : 0 < |c|) (hF : F < 1)
    (hV : ∀ M, ∑ j ∈ range M, |vco G c j| ≤ F * |c|) (hK : L1 K) (ha : |a| ≤ 1)
    (hGK : G = (PowerSeries.X - PowerSeries.C a) * K) : False := by
  obtain ⟨BK, hBK⟩ := hK
  have hc0 : PowerSeries.coeff 0 G = -(a * PowerSeries.coeff 0 K) := by
    rw [hGK, sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul]; ring
  have hcs : ∀ j, PowerSeries.coeff (j + 1) G =
      PowerSeries.coeff j K - a * PowerSeries.coeff (j + 1) K := by
    intro j
    rw [hGK, sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
  have htel : ∀ M, ∑ j ∈ range (M + 1), PowerSeries.coeff j G * a ^ j =
      -(PowerSeries.coeff M K * a ^ (M + 1)) := by
    intro M
    induction M with
    | zero => simp [hc0]; ring
    | succ M ih => rw [Finset.sum_range_succ, ih, hcs]; ring
  set ε := (1 - F) * |c| / 2
  have hε : 0 < ε := by have : 0 < 1 - F := by linarith
                        positivity
  obtain ⟨N, -, hN1, hwin⟩ := window_small K BK hBK 1 0 ε hε
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.Ico_succ_singleton, Finset.sum_singleton] at hwin
  have hsplit : c = ∑ j ∈ range (M + 1), PowerSeries.coeff j G * a ^ j -
      ∑ j ∈ range (M + 1), vco G c j * a ^ j := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ j ∈ range (M + 1), PowerSeries.coeff j G * a ^ j - vco G c j * a ^ j =
        if j = 0 then c else 0 := fun j _ => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [vco]
      · simp [vco, hj.ne']
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']; simp
  have h1 : |∑ j ∈ range (M + 1), vco G c j * a ^ j| ≤ F * |c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (hV _))
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
  have h2 : |PowerSeries.coeff M K * a ^ (M + 1)| ≤ ε := by
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)).trans hwin
  rw [htel] at hsplit
  have h3 : |c| ≤ ε + F * |c| := by
    calc |c| = |-(PowerSeries.coeff M K * a ^ (M + 1)) -
          ∑ j ∈ range (M + 1), vco G c j * a ^ j| := by rw [← hsplit]
      _ ≤ |PowerSeries.coeff M K * a ^ (M + 1)| + |∑ j ∈ range (M + 1), vco G c j * a ^ j| := by
          refine (abs_sub _ _).trans ?_; rw [abs_neg]
      _ ≤ ε + F * |c| := add_le_add h2 h1
  have : ε < (1 - F) * |c| := by
    have : 0 < (1 - F) * |c| := mul_pos (by linarith) hc
    simp only [ε]; linarith
  linarith

/-- Extracting one more root factor in `ℓ¹`. -/
lemma extra_factor (P S : ℝ[X]) (a : ℝ) (D G H : PS) (hP : P ≠ 0) (hDQ : D = (P : PS) * G)
    (hDH : D = ((P * (X - C a) * S : ℝ[X]) : PS) * H) (hH : L1 H) :
    ∃ K, L1 K ∧ G = (PowerSeries.X - PowerSeries.C a) * K := by
  refine ⟨((S : ℝ[X]) : PS) * H, L1_poly_mul S H hH, ?_⟩
  have hP' : (P : PS) ≠ 0 := fun h => hP (Polynomial.coe_eq_zero_iff.mp h)
  apply mul_left_cancel₀ hP'
  rw [← hDQ, hDH]
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  ring

/-- **Counting for series** (pairs of roots, `thm:main`(1), `thm:radius`(1)). -/
theorem ser_count (α β : ℕ → ℝ) (n m : ℕ) (D G H : PS) (c F : ℝ) (hc : 0 < |c|) (hF : F < 1)
    (hDQ : D = (Qprod α β n : PS) * G) (hV : ∀ M, ∑ j ∈ range M, |vco G c j| ≤ F * |c|)
    (hα : ∀ i, |α i| ≤ 1) (hH : L1 H) (hm : D = (Qprod α β m : PS) * H) : m ≤ n := by
  by_contra hlt
  push Not at hlt
  have hfac : Qprod α β m = Qprod α β n * (X - C (α n)) *
      ((X - C (β n)) * ∏ i ∈ Ico (n + 1) m, ((X - C (α i)) * (X - C (β i)))) := by
    rw [Qprod, ← Finset.prod_range_mul_prod_Ico _ (show n + 1 ≤ m by omega), ← Qprod, Qprod_succ]
    ring
  rw [hfac] at hm
  obtain ⟨K, hK, hGK⟩ := extra_factor _ _ _ D G H (Qprod_ne_zero α β n) hDQ hm hH
  exact ser_no_extra_zero G K (α n) c F hc hF hV hK (hα n) hGK

/-- **Counting for series** (simple roots `τ_k`, `thm:cubic`). -/
theorem ser_count_R (t : ℕ → ℝ) (n m : ℕ) (D G H : PS) (c F : ℝ) (hc : 0 < |c|) (hF : F < 1)
    (hDQ : D = (Rprod t n : PS) * G) (hV : ∀ M, ∑ j ∈ range M, |vco G c j| ≤ F * |c|)
    (ht : ∀ i, |t i| ≤ 1) (hH : L1 H) (hm : D = (Rprod t m : PS) * H) : m ≤ n := by
  by_contra hlt
  push Not at hlt
  have hfac : Rprod t m = Rprod t n * (X - C (t n)) * ∏ i ∈ Ico (n + 1) m, (X - C (t i)) := by
    rw [Rprod, ← Finset.prod_range_mul_prod_Ico _ (show n + 1 ≤ m by omega), ← Rprod, Rprod_succ]
  rw [hfac] at hm
  obtain ⟨K, hK, hGK⟩ := extra_factor _ _ _ D G H (Rprod_monic t n).ne_zero hDQ hm hH
  exact ser_no_extra_zero G K (t n) c F hc hF hV hK (ht n) hGK

/-! ### Values of the series, product with a polynomial -/

/-- Value of the series at a real point (sum of the series). -/
noncomputable def sval (f : PS) (s : ℝ) : ℝ := ∑' j, PowerSeries.coeff j f * s ^ j

lemma summable_sval (f : PS) (hf : L1 f) (s : ℝ) (hs : |s| ≤ 1) :
    Summable (fun j => ‖PowerSeries.coeff j f * s ^ j‖) := by
  obtain ⟨B, hB⟩ := hf
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (summable_abs_of_SB f B hB)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)

/-- `(Q G)(s) = Q(s) G(s)` for `G ∈ ℓ¹`, `|s| ≤ 1`. -/
theorem hasSum_polymul (Q : ℝ[X]) (G : PS) (hG : L1 G) (s : ℝ) (hs : |s| ≤ 1) :
    HasSum (fun j => PowerSeries.coeff j ((Q : PS) * G) * s ^ j) (Q.eval s * sval G s) := by
  set f : ℕ → ℝ := fun i => Q.coeff i * s ^ i
  set g : ℕ → ℝ := fun j => PowerSeries.coeff j G * s ^ j
  have hf0 : ∀ i ∉ range (Q.natDegree + 1), f i = 0 := fun i hi => by
    simp only [f, Finset.mem_range, not_lt] at hi ⊢
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hfs : Summable (fun i => ‖f i‖) :=
    summable_of_ne_finset_zero (s := range (Q.natDegree + 1)) fun i hi => by rw [hf0 i hi, norm_zero]
  have hgs : Summable (fun j => ‖g j‖) := summable_sval G hG s hs
  have htf : ∑' i, f i = Q.eval s := by
    rw [tsum_eq_sum hf0, Polynomial.eval_eq_sum_range]
  have hterm : ∀ n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2 =
      PowerSeries.coeff n ((Q : PS) * G) * s ^ n := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    simp only [f, g, Polynomial.coeff_coe]
    rw [← hkl, pow_add]; ring
  have hsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hfs hgs).of_norm
  simp_rw [hterm] at hsum
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfs hgs
  simp_rw [hterm] at this
  rw [htf] at this
  show HasSum _ (Q.eval s * ∑' n, g n)
  rw [this]
  exact hsum.hasSum

/-! ### Zeros give factors (`lem:pairs`: « `G` is analytic ») -/

/-- **Factor theorem in `ℓ¹`**: if `f ∈ ℓ¹` vanishes at `a`, `|a| < 1` (`Σ f_j a^j = 0`), then
`f = (X - a) g` with `g ∈ ℓ¹` (`‖g‖₁ ≤ ‖f‖₁/(1-|a|)`). -/
theorem factor_of_root (f : PS) (B : ℝ) (hf : SB f B) (a : ℝ) (ha : |a| < 1)
    (h0 : HasSum (fun j => PowerSeries.coeff j f * a ^ j) 0) :
    ∃ g, SB g (B / (1 - |a|)) ∧ f = (PowerSeries.X - PowerSeries.C a) * g := by
  have hB0 := SB_nonneg hf
  have h1a : 0 < 1 - |a| := by linarith
  rcases eq_or_ne a 0 with rfl | ha0
  · -- `a = 0`: `f₀ = 0`, `g = f / X`
    have hf0 : PowerSeries.coeff 0 f = 0 := by
      have := h0.tsum_eq
      rw [tsum_eq_single 0 (fun j hj => by simp [zero_pow hj])] at this
      simpa using this
    refine ⟨PowerSeries.mk fun j => PowerSeries.coeff (j + 1) f, fun M => ?_, ?_⟩
    · simp only [PowerSeries.coeff_mk, abs_zero, sub_zero, div_one]
      have := hf (M + 1)
      rw [Finset.sum_range_succ'] at this
      linarith [abs_nonneg (PowerSeries.coeff 0 f)]
    · ext j
      rcases j with _ | j
      · simp [hf0]
      · simp [PowerSeries.coeff_succ_X_mul]
  -- `a ≠ 0`: `g_k = -(Σ_{j ≤ k} f_j a^j) / a^{k+1}`
  set S : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), PowerSeries.coeff j f * a ^ j with hS
  have haa : 0 < |a| := abs_pos.mpr ha0
  refine ⟨PowerSeries.mk fun k => -S k / a ^ (k + 1), fun M => ?_, ?_⟩
  · simp only [PowerSeries.coeff_mk]
    -- `T_k = Σ_{i < L-k} |f_{k+1+i}| |a|^i`
    set T : ℕ → ℕ → ℝ := fun L k =>
      ∑ i ∈ range (L - k), |PowerSeries.coeff (k + 1 + i) f| * |a| ^ i with hT
    have hT0 : ∀ L k, 0 ≤ T L k := fun L k =>
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)
    have hTrec : ∀ L k, k < L → T L k = |PowerSeries.coeff (k + 1) f| + |a| * T L (k + 1) := by
      intro L k hk
      simp only [hT]
      rw [show L - k = (L - (k + 1)) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show k + 1 + (i + 1) = k + 1 + 1 + i by ring, pow_succ]; ring
    have hU : ∀ L, ∑ k ∈ range (L + 1), T L k ≤ B / (1 - |a|) := by
      intro L
      set U := ∑ k ∈ range (L + 1), T L k
      have hTL : T L L = 0 := by simp [hT]
      have e1 : U = ∑ k ∈ range L, T L k := by
        simp only [U]; rw [Finset.sum_range_succ, hTL, add_zero]
      have e2 : ∑ k ∈ range L, T L k = ∑ k ∈ range L, |PowerSeries.coeff (k + 1) f| +
          |a| * ∑ k ∈ range L, T L (k + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk => hTrec L k (Finset.mem_range.mp hk)
      have e3 : ∑ k ∈ range L, T L (k + 1) ≤ U := by
        simp only [U]; rw [Finset.sum_range_succ']; linarith [hT0 L 0]
      have e4 : ∑ k ∈ range L, |PowerSeries.coeff (k + 1) f| ≤ B := by
        have := hf (L + 1); rw [Finset.sum_range_succ'] at this
        linarith [abs_nonneg (PowerSeries.coeff 0 f)]
      have : U * (1 - |a|) ≤ B := by nlinarith [mul_le_mul_of_nonneg_left e3 haa.le]
      rwa [le_div_iff₀ h1a]
    -- `|S_k - S_L| ≤ |a|^{k+1} T_L(k)` for `k ≤ L`
    have hdiff : ∀ L k, k ≤ L → |S k - S L| / |a| ^ (k + 1) ≤ T L k := by
      intro L k hk
      have hSL : S L - S k = ∑ i ∈ range (L - k), PowerSeries.coeff (k + 1 + i) f * a ^ (k + 1 + i) := by
        simp only [hS]
        rw [show L + 1 = (k + 1) + (L - k) by omega, Finset.sum_range_add]
        ring
      rw [abs_sub_comm, hSL, div_le_iff₀ (pow_pos haa _)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp only [hT, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_pow, pow_add]; ring
    -- limit `L → ∞`
    have hlim : Filter.Tendsto (fun L => S L) Filter.atTop (nhds 0) := by
      have := h0.tendsto_sum_nat
      exact this.comp (Filter.tendsto_add_atTop_nat 1)
    set φ : ℝ → ℝ := fun y => ∑ k ∈ range M, |S k - y| / |a| ^ (k + 1)
    have hφ : Continuous φ := by
      simp only [φ]; fun_prop
    have hlimφ : Filter.Tendsto (fun L => φ (S L)) Filter.atTop (nhds (φ 0)) :=
      (hφ.tendsto 0).comp hlim
    have hbound : ∀ᶠ L in Filter.atTop, φ (S L) ≤ B / (1 - |a|) := by
      refine Filter.eventually_atTop.mpr ⟨M, fun L hL => ?_⟩
      calc φ (S L) ≤ ∑ k ∈ range M, T L k :=
            Finset.sum_le_sum fun k hk => hdiff L k (by have := Finset.mem_range.mp hk; omega)
        _ ≤ ∑ k ∈ range (L + 1), T L k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
              fun k _ _ => hT0 L k
        _ ≤ _ := hU L
    have := le_of_tendsto hlimφ hbound
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
    simp only [sub_zero, abs_div, abs_neg, abs_pow]
  · ext k
    rcases k with _ | k
    · simp only [sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk, hS]
      field_simp
      simp; ring
    · simp only [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk, hS]
      rw [Finset.sum_range_succ _ (k + 1)]
      field_simp
      ring

/-! ### Transfer to the polynomial model when the domination has a strict margin -/

/-- If `D = Q G` (`G ∈ ℓ¹`) and `‖D - L‖₁ ≤ B < B'`, then for arbitrarily large `N` the polynomial
`P_N = Q · trunc_N G` satisfies `‖P_N - L‖₁ ≤ B'`. -/
theorem transfer (Q L : ℝ[X]) (D G : PS) (hDQ : D = (Q : PS) * G) (hG : L1 G) (B B' : ℝ)
    (hB : SB (D - (L : PS)) B) (hBB : B < B') (T : ℕ) :
    ∃ N, T ≤ N ∧ nrm (Q * PowerSeries.trunc N G - L) ≤ B' := by
  obtain ⟨BG, hBG⟩ := hG
  have hQn := nrm_nonneg Q
  obtain ⟨N, hTN, hdN, hwin⟩ := window_small G BG hBG Q.natDegree (T + L.natDegree + 1)
    ((B' - B) / (nrm Q + 1)) (div_pos (by linarith) (by linarith))
  refine ⟨N, by omega, ?_⟩
  have hLN : ∀ k, N ≤ k → L.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hap := approx Q L D G hDQ N hdN hLN
  have h1 : ∑ j ∈ range N, |PowerSeries.coeff j D - L.coeff j| ≤ B := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hB N)
    rw [map_sub, Polynomial.coeff_coe]
  have h2 : nrm Q * ∑ j ∈ Ico (N - Q.natDegree) N, |PowerSeries.coeff j G| ≤ B' - B := by
    calc _ ≤ nrm Q * ((B' - B) / (nrm Q + 1)) := mul_le_mul_of_nonneg_left hwin hQn
      _ ≤ B' - B := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-! ### Distinct zeros give the factorisation `D = P_n H`, `H ∈ ℓ¹` -/

lemma hasSum_of_sval_eq (f : PS) (hf : L1 f) (s v : ℝ) (hs : |s| ≤ 1) (h : sval f s = v) :
    HasSum (fun j => PowerSeries.coeff j f * s ^ j) v := by
  rw [← h]; exact (summable_sval f hf s hs).of_norm.hasSum

/-- **Simple zeros ⇒ factorisation** (`lem:pairs`, analyticity of `G`, case of simple zeros):
if `D ∈ ℓ¹` vanishes at distinct points `r_0, …, r_{n-1}` of the open unit disc, then
`D = (Π (s - r_i)) H` with `H ∈ ℓ¹`. -/
theorem factor_of_roots (D : PS) (hD : L1 D) (r : ℕ → ℝ) (n : ℕ) (hr : ∀ i < n, |r i| < 1)
    (hinj : ∀ i < n, ∀ j < n, r i = r j → i = j)
    (hz : ∀ i < n, HasSum (fun j => PowerSeries.coeff j D * r i ^ j) 0) :
    ∃ H, L1 H ∧ D = (Rprod r n : PS) * H := by
  induction n with
  | zero => exact ⟨D, hD, by simp [Rprod]⟩
  | succ n ih =>
    obtain ⟨H, hH, hDH⟩ := ih (fun i hi => hr i (by omega))
      (fun i hi j hj => hinj i (by omega) j (by omega)) (fun i hi => hz i (by omega))
    have hrn : |r n| ≤ 1 := (hr n (by omega)).le
    have h1 := hasSum_polymul (Rprod r n) H hH (r n) hrn
    rw [← hDH] at h1
    have h2 := (hz n (by omega)).unique h1
    have hne : (Rprod r n).eval (r n) ≠ 0 := by
      rw [Rprod, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro i hi
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr fun h => by
        have := hinj n (by omega) i (by have := Finset.mem_range.mp hi; omega) h
        have := Finset.mem_range.mp hi; omega
    have hH0 : sval H (r n) = 0 := by
      rcases mul_eq_zero.mp h2.symm with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨BH, hBH⟩ := hH
    obtain ⟨K, hK, hHK⟩ := factor_of_root H BH hBH (r n) (hr n (by omega))
      (hasSum_of_sval_eq H ⟨BH, hBH⟩ (r n) 0 hrn hH0)
    refine ⟨K, ⟨_, hK⟩, ?_⟩
    rw [hDH, hHK, Rprod_succ]
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
    ring

/-- Interleaving the two roots of each pair. -/
noncomputable def ilv (α β : ℕ → ℝ) (j : ℕ) : ℝ := if j % 2 = 0 then α (j / 2) else β (j / 2)

lemma Qprod_eq_Rprod (α β : ℕ → ℝ) (m : ℕ) : Qprod α β m = Rprod (ilv α β) (2 * m) := by
  induction m with
  | zero => simp [Qprod, Rprod]
  | succ m ih =>
    rw [Qprod_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Rprod_succ, Rprod_succ, mul_assoc]
    congr 2
    · simp [ilv]
    · simp only [ilv]
      rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega]

/-- **Pairs of simple zeros ⇒ `D = Q_m H`, `H ∈ ℓ¹`.** -/
theorem factor_of_pairs (D : PS) (hD : L1 D) (α β : ℕ → ℝ) (m : ℕ)
    (hr : ∀ j < 2 * m, |ilv α β j| < 1)
    (hinj : ∀ i < 2 * m, ∀ j < 2 * m, ilv α β i = ilv α β j → i = j)
    (hz : ∀ j < 2 * m, HasSum (fun k => PowerSeries.coeff k D * ilv α β j ^ k) 0) :
    ∃ H, L1 H ∧ D = (Qprod α β m : PS) * H := by
  rw [Qprod_eq_Rprod]; exact factor_of_roots D hD _ _ hr hinj hz

end Ser
end EffectiveBautin

#print axioms EffectiveBautin.Ser.approx
#print axioms EffectiveBautin.Ser.window_small
#print axioms EffectiveBautin.Ser.ser_division_core
#print axioms EffectiveBautin.Ser.ser_division_zero_free
#print axioms EffectiveBautin.Ser.ser_eval_ne
#print axioms EffectiveBautin.Ser.ser_count
#print axioms EffectiveBautin.Ser.ser_count_R
#print axioms EffectiveBautin.Ser.hasSum_polymul
#print axioms EffectiveBautin.Ser.factor_of_root
#print axioms EffectiveBautin.Ser.factor_of_roots
#print axioms EffectiveBautin.Ser.factor_of_pairs
#print axioms EffectiveBautin.Ser.transfer
