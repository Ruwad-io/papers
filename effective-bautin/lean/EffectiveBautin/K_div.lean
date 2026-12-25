import EffectiveBautin.K_pairs

/-!
# Article K — division par les paires de racines (`prop:division`, `rad:division`,
`cub:prop:division`), Lean 4 + Mathlib, preuves complètes

Cadre : modèle polynomial des fonctions de déplacement (comme dans `K_pairs.lean`) : `D`, `E`, `Q`,
`G` sont des polynômes réels, la norme est `‖F‖₁ = Σ|f_k|`. Dans l'article ce sont des séries
convergentes sur un disque de rayon `> 1` (de norme `ℓ¹` finie) ; les arguments sont identiques
(seule la finitude de `‖G‖₁` sert).

Contenu :
* outils : `nrm_nonneg`, `nrmP_le_nrm`, `abs_eval_le_nrm` (`|F(x)| ≤ ‖F‖₁` pour `|x| ≤ 1`),
  `norm_aeval_le_nrm` (idem en un complexe `|z| ≤ 1`), norme exacte d'une forme dominante
  `Σ l_i s^{k i}` (`nrmP_lead`) ;
* `Qprod` (produit des paires `(s-α)(s-β)`) et ses bornes `Qprod_sub_bound`
  (`‖Q_j - s^{2j}‖₁ ≤ (1+ς+p)^j - 1`), `Qprod_eval_zero` (`|Q_j(0)| ≤ p^j`), le cas des racines
  simples `Rprod` (`‖P_n - τ^n‖₁ ≤ (1+p)^n - 1`, partie cubique) ;
* `division_core` : le schéma de preuve de `prop:division` pour `n` générateurs et des degrés
  `k i` ; `division_zero_free` : `G` sans zéro dans le disque unité fermé (réel et complexe),
  signe de `G(0)`, `A₀ ≤ (1+F) pⁿ Aₙ` ;
* `lowpart_bound`, `D0_bound` : les deux conséquences de `lem:pairs` utilisées dans les preuves
  de `thm:main`(3), `thm:hier`, `thm:hier-radius` ;
* `count_le` : comptage des multiplicités (« une quatrième unité serait un zéro de `G` »).
-/

namespace EffectiveBautin

open Polynomial Finset

lemma nrm_nonneg (F : ℝ[X]) : 0 ≤ nrm F := by rw [nrm_eq_nrmP]; exact nrmP_nonneg _ _

lemma nrmP_le_nrm (p : ℕ → Prop) [DecidablePred p] (F : ℝ[X]) : nrmP p F ≤ nrm F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _

lemma nrm_eq_of_support_subset (F : ℝ[X]) (s : Finset ℕ) (hs : F.support ⊆ s) :
    nrm F = ∑ k ∈ s, |F.coeff k| := by
  rw [nrm_eq_nrmP, nrmP_eq _ F s hs, Finset.filter_true_of_mem (fun _ _ => trivial)]

lemma nrmP_sub_le (p : ℕ → Prop) [DecidablePred p] (F G : ℝ[X]) :
    nrmP p (F - G) ≤ nrmP p F + nrmP p G := by
  rw [sub_eq_add_neg]; exact (nrmP_add_le p F (-G)).trans (by rw [nrmP_neg])

lemma nrm_add_le (F G : ℝ[X]) : nrm (F + G) ≤ nrm F + nrm G := by
  simp only [nrm_eq_nrmP]; exact nrmP_add_le _ _ _

lemma nrm_sub_le (F G : ℝ[X]) : nrm (F - G) ≤ nrm F + nrm G := by
  simp only [nrm_eq_nrmP]; exact nrmP_sub_le _ _ _

lemma nrm_C (c : ℝ) : nrm (C c) ≤ |c| := by
  rw [nrm_eq_nrmP, ← monomial_zero_left]; exact nrmP_monomial_le _ _ _

lemma nrm_C_mul_le (c : ℝ) (F : ℝ[X]) : nrm (C c * F) ≤ |c| * nrm F :=
  (nrm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (nrm_C c) (nrm_nonneg F))

lemma nrm_X_pow (n : ℕ) : nrm (X ^ n : ℝ[X]) = 1 := by
  rw [nrm_eq_of_support_subset _ {n} (by rw [support_X_pow])]
  simp

/-- `|F(x)| ≤ ‖F‖₁` for `|x| ≤ 1`. -/
lemma abs_eval_le_nrm (F : ℝ[X]) (x : ℝ) (hx : |x| ≤ 1) : |F.eval x| ≤ nrm F := by
  rw [eval_eq_sum, Polynomial.sum_def]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_pow]
  calc |F.coeff k| * |x| ^ k ≤ |F.coeff k| * 1 := by
        gcongr; exact pow_le_one₀ (abs_nonneg _) hx
    _ = |F.coeff k| := mul_one _

/-- `|F(z)| ≤ ‖F‖₁` for complex `|z| ≤ 1`. -/
lemma norm_aeval_le_nrm (F : ℝ[X]) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖aeval z F‖ ≤ nrm F := by
  rw [aeval_eq_sum_range, nrm_eq_of_support_subset F (range (F.natDegree + 1))
    (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp k hk)))]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  calc |F.coeff k| * ‖z‖ ^ k ≤ |F.coeff k| * 1 := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) hz
    _ = |F.coeff k| := mul_one _

/-- A polynomial without coefficients of degree `≥ m` has no `hi` part. -/
lemma nrmHi_eq_zero {m : ℕ} {F : ℝ[X]} (h : ∀ j, m ≤ j → F.coeff j = 0) : nrmHi m F = 0 := by
  simp only [nrmHi, nrmP]
  exact Finset.sum_eq_zero fun k hk => by
    rw [h k (by have := (Finset.mem_filter.mp hk).2; omega), abs_zero]

lemma nrmLo_eq_nrm {m : ℕ} {F : ℝ[X]} (h : ∀ j, m ≤ j → F.coeff j = 0) : nrmLo m F = nrm F := by
  have := nrm_split m F; rw [nrmHi_eq_zero h] at this; linarith

lemma nrmHi_C_mul {m : ℕ} (c : ℝ) {F : ℝ[X]} (h : ∀ j, m ≤ j → F.coeff j = 0) :
    nrmHi m (C c * F) = 0 :=
  nrmHi_eq_zero fun j hj => by rw [coeff_C_mul, h j hj, mul_zero]

/-- The dominant form `Σ_{i ≤ n} l_i s^{k i}`. -/
noncomputable def lead (k n : ℕ) (l : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ range (n + 1), C (l i) * X ^ (k * i)

lemma lead_coeff (k n : ℕ) (hk : 0 < k) (l : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) :
    (lead k n l).coeff (k * i) = l i := by
  rw [lead, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; rw [ite_eq_right_iff]; intro h; exact (hb (Nat.eq_of_mul_eq_mul_left hk h).symm).elim
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma lead_support (k n : ℕ) (l : ℕ → ℝ) :
    (lead k n l).support ⊆ (range (n + 1)).image (k * ·) := by
  intro j hj
  rw [mem_support_iff, lead, finsetSum_coeff] at hj
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [coeff_C_mul_X_pow] at hne
  split_ifs at hne with h
  · exact mem_image.mpr ⟨i, hi, h.symm⟩
  · exact absurd rfl hne

/-- Exact restricted norm of the dominant form. -/
lemma nrmP_lead (p : ℕ → Prop) [DecidablePred p] (k n : ℕ) (hk : 0 < k) (l : ℕ → ℝ) :
    nrmP p (lead k n l) = ∑ i ∈ (range (n + 1)).filter (fun i => p (k * i)), |l i| := by
  rw [nrmP_eq p _ _ (lead_support k n l), Finset.filter_image,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hk h)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [lead_coeff k n hk l i (by have := (Finset.mem_filter.mp hi).1; simp at this; omega)]

lemma nrm_lead (k n : ℕ) (hk : 0 < k) (l : ℕ → ℝ) :
    nrm (lead k n l) = ∑ i ∈ range (n + 1), |l i| := by
  rw [nrm_eq_nrmP, nrmP_lead _ k n hk, Finset.filter_true_of_mem (fun _ _ => trivial)]

lemma lead_succ (k n : ℕ) (l : ℕ → ℝ) :
    lead k (n + 1) l = lead k n l + C (l (n + 1)) * X ^ (k * (n + 1)) := by
  rw [lead, sum_range_succ]; rfl

lemma lead_coeff_ge (k n : ℕ) (hk : 0 < k) (l : ℕ → ℝ) (j : ℕ) (hj : k * (n + 1) ≤ j) :
    (lead k n l).coeff j = 0 := by
  by_contra h
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (lead_support k n l (mem_support_iff.mpr h))
  have : i ≤ n := by simp at hi; omega
  have := Nat.mul_le_mul_left k this
  nlinarith

/-! ### Products of pairs of roots -/

/-- `Q_j(s) = Π_{k<j} (s - α_k)(s - β_k)`. -/
noncomputable def Qprod (α β : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  ∏ i ∈ range j, ((X - C (α i)) * (X - C (β i)))

lemma Qprod_succ (α β : ℕ → ℝ) (j : ℕ) :
    Qprod α β (j + 1) = Qprod α β j * ((X - C (α j)) * (X - C (β j))) := by
  rw [Qprod, prod_range_succ]; rfl

lemma pair_eq (a b : ℝ) : (X - C a) * (X - C b) = X ^ 2 + (C (-(a + b)) * X + C (a * b)) := by
  simp only [map_neg, map_add, map_mul]; ring

lemma nrm_pair_tail (a b : ℝ) : nrm (C (-(a + b)) * X + C (a * b)) ≤ |a + b| + |a * b| := by
  refine (nrm_add_le _ _).trans (add_le_add ?_ (nrm_C _))
  have := nrm_C_mul_le (-(a + b)) X
  rw [show (X : ℝ[X]) = X ^ 1 by ring, nrm_X_pow, mul_one, abs_neg] at this
  rwa [show (X : ℝ[X]) = X ^ 1 by ring]

/-- `‖Q_j - s^{2j}‖₁ ≤ (1+ς+p)^j - 1` when `|α_k+β_k| ≤ ς` and `|α_k β_k| ≤ p`. -/
theorem Qprod_sub_bound (α β : ℕ → ℝ) (ς p : ℝ) (hς : ∀ i, |α i + β i| ≤ ς)
    (hp : ∀ i, |α i * β i| ≤ p) (j : ℕ) :
    nrm (Qprod α β j - X ^ (2 * j)) ≤ (1 + ς + p) ^ j - 1 := by
  have hς0 : 0 ≤ ς := (abs_nonneg _).trans (hς 0)
  have hp0 : 0 ≤ p := (abs_nonneg _).trans (hp 0)
  induction j with
  | zero => simp [Qprod, nrm]
  | succ j ih =>
    set c := C (-(α j + β j)) * X + C (α j * β j)
    have hc : nrm c ≤ ς + p := (nrm_pair_tail _ _).trans (add_le_add (hς j) (hp j))
    have e : Qprod α β (j + 1) - X ^ (2 * (j + 1)) =
        (Qprod α β j - X ^ (2 * j)) * (X ^ 2 + c) + X ^ (2 * j) * c := by
      rw [Qprod_succ, pair_eq]; ring
    rw [e]
    have h1 : nrm (X ^ 2 + c) ≤ 1 + (ς + p) := (nrm_add_le _ _).trans (by rw [nrm_X_pow]; linarith)
    have h2 := nrm_mul_le (Qprod α β j - X ^ (2 * j)) (X ^ 2 + c)
    have h3 := nrm_mul_le (X ^ (2 * j)) c
    rw [nrm_X_pow, one_mul] at h3
    have h4 := nrm_add_le ((Qprod α β j - X ^ (2 * j)) * (X ^ 2 + c)) (X ^ (2 * j) * c)
    have hb : 0 ≤ nrm (Qprod α β j - X ^ (2 * j)) := nrm_nonneg _
    have h5 : nrm (Qprod α β j - X ^ (2 * j)) * nrm (X ^ 2 + c) ≤
        ((1 + ς + p) ^ j - 1) * (1 + (ς + p)) :=
      mul_le_mul ih h1 (nrm_nonneg _) (by
        have : 1 ≤ (1 + ς + p) ^ j := one_le_pow₀ (by linarith)
        linarith)
    calc _ ≤ _ := h4
      _ ≤ ((1 + ς + p) ^ j - 1) * (1 + (ς + p)) + (ς + p) := by linarith
      _ = (1 + ς + p) ^ (j + 1) - 1 := by ring

theorem Qprod_eval_zero (α β : ℕ → ℝ) (p : ℝ) (hp : ∀ i, |α i * β i| ≤ p) (j : ℕ) :
    |(Qprod α β j).eval 0| ≤ p ^ j := by
  unfold Qprod
  rw [eval_prod, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ => p) (fun _ _ => abs_nonneg _) fun i _ => ?_).trans
    (by rw [prod_const, card_range])
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [show (0 - α i) * (0 - β i) = α i * β i by ring]; exact hp i


lemma nrm_eq_zero {F : ℝ[X]} (h : nrm F = 0) : F = 0 := by
  by_contra hF
  obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hF
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (F.coeff i))).mp h k hk
  exact (mem_support_iff.mp hk) (abs_eq_zero.mp this)

lemma sum_split_first (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n + 1), f i = f 0 + ∑ i ∈ range n, f (i + 1) := by
  rw [sum_range_succ']; ring

/-! ### The division argument -/

/-- **Core of `prop:division`** (and of `rad:division`, `cub:prop:division`), polynomial model.
Indices `0, …, n+1` (the article has `n+1 = 3` for quadratic foci, `3` or `5` for cubic ones);
degrees `k i` (`k = 2` in the variable `s`, `k = 1` in the variable `τ = s²`).
Hypotheses: `D = Σ_{i ≤ n+1} l_i s^{k i} + E` with `‖E‖₁ ≤ Σ e_i |l_i|` (`prop:E`),
`e_i ≤ e_* ≤ 1` for `0 < i ≤ n`, `‖Q - s^m‖₁ ≤ δ` with `Q` monic of degree `m = k(n+1)`,
`|Q(0)| ≤ p^{n+1}`, `D = Q G`, `|l₀| ≤ |D(0)|`, `D ≠ 0` and `1 - δ - κ > 0`,
`κ = (e₀ - e_*)₊ p^{n+1}`. Conclusion: `A_{n+1} > 0` and `‖V‖₁ (1-δ-κ) ≤ (e_*δ + e_{n+1} + κ) A_{n+1}`,
`V = G - l_{n+1}`, i.e. `‖V‖₁ ≤ F A_{n+1}`. -/
theorem division_core (k n : ℕ) (hk : 0 < k) (l e : ℕ → ℝ) (es δ p : ℝ) (D E Q G : ℝ[X])
    (hD : D = lead k (n + 1) l + E)
    (hE : nrm E ≤ ∑ i ∈ range (n + 2), e i * |l i|)
    (hes : ∀ i, 0 < i → i ≤ n → e i ≤ es) (hes0 : 0 ≤ es) (hes1 : es ≤ 1)
    (hQ : nrm (Q - X ^ (k * (n + 1))) ≤ δ)
    (hQdeg : ∀ j, k * (n + 1) ≤ j → (Q - X ^ (k * (n + 1))).coeff j = 0)
    (hQ0 : |Q.eval 0| ≤ p ^ (n + 1)) (hp : 0 ≤ p)
    (hDQ : D = Q * G) (hD0 : |l 0| ≤ |D.eval 0|) (hDne : D ≠ 0)
    (hden : 0 < 1 - δ - max (e 0 - es) 0 * p ^ (n + 1)) :
    0 < |l (n + 1)| ∧
    nrm (G - C (l (n + 1))) * (1 - δ - max (e 0 - es) 0 * p ^ (n + 1)) ≤
      (es * δ + e (n + 1) + max (e 0 - es) 0 * p ^ (n + 1)) * |l (n + 1)| := by
  set m := k * (n + 1) with hm
  set An := |l (n + 1)| with hAn
  set V := G - C (l (n + 1)) with hV
  set T := (Q - X ^ m) * G with hT
  set M := (Q - X ^ m) * V with hM
  set Lo := lead k n l with hLo
  set κ := max (e 0 - es) 0 * p ^ (n + 1) with hκ
  have hδ0 : 0 ≤ δ := (nrm_nonneg _).trans hQ
  have hAn0 : 0 ≤ An := abs_nonneg _
  have hDT : D = G * X ^ m + T := by rw [hDQ, hT]; ring
  -- lo part of `D`
  have hlo1 : nrmLo m D ≤ nrmLo m T := by
    have h := nrmP_add_le (· < m) (G * X ^ m) T
    rw [← hDT] at h
    have h3 := nrmLo_mul_X_pow m G
    simp only [nrmLo] at h3 ⊢; linarith
  have hLo_eq : Lo = D - E - C (l (n + 1)) * X ^ m := by
    rw [hD, lead_succ]; ring
  have hLonrm : nrmLo m Lo = ∑ i ∈ range (n + 1), |l i| := by
    rw [nrmLo_eq_nrm (fun j hj => lead_coeff_ge k n hk l j hj), nrm_lead k n hk]
  have hlo2 : ∑ i ∈ range (n + 1), |l i| ≤ nrmLo m D + nrmLo m E := by
    rw [← hLonrm, hLo_eq]
    have h1 := nrmP_sub_le (· < m) (D - E) (C (l (n + 1)) * X ^ m)
    have h2 := nrmP_sub_le (· < m) D E
    have h3 := nrmLo_mul_X_pow m (C (l (n + 1)))
    simp only [nrmLo] at h3
    linarith
  -- hi part: `V s^m = Lo + E - T`
  have hVX : V * X ^ m = Lo + E - T := by
    rw [hLo_eq, hDT, hV]; ring
  have hhi : nrm V ≤ nrmHi m E + nrmHi m T := by
    rw [← nrmHi_mul_X_pow m V, hVX]
    have h1 := nrmP_sub_le (fun k => ¬ k < m) (Lo + E) T
    have h2 := nrmP_add_le (fun k => ¬ k < m) Lo E
    have h3 : nrmHi m Lo = 0 := nrmHi_eq_zero (fun j hj => lead_coeff_ge k n hk l j hj)
    simp only [nrmHi] at h3
    simp only [nrmHi]; linarith
  -- splitting `T`
  have hTsplit : T = M + C (l (n + 1)) * (Q - X ^ m) := by rw [hT, hM, hV]; ring
  have hThi : nrmHi m T ≤ nrmHi m M := by
    rw [hTsplit]
    have h1 := nrmP_add_le (fun k => ¬ k < m) M (C (l (n + 1)) * (Q - X ^ m))
    have h2 := nrmHi_C_mul (l (n + 1)) hQdeg
    simp only [nrmHi] at h2 ⊢; linarith
  have hTlo : nrmLo m T ≤ nrmLo m M + An * δ := by
    rw [hTsplit]
    have h1 := nrmP_add_le (· < m) M (C (l (n + 1)) * (Q - X ^ m))
    have h2 := nrmP_le_nrm (· < m) (C (l (n + 1)) * (Q - X ^ m))
    have h3 := nrm_C_mul_le (l (n + 1)) (Q - X ^ m)
    have h4 : An * nrm (Q - X ^ m) ≤ An * δ := mul_le_mul_of_nonneg_left hQ hAn0
    simp only [nrmLo] at h1 ⊢; linarith
  have hMn : nrmLo m M + nrmHi m M ≤ δ * nrm V := by
    rw [← nrm_split]
    exact (nrm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hQ (nrm_nonneg _))
  -- the bound on `E`
  set S := ∑ i ∈ range n, |l (i + 1)| with hS
  have hsumA : ∑ i ∈ range (n + 1), |l i| = |l 0| + S := sum_split_first n _
  have hEsplit : nrmLo m E + nrmHi m E ≤ e 0 * |l 0| + es * S + e (n + 1) * An := by
    rw [← nrm_split]
    refine hE.trans ?_
    rw [sum_range_succ, sum_split_first, hS, mul_sum]
    have : ∑ i ∈ range n, e (i + 1) * |l (i + 1)| ≤ ∑ i ∈ range n, es * |l (i + 1)| :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (hes (i + 1) (by omega) (by simp at hi; omega)) (abs_nonneg _)
    linarith
  -- `A₀ ≤ p^{n+1} (A_{n+1} + ‖V‖)`
  have hA0 : |l 0| ≤ p ^ (n + 1) * (An + nrm V) := by
    refine hD0.trans ?_
    rw [hDQ, eval_mul, abs_mul]
    have hG : |G.eval 0| ≤ An + nrm V := by
      refine (abs_eval_le_nrm G 0 (by simp)).trans ?_
      have : G = C (l (n + 1)) + V := by rw [hV]; ring
      rw [this]; exact (nrm_add_le _ _).trans (by linarith [nrm_C (l (n + 1))])
    exact mul_le_mul hQ0 hG (abs_nonneg _) (by positivity)
  -- final linear combination
  have hMlo0 : 0 ≤ nrmLo m M := nrmP_nonneg _ _
  have hElo0 : 0 ≤ nrmLo m E := nrmP_nonneg _ _
  have hA00 : 0 ≤ |l 0| := abs_nonneg _
  have hlo : |l 0| + S ≤ nrmLo m M + An * δ + nrmLo m E := by linarith
  have k1 : es * S ≤ es * (nrmLo m M + An * δ + nrmLo m E - |l 0|) :=
    mul_le_mul_of_nonneg_left (by linarith) hes0
  have k2 : es * nrmLo m M ≤ nrmLo m M := mul_le_of_le_one_left hMlo0 hes1
  have k3 : es * nrmLo m E ≤ nrmLo m E := mul_le_of_le_one_left hElo0 hes1
  have k4 : (e 0 - es) * |l 0| ≤ max (e 0 - es) 0 * |l 0| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hA00
  have k5 : max (e 0 - es) 0 * |l 0| ≤ max (e 0 - es) 0 * (p ^ (n + 1) * (An + nrm V)) :=
    mul_le_mul_of_nonneg_left hA0 (le_max_right _ _)
  have key : nrm V * (1 - δ - κ) ≤ (es * δ + e (n + 1) + κ) * An := by
    rw [hκ]; nlinarith
  refine ⟨?_, key⟩
  rcases (abs_nonneg (l (n + 1))).lt_or_eq with h | h
  · exact h
  · exfalso
    have hA : An = 0 := by rw [hAn]; exact h.symm
    have hx : nrm V * (1 - δ - κ) ≤ 0 := by rw [hA, mul_zero] at key; exact key
    have hV0 : nrm V = 0 := le_antisymm (nonpos_of_mul_nonpos_left hx hden) (nrm_nonneg _)
    have hl : l (n + 1) = 0 := abs_eq_zero.mp h.symm
    have hG0 : G = 0 := by
      have := nrm_eq_zero hV0; rw [hV, hl, map_zero, sub_zero] at this; exact this
    exact hDne (by rw [hDQ, hG0, mul_zero])

/-- **Consequences of `prop:division`**: with `F = (e_*δ + e_{n+1} + κ)/(1-δ-κ) < 1`, `G` has no zero
in the closed unit disc (real and complex), `G(0)` has the sign of `l_{n+1}`, and
`A₀ ≤ (1+F) p^{n+1} A_{n+1}`; moreover `‖G - l_{n+1}‖₁ ≤ F A_{n+1}`. -/
theorem division_zero_free (k n : ℕ) (hk : 0 < k) (l e : ℕ → ℝ) (es δ p : ℝ) (D E Q G : ℝ[X])
    (hD : D = lead k (n + 1) l + E)
    (hE : nrm E ≤ ∑ i ∈ range (n + 2), e i * |l i|)
    (hes : ∀ i, 0 < i → i ≤ n → e i ≤ es) (hes0 : 0 ≤ es) (hes1 : es ≤ 1)
    (hQ : nrm (Q - X ^ (k * (n + 1))) ≤ δ)
    (hQdeg : ∀ j, k * (n + 1) ≤ j → (Q - X ^ (k * (n + 1))).coeff j = 0)
    (hQ0 : |Q.eval 0| ≤ p ^ (n + 1)) (hp : 0 ≤ p)
    (hDQ : D = Q * G) (hD0 : |l 0| ≤ |D.eval 0|) (hDne : D ≠ 0)
    (hden : 0 < 1 - δ - max (e 0 - es) 0 * p ^ (n + 1)) (F : ℝ)
    (hF : (es * δ + e (n + 1) + max (e 0 - es) 0 * p ^ (n + 1)) /
      (1 - δ - max (e 0 - es) 0 * p ^ (n + 1)) ≤ F) (hF1 : F < 1) :
    0 < |l (n + 1)| ∧ nrm (G - C (l (n + 1))) ≤ F * |l (n + 1)| ∧
    (∀ x : ℝ, |x| ≤ 1 → G.eval x ≠ 0) ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z G ≠ 0) ∧
    0 < l (n + 1) * G.eval 0 ∧ |l 0| ≤ (1 + F) * p ^ (n + 1) * |l (n + 1)| := by
  obtain ⟨hpos, hkey⟩ := division_core k n hk l e es δ p D E Q G hD hE hes hes0 hes1 hQ hQdeg hQ0
    hp hDQ hD0 hDne hden
  set An := |l (n + 1)|
  set V := G - C (l (n + 1)) with hV
  have hVF : nrm V ≤ F * An := by
    have h1 : nrm V ≤ (es * δ + e (n + 1) + max (e 0 - es) 0 * p ^ (n + 1)) /
        (1 - δ - max (e 0 - es) 0 * p ^ (n + 1)) * An := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hF (abs_nonneg _))
  have hGV : G = C (l (n + 1)) + V := by rw [hV]; ring
  have hgap : 0 < An - nrm V := by nlinarith
  have hreal : ∀ x : ℝ, |x| ≤ 1 → An - nrm V ≤ |G.eval x| := by
    intro x hx
    have h1 := abs_eval_le_nrm V x hx
    rw [hGV, eval_add, eval_C]
    have := abs_sub_abs_le_abs_sub (l (n + 1)) (-(V.eval x))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  refine ⟨hpos, hVF, fun x hx h => ?_, fun z hz h => ?_, ?_, ?_⟩
  · have := hreal x hx; rw [h, abs_zero] at this; linarith
  · have h1 := norm_aeval_le_nrm V z hz
    rw [hGV, map_add, aeval_C] at h
    have h2 : ‖(algebraMap ℝ ℂ) (l (n + 1))‖ = An := by simp [An]
    have h3 : (algebraMap ℝ ℂ) (l (n + 1)) = -(aeval z V) := eq_neg_of_add_eq_zero_left h
    rw [h3, norm_neg] at h2
    linarith
  · have h1 := abs_eval_le_nrm V 0 (by simp)
    rw [hGV, eval_add, eval_C]
    have h2 : |V.eval 0| < |l (n + 1)| := by linarith
    rcases lt_or_gt_of_ne (abs_pos.mp hpos) with hl | hl
    · rw [abs_of_neg hl] at h2
      have := neg_abs_le (V.eval 0); have := le_abs_self (V.eval 0)
      nlinarith
    · rw [abs_of_pos hl] at h2
      have := neg_abs_le (V.eval 0)
      nlinarith
  · have hD0' : |l 0| ≤ |Q.eval 0| * |G.eval 0| := by rw [← abs_mul, ← eval_mul, ← hDQ]; exact hD0
    have hG : |G.eval 0| ≤ (1 + F) * An := by
      have h1 := abs_eval_le_nrm G 0 (by simp)
      have h2 : nrm G ≤ An + nrm V := by
        rw [hGV]; exact (nrm_add_le _ _).trans (by linarith [nrm_C (l (n + 1))])
      linarith
    calc |l 0| ≤ |Q.eval 0| * |G.eval 0| := hD0'
      _ ≤ p ^ (n + 1) * ((1 + F) * An) := mul_le_mul hQ0 hG (abs_nonneg _) (by positivity)
      _ = (1 + F) * p ^ (n + 1) * An := by ring


/-! ### Monicity of `Q_j`, consequences of `lem:pairs`, counting -/

lemma Qprod_monic (α β : ℕ → ℝ) (j : ℕ) : (Qprod α β j).Monic :=
  monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).mul (monic_X_sub_C _)

lemma Qprod_natDegree (α β : ℕ → ℝ) (j : ℕ) : (Qprod α β j).natDegree = 2 * j := by
  rw [Qprod, natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).mul (monic_X_sub_C _)]
  simp only [((monic_X_sub_C _).natDegree_mul (monic_X_sub_C _)), natDegree_X_sub_C]
  simp [mul_comm]

lemma monic_sub_coeff {P : ℝ[X]} (hP : P.Monic) {m : ℕ} (hd : P.natDegree = m) (j : ℕ)
    (hj : m ≤ j) : (P - X ^ m).coeff j = 0 := by
  rw [coeff_sub, coeff_X_pow]
  rcases hj.lt_or_eq with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right_iff.mpr (fun h => absurd h (by omega)), sub_zero]
  · subst h; rw [← hd, hP.coeff_natDegree, ite_eq_left_iff.mpr (fun h => absurd rfl h), sub_self]

lemma Qprod_sub_coeff (α β : ℕ → ℝ) (n j : ℕ) (hj : 2 * n ≤ j) :
    (Qprod α β n - X ^ (2 * n)).coeff j = 0 :=
  monic_sub_coeff (Qprod_monic α β n) (Qprod_natDegree α β n) j hj

lemma Qprod_ne_zero (α β : ℕ → ℝ) (j : ℕ) : Qprod α β j ≠ 0 := (Qprod_monic α β j).ne_zero

/-- **Consequences of `lem:pairs`** used in the proofs of `thm:main`(3), `thm:hier`,
`thm:hier-radius`: if `D = Σ_{i ≤ n} l_i s^{k i} + E = Q G` with `‖Q - s^m‖₁ ≤ δ < 1`, then
`Σ_{k i < m} A_i ≤ ‖E_lo‖ + δ (Σ_{k i ≥ m} A_i + ‖E_hi‖)` and
`(1-δ) |D(0)| ≤ |Q(0)| (Σ_{k i ≥ m} A_i + ‖E_hi‖)`. -/
theorem lowpart_bound (k n m : ℕ) (hk : 0 < k) (l : ℕ → ℝ) (δ : ℝ) (D E Q G : ℝ[X])
    (hD : D = lead k n l + E) (hDQ : D = Q * G) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hQ : nrm (Q - X ^ m) ≤ δ) :
    ∑ i ∈ (range (n + 1)).filter (fun i => k * i < m), |l i| ≤
      nrmLo m E + δ * (∑ i ∈ (range (n + 1)).filter (fun i => ¬ k * i < m), |l i| + nrmHi m E) ∧
    (1 - δ) * |D.eval 0| ≤
      |Q.eval 0| * (∑ i ∈ (range (n + 1)).filter (fun i => ¬ k * i < m), |l i| + nrmHi m E) := by
  obtain ⟨h1, h2⟩ := pairs m δ hδ0 hδ1 Q G hQ
  rw [← hDQ] at h1 h2
  have hlo := nrmP_lead (· < m) k n hk l
  have hhi := nrmP_lead (fun j => ¬ j < m) k n hk l
  have hL : lead k n l = D - E := by rw [hD]; ring
  have a1 := nrmP_sub_le (· < m) D E
  have a2 := nrmP_add_le (fun j => ¬ j < m) (lead k n l) E
  rw [← hD] at a2
  rw [hL] at hlo
  simp only [nrmLo, nrmHi] at *
  constructor
  · have : δ * nrmP (fun j => ¬ j < m) D ≤ δ * (nrmP (fun j => ¬ j < m) (lead k n l) +
        nrmP (fun j => ¬ j < m) E) := mul_le_mul_of_nonneg_left a2 hδ0
    rw [hhi] at this
    linarith
  · rw [hDQ, eval_mul, abs_mul]
    have hG : |G.eval 0| ≤ nrm G := abs_eval_le_nrm G 0 (by simp)
    have hQ0 : 0 ≤ |Q.eval 0| := abs_nonneg _
    have e1 : (1 - δ) * (|Q.eval 0| * |G.eval 0|) ≤ |Q.eval 0| * ((1 - δ) * nrm G) := by
      have : (1 - δ) * |G.eval 0| ≤ (1 - δ) * nrm G :=
        mul_le_mul_of_nonneg_left hG (by linarith)
      nlinarith
    have e2 : |Q.eval 0| * ((1 - δ) * nrm G) ≤ |Q.eval 0| * nrmP (fun j => ¬ j < m) D :=
      mul_le_mul_of_nonneg_left h2 hQ0
    have e3 : |Q.eval 0| * nrmP (fun j => ¬ j < m) D ≤ |Q.eval 0| *
        (nrmP (fun j => ¬ j < m) (lead k n l) + nrmP (fun j => ¬ j < m) E) :=
      mul_le_mul_of_nonneg_left a2 hQ0
    rw [hhi] at e3
    linarith

/-- **Counting** (proof of `thm:main`(1)): if `D = Q_n G` with `G` zero-free on `[-1,1]`, `D ≠ 0`,
and `Q_m ∣ D` for pairs with `|α_i| ≤ 1`, then `m ≤ n` (a further unit of multiplicity would be
a zero of `G`). -/
theorem count_le (α β : ℕ → ℝ) (n m : ℕ) (D G : ℝ[X]) (hDQ : D = Qprod α β n * G)
    (hG : ∀ x : ℝ, |x| ≤ 1 → G.eval x ≠ 0) (hα : ∀ i, |α i| ≤ 1) (hdiv : Qprod α β m ∣ D) :
    m ≤ n := by
  by_contra hlt
  push Not at hlt
  have h1 : Qprod α β (n + 1) ∣ Qprod α β m :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (by omega))
  obtain ⟨H, hH⟩ := h1.trans hdiv
  rw [Qprod_succ, hDQ, mul_assoc] at hH
  have hGH := mul_left_cancel₀ (Qprod_ne_zero α β n) hH
  apply hG (α n) (hα n)
  rw [hGH]; simp

/-- **Separation** (proof of `thm:main`(2)): a zero `s₁` of `D = Q_n G` with `|s₁| ≤ 1` which is
not a root of `Q_n` contradicts the zero-freeness of `G`. -/
theorem separation (α β : ℕ → ℝ) (n : ℕ) (D G : ℝ[X]) (hDQ : D = Qprod α β n * G)
    (hG : ∀ x : ℝ, |x| ≤ 1 → G.eval x ≠ 0) (s₁ : ℝ) (hs : |s₁| ≤ 1) (hD : D.eval s₁ = 0)
    (hQ : (Qprod α β n).eval s₁ ≠ 0) : False := by
  rw [hDQ, eval_mul] at hD
  exact hG s₁ hs ((mul_eq_zero.mp hD).resolve_left hQ)

/-- `Q_n(0) = Π α_i β_i`. -/
lemma Qprod_eval_zero_eq (α β : ℕ → ℝ) (n : ℕ) :
    (Qprod α β n).eval 0 = ∏ i ∈ range n, (α i * β i) := by
  rw [Qprod, eval_prod]
  exact Finset.prod_congr rfl fun i _ => by simp

/-! ### Simple roots (cubic part): `P_n(τ) = Π (τ - τ_i)` -/

/-- `P_n(τ) = Π_{i<n} (τ - τ_i)`. -/
noncomputable def Rprod (t : ℕ → ℝ) (j : ℕ) : ℝ[X] := ∏ i ∈ range j, (X - C (t i))

lemma Rprod_succ (t : ℕ → ℝ) (j : ℕ) : Rprod t (j + 1) = Rprod t j * (X - C (t j)) := by
  rw [Rprod, prod_range_succ]; rfl

theorem Rprod_sub_bound (t : ℕ → ℝ) (p : ℝ) (hp : ∀ i, |t i| ≤ p) (j : ℕ) :
    nrm (Rprod t j - X ^ j) ≤ (1 + p) ^ j - 1 := by
  have hp0 : 0 ≤ p := (abs_nonneg _).trans (hp 0)
  induction j with
  | zero => simp [Rprod, nrm]
  | succ j ih =>
    have e : Rprod t (j + 1) - X ^ (j + 1) =
        (Rprod t j - X ^ j) * (X + C (-(t j))) + X ^ j * C (-(t j)) := by
      rw [Rprod_succ]; simp only [map_neg]; ring
    rw [e]
    have hc : nrm (C (-(t j))) ≤ p := (nrm_C _).trans (by rw [abs_neg]; exact hp j)
    have h1 : nrm (X + C (-(t j))) ≤ 1 + p :=
      (nrm_add_le _ _).trans (by have := nrm_X_pow 1; rw [pow_one] at this; linarith)
    have h2 := nrm_mul_le (Rprod t j - X ^ j) (X + C (-(t j)))
    have h3 := nrm_mul_le (X ^ j) (C (-(t j)))
    rw [nrm_X_pow, one_mul] at h3
    have h4 := nrm_add_le ((Rprod t j - X ^ j) * (X + C (-(t j)))) (X ^ j * C (-(t j)))
    have h5 : nrm (Rprod t j - X ^ j) * nrm (X + C (-(t j))) ≤ ((1 + p) ^ j - 1) * (1 + p) :=
      mul_le_mul ih h1 (nrm_nonneg _) (by
        have : 1 ≤ (1 + p) ^ j := one_le_pow₀ (by linarith)
        linarith)
    calc _ ≤ _ := h4
      _ ≤ ((1 + p) ^ j - 1) * (1 + p) + p := by linarith
      _ = (1 + p) ^ (j + 1) - 1 := by ring

theorem Rprod_eval_zero (t : ℕ → ℝ) (p : ℝ) (hp : ∀ i, |t i| ≤ p) (j : ℕ) :
    |(Rprod t j).eval 0| ≤ p ^ j := by
  unfold Rprod
  rw [eval_prod, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ => p) (fun _ _ => abs_nonneg _) fun i _ => ?_).trans
    (by rw [prod_const, card_range])
  simp only [eval_sub, eval_X, eval_C, zero_sub, abs_neg]; exact hp i

lemma Rprod_monic (t : ℕ → ℝ) (j : ℕ) : (Rprod t j).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

lemma Rprod_natDegree (t : ℕ → ℝ) (j : ℕ) : (Rprod t j).natDegree = j := by
  rw [Rprod, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

lemma Rprod_sub_coeff (t : ℕ → ℝ) (n j : ℕ) (hj : 1 * n ≤ j) :
    (Rprod t n - X ^ (1 * n)).coeff j = 0 := by
  rw [one_mul] at hj ⊢
  exact monic_sub_coeff (Rprod_monic t n) (Rprod_natDegree t n) j hj

theorem count_le_R (t : ℕ → ℝ) (n m : ℕ) (D G : ℝ[X]) (hDQ : D = Rprod t n * G)
    (hG : ∀ x : ℝ, |x| ≤ 1 → G.eval x ≠ 0) (ht : ∀ i, |t i| ≤ 1) (hdiv : Rprod t m ∣ D) :
    m ≤ n := by
  by_contra hlt
  push Not at hlt
  have h1 : Rprod t (n + 1) ∣ Rprod t m :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (by omega))
  obtain ⟨H, hH⟩ := h1.trans hdiv
  rw [Rprod_succ, hDQ, mul_assoc] at hH
  have hGH := mul_left_cancel₀ (Rprod_monic t n).ne_zero hH
  apply hG (t n) (ht n)
  rw [hGH]; simp

end EffectiveBautin
