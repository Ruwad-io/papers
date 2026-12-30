import Mathlib

/-!
# The linear forms `ω_i` of Section `sec:stable`

Along an orbit, `D i` is the derivative of the step number `i` (one step `P`, or one step `P⁴`), a
`2 × 2` matrix. The steps are numbered `0, 1, 2, …`; the step `i` goes from the time number `i` to
the time number `i + 1` of the set `𝒩`. The vector `h i` is the image of `h 0 = (1, 0)`, and `v i`
is the preimage of a vertical vector `v n`. For two vectors, `wedge u v = u_y v_u - u_u v_y`.

* `wedge_eq`: `h_i ∧ v_i` is the product of the determinants.
* `omega_e2_eq_sum`: the formula `eq:omega`, with its signs.
* `omega_le_early`, `omega_le_late`: the bounds `‖ω_i‖ ≤ 10` and `‖ω_i‖ ≤ 1e-6` of `eq:omega`.
* `sigma_eq`, `term_le`, `tail_le`: the formula `eq:sigma`, the bound for its terms and for its
  tail.
* `norm_v_le`: the inequality `eq:v`, `|v_i| ≤ 2 ‖ω_i‖ ∏_{l<i} det_l`.

The bounds `eq:h` of Lemma `le:grow` are hypotheses (`Bounds`). The file ends with an example that
satisfies them.
-/

open Finset Matrix

namespace RosslerNewhouse.StableLeaves

/-- Vectors `(v^y, v^u)`. -/
abbrev Vec := Fin 2 → ℝ

/-- `u ∧ v`. -/
def wedge (u v : Vec) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The linear form with kernel `v` that has the value `1` at `h`. -/
noncomputable def omega (h v x : Vec) : ℝ := wedge x v / wedge h v

/-- The horizontal vector `(1, 0)`. -/
def e1 : Vec := ![1, 0]

/-- The vertical vector `(0, 1)`. -/
def e2 : Vec := ![0, 1]

lemma omega_self {h v : Vec} (hw : wedge h v ≠ 0) : omega h v h = 1 := div_self hw

lemma omega_kernel (h v : Vec) : omega h v v = 0 := by simp [omega, wedge, mul_comm]

/-- `ω` is linear. -/
lemma omega_apply (h v x : Vec) : omega h v x = omega h v e1 * x 0 + omega h v e2 * x 1 := by
  simp only [omega, wedge, e1, e2, cons_val_zero, cons_val_one]; ring

/-- A linear form is determined by its kernel and its value at `h`. -/
lemma omega_unique {h v : Vec} (hw : wedge h v ≠ 0) {p q : ℝ} (hv : p * v 0 + q * v 1 = 0)
    (hh : p * h 0 + q * h 1 = 1) (x : Vec) : omega h v x = p * x 0 + q * x 1 := by
  rw [omega, div_eq_iff hw]
  have e : wedge x v = (p * h 0 + q * h 1) * wedge x v := by rw [hh, one_mul]
  rw [e]
  simp only [wedge]
  linear_combination (h 1 * x 0 - h 0 * x 1) * hv

/-- `h_i ∧ v_i` is multiplied by the determinant at each step. -/
lemma wedge_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Vec) :
    wedge (A *ᵥ u) (A *ᵥ v) = A.det * wedge u v := by
  simp only [wedge, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]; ring

variable {n J : ℕ} {D : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {h v : ℕ → Vec} {i : ℕ}

/-- "because `h_i ∧ v_i = ∏_{l<i} det_l`", if `h_0 ∧ v_0 = 1`. -/
theorem wedge_eq (hh : ∀ i < n, h (i + 1) = D i *ᵥ h i) (hv : ∀ i < n, v (i + 1) = D i *ᵥ v i)
    (hi : i ≤ n) : wedge (h i) (v i) = (∏ l ∈ range i, (D l).det) * wedge (h 0) (v 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hh i (by omega), hv i (by omega), wedge_mulVec, ih (by omega), prod_range_succ]; ring

/-- The same identity for the product `D_{n-1} ⋯ D_0` of the matrices. -/
theorem wedge_prod (D : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (u v : Vec) :
    wedge (((List.range n).map D).reverse.prod *ᵥ u) (((List.range n).map D).reverse.prod *ᵥ v) =
      (∏ l ∈ range n, (D l).det) * wedge u v := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.prod_append, prod_range_succ]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← mulVec_mulVec, ← mulVec_mulVec, wedge_mulVec, ih]; ring

/-- The signed quotient `± τ_i` of the determinant of the step `i` by the factor of `h^y`. -/
noncomputable def tau (D : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (h : ℕ → Vec) (i : ℕ) : ℝ :=
  (D i).det * h i 0 / h (i + 1) 0

/-- "A vertical vector at time `i` is mapped to `b_i h_{i+1}/h_{i+1}^y` plus `± τ_i` times a
vertical vector." -/
lemma vertical_step (hh : h (i + 1) = D i *ᵥ h i) (h0 : h (i + 1) 0 ≠ 0) :
    D i *ᵥ e2 = (D i 0 1 / h (i + 1) 0) • h (i + 1) + tau D h i • e2 := by
  have e : h (i + 1) 0 = D i 0 0 * h i 0 + D i 0 1 * h i 1 := by
    rw [hh]; simp [mulVec, dotProduct, Fin.sum_univ_two]
  have e' : h (i + 1) 1 = D i 1 0 * h i 0 + D i 1 1 * h i 1 := by
    rw [hh]; simp [mulVec, dotProduct, Fin.sum_univ_two]
  ext j
  fin_cases j
  · simp [mulVec, dotProduct, Fin.sum_univ_two, e2, h0]
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, e2, tau, det_fin_two, Fin.mk_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, mul_zero, mul_one, zero_add]
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff h0, e, e']
    ring

/-- One step of the recursion for `ω_i(0,1)`. -/
lemma omega_step (hh : h (i + 1) = D i *ᵥ h i) (hv : v (i + 1) = D i *ᵥ v i)
    (h0 : h (i + 1) 0 ≠ 0) (hw : wedge (h (i + 1)) (v (i + 1)) ≠ 0) :
    omega (h i) (v i) e2 =
      D i 0 1 / h (i + 1) 0 + tau D h i * omega (h (i + 1)) (v (i + 1)) e2 := by
  have hdet : (D i).det ≠ 0 := by
    intro hd
    rw [hh, hv, wedge_mulVec, hd, zero_mul] at hw
    exact hw rfl
  have h1 : omega (h i) (v i) e2 = omega (h (i + 1)) (v (i + 1)) (D i *ᵥ e2) := by
    rw [omega, omega, hh, hv, wedge_mulVec, wedge_mulVec, mul_div_mul_left _ _ hdet]
  rw [h1, vertical_step hh h0]
  have h2 : ∀ p q : ℝ, omega (h (i + 1)) (v (i + 1)) (p • h (i + 1) + q • e2) =
      p * omega (h (i + 1)) (v (i + 1)) (h (i + 1)) + q * omega (h (i + 1)) (v (i + 1)) e2 := by
    intro p q
    simp only [omega, wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h2, omega_self hw, mul_one]

/-- An orbit with the vectors `h_i` and `v_i`, up to the time number `n`. -/
structure Orbit (n : ℕ) (D : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (h v : ℕ → Vec) : Prop where
  /-- "Let `h_1 = (1, 0)` be the horizontal vector at `z`, and let `h_i = DP^{i-1} h_1` be its image
  at time `i`." -/
  h_step : ∀ i < n, h (i + 1) = D i *ᵥ h i
  /-- "Let `v_n = (0, 1)` at a time `n ∈ 𝒩`, and let `v_i` be its preimages, normalized by
  `v_1 = (σ, 1)`." -/
  v_step : ∀ i < n, v (i + 1) = D i *ᵥ v i
  /-- `h_1 = (1, 0)`. -/
  h_zero : h 0 = ![1, 0]
  /-- See `v_step`. -/
  v_zero : v 0 1 = 1
  /-- `v_n` is vertical. After the normalization it is a multiple of `(0, 1)`. -/
  v_last : v n 0 = 0
  /-- The first coordinates of the vectors `h_i` are not zero; see `eq:h`. -/
  h_ne : ∀ i ≤ n, h i 0 ≠ 0
  /-- `det DP > 0` by (F1). -/
  det_ne : ∀ i < n, (D i).det ≠ 0

lemma Orbit.wedge_eq (H : Orbit n D h v) (hi : i ≤ n) :
    wedge (h i) (v i) = ∏ l ∈ range i, (D l).det := by
  rw [StableLeaves.wedge_eq H.h_step H.v_step hi]
  simp [wedge, H.h_zero, H.v_zero]

lemma Orbit.wedge_ne (H : Orbit n D h v) (hi : i ≤ n) : wedge (h i) (v i) ≠ 0 := by
  rw [H.wedge_eq hi]
  exact prod_ne_zero_iff.2 fun l hl => H.det_ne l (by have := mem_range.1 hl; omega)

/-- **Formula `eq:omega`**: `ω_i(0,1) = ∑_{i ≤ k < n} (∏_{i ≤ l < k} ± τ_l) b_k / h_{k+1}^y`, where
`± τ_l = det_l h_l^y / h_{l+1}^y`. -/
theorem Orbit.omega_e2_eq_sum (H : Orbit n D h v) (hi : i ≤ n) : omega (h i) (v i) e2 =
    ∑ k ∈ Ico i n, (∏ l ∈ Ico i k, tau D h l) * (D k 0 1 / h (k + 1) 0) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [omega, wedge, e2, H.v_last]
  | of_succ i hi ih =>
    have hi : i < n := hi
    rw [omega_step (H.h_step i hi) (H.v_step i hi) (H.h_ne _ hi) (H.wedge_ne hi), ih,
      sum_eq_sum_Ico_succ_bot hi, Ico_self, prod_empty, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [prod_eq_prod_Ico_succ_bot (show i < k by have := mem_Ico.1 hk; omega), mul_assoc]

/-- "`σ = -ω_1(0,1)`." -/
lemma Orbit.sigma_eq_neg (H : Orbit n D h v) : v 0 0 = -omega (h 0) (v 0) e2 := by
  simp [omega, wedge, e2, H.h_zero, H.v_zero]

/-- "since `∏_{l<k} τ_l = Δ_k/|h_k^y|`", with signs. Here `Δ_k = ∏_{l<k} det_l`. -/
lemma Orbit.prod_tau (H : Orbit n D h v) {k : ℕ} (hk : k ≤ n) :
    ∏ l ∈ range k, tau D h l = (∏ l ∈ range k, (D l).det) / h k 0 := by
  induction k with
  | zero => simp [H.h_zero]
  | succ k ih =>
    have h1 := H.h_ne k (by omega)
    have h2 := H.h_ne (k + 1) hk
    rw [prod_range_succ, prod_range_succ, ih (by omega), tau]
    field_simp

/-- **Formula `eq:sigma`**: `σ_n = -∑_k Δ_k b_k / (h_k^y h_{k+1}^y)`. -/
theorem Orbit.sigma_eq (H : Orbit n D h v) : v 0 0 =
    -∑ k ∈ range n, (∏ l ∈ range k, (D l).det) * (D k 0 1 / (h k 0 * h (k + 1) 0)) := by
  rw [H.sigma_eq_neg, H.omega_e2_eq_sum (Nat.zero_le n), Nat.Ico_zero_eq_range]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.Ico_zero_eq_range, H.prod_tau (mem_range.1 hk).le, div_mul_div_comm, mul_div_assoc]

/-! ### Bounds -/

/-- The bounds `eq:h` of Lemma `le:grow` and those of the text before `eq:omega`. The number `J`
is the number of the time `j₀`. The steps before `j₀` are single steps `P`. -/
structure Bounds (n J : ℕ) (D : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (h : ℕ → Vec) : Prop where
  /-- "`|h_i^y| ≥ 0.96 (i ≤ j₀)`". -/
  early : ∀ i ≤ n, i ≤ J → 0.96 ≤ |h i 0|
  /-- "`|h_i^y| ≥ 1e10 (i > j₀)`". -/
  late : ∀ i ≤ n, J < i → 1e10 ≤ |h i 0|
  /-- "`τ_i ≤ 1e-4`". -/
  tau_le : ∀ i < n, |tau D h i| ≤ 1e-4
  /-- "`b_i ≤ 3.05`", for the steps `P` before the time `j₀`. -/
  b_early : ∀ i < n, i < J → |D i 0 1| ≤ 3.05
  /-- "or `b_i ≤ 5.72⁴` for a step `P⁴`". This bound holds for every step. -/
  b_late : ∀ i < n, |D i 0 1| ≤ 5.72 ^ 4
  /-- The vectors `h_i` are in the cone, by Lemma `le:pass`(b) and (F2). -/
  cone : ∀ i ≤ n, |h i 1| ≤ 1e-4 * |h i 0|

/-- The value of `ω_i` at the vertical vector, for `i ≥ j₀`. -/
lemma omega_e2_late (H : Orbit n D h v) (B : Bounds n J D h) (hi : i ≤ n) (hJ : J ≤ i) :
    |omega (h i) (v i) e2| ≤ 1.08e-7 := by
  induction hi using Nat.decreasingInduction with
  | self => simp only [omega, wedge, e2, H.v_last]; norm_num
  | of_succ i hi ih =>
    have hi : i < n := hi
    have h1 := ih (by omega)
    rw [omega_step (H.h_step i hi) (H.v_step i hi) (H.h_ne _ hi) (H.wedge_ne hi)]
    have h2 : |D i 0 1 / h (i + 1) 0| ≤ 5.72 ^ 4 / 1e10 := by
      rw [abs_div]
      exact div_le_div₀ (by norm_num) (B.b_late i hi) (by norm_num) (B.late _ hi (by omega))
    have h3 : |tau D h i * omega (h (i + 1)) (v (i + 1)) e2| ≤ 1e-4 * 1.08e-7 := by
      rw [abs_mul]; exact mul_le_mul (B.tau_le i hi) h1 (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    norm_num

/-- The value of `ω_i` at the vertical vector, for all `i`. -/
lemma omega_e2_early (H : Orbit n D h v) (B : Bounds n J D h) (hi : i ≤ n) :
    |omega (h i) (v i) e2| ≤ 3.18 := by
  induction hi using Nat.decreasingInduction with
  | self => simp only [omega, wedge, e2, H.v_last]; norm_num
  | of_succ i hi ih =>
    have hi : i < n := hi
    rcases le_or_gt J i with hJ | hJ
    · exact (omega_e2_late H B hi.le hJ).trans (by norm_num)
    rw [omega_step (H.h_step i hi) (H.v_step i hi) (H.h_ne _ hi) (H.wedge_ne hi)]
    have h2 : |D i 0 1 / h (i + 1) 0| ≤ 3.05 / 0.96 := by
      rw [abs_div]
      exact div_le_div₀ (by norm_num) (B.b_early i hi hJ) (by norm_num) (B.early _ hi (by omega))
    have h3 : |tau D h i * omega (h (i + 1)) (v (i + 1)) e2| ≤ 1e-4 * 3.18 := by
      rw [abs_mul]; exact mul_le_mul (B.tau_le i hi) ih (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    norm_num

/-- The value of `ω_i` at the horizontal vector follows from `ω_i(h_i) = 1`. -/
lemma omega_e1_le (H : Orbit n D h v) (B : Bounds n J D h) (hi : i ≤ n) :
    |omega (h i) (v i) e1| ≤ 1 / |h i 0| + 1e-4 * |omega (h i) (v i) e2| := by
  have h1 := omega_self (H.wedge_ne hi)
  rw [omega_apply] at h1
  have h2 := H.h_ne i hi
  have h3 := abs_pos.2 h2
  have h4 : omega (h i) (v i) e1 = (1 - omega (h i) (v i) e2 * h i 1) / h i 0 := by
    rw [eq_div_iff h2]; linarith
  rw [h4, abs_div, div_le_iff₀ h3, add_mul, div_mul_cancel₀ _ h3.ne']
  have h5 := B.cone i hi
  have h6 := abs_sub (1 : ℝ) (omega (h i) (v i) e2 * h i 1)
  rw [abs_one, abs_mul] at h6
  have h7 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (omega (h i) (v i) e2))
  linarith

/-- **`eq:omega`, first bound**: `|ω_i| ≤ 10` for all `i`. The norm is the sum of the absolute
values of the two coefficients, which is an upper bound for the usual norms. -/
theorem omega_le_early (H : Orbit n D h v) (B : Bounds n J D h) (hi : i ≤ n) :
    |omega (h i) (v i) e1| + |omega (h i) (v i) e2| ≤ 10 := by
  have h1 := omega_e2_early H B hi
  have h2 := omega_e1_le H B hi
  have h3 : 1 / |h i 0| ≤ 1 / 0.96 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rcases le_or_gt i J with hJ | hJ
    · exact B.early i hi hJ
    · exact le_trans (by norm_num) (B.late i hi hJ)
  norm_num at h1 h2 h3 ⊢
  linarith

/-- **`eq:omega`, second bound**: `|ω_i| ≤ 1e-6` for `i > j₀`. -/
theorem omega_le_late (H : Orbit n D h v) (B : Bounds n J D h) (hi : i ≤ n) (hJ : J < i) :
    |omega (h i) (v i) e1| + |omega (h i) (v i) e2| ≤ 1e-6 := by
  have h1 := omega_e2_late H B hi hJ.le
  have h2 := omega_e1_le H B hi
  have h3 : 1 / |h i 0| ≤ 1 / 1e10 := one_div_le_one_div_of_le (by norm_num) (B.late i hi hJ)
  norm_num at h1 h2 h3 ⊢
  linarith

/-- `v_i = Δ_i (-ω_i(0,1), ω_i(1,0))`. -/
lemma Orbit.v_eq (H : Orbit n D h v) (hi : i ≤ n) :
    v i 0 = -(∏ l ∈ range i, (D l).det) * omega (h i) (v i) e2 ∧
      v i 1 = (∏ l ∈ range i, (D l).det) * omega (h i) (v i) e1 := by
  rw [← H.wedge_eq hi]
  have h1 := H.wedge_ne hi
  constructor
  · rw [omega, neg_mul, mul_div_cancel₀ _ h1]; simp [wedge, e2]
  · rw [omega, mul_div_cancel₀ _ h1]; simp [wedge, e1]

/-- **The inequality `eq:v`**, `|v_i| ≤ 2 ‖ω_i‖ ∏_{l<i} det_l`. For the sum of the absolute values
of the coordinates the factor `2` is not needed, and there is equality. -/
theorem Orbit.norm_v_le (H : Orbit n D h v) (hi : i ≤ n) : |v i 0| + |v i 1| =
    (|omega (h i) (v i) e1| + |omega (h i) (v i) e2|) * |∏ l ∈ range i, (D l).det| := by
  obtain ⟨h1, h2⟩ := H.v_eq hi
  rw [h1, h2, abs_mul, abs_mul, abs_neg]; ring

/-- The bound for the terms of `eq:sigma`: `|b_k/(h_k^y h_{k+1}^y)| ≤ 4`, so `|t_k| ≤ 4 Δ_k`. -/
theorem term_le (B : Bounds n J D h) {k : ℕ} (hk : k < n) (Δ : ℝ) :
    |Δ * (D k 0 1 / (h k 0 * h (k + 1) 0))| ≤ 4 * |Δ| := by
  have h1 : |D k 0 1 / (h k 0 * h (k + 1) 0)| ≤ 4 := by
    have h2 : 0.96 ≤ |h k 0| := by
      rcases le_or_gt k J with hJ | hJ
      · exact B.early k hk.le hJ
      · exact le_trans (by norm_num) (B.late k hk.le hJ)
    rw [abs_div, abs_mul]
    rcases lt_or_ge k J with hJ | hJ
    · have h3 := B.early (k + 1) hk (by omega)
      calc |D k 0 1| / (|h k 0| * |h (k + 1) 0|) ≤ 3.05 / (0.96 * 0.96) :=
            div_le_div₀ (by norm_num) (B.b_early k hk hJ) (by norm_num) (by gcongr)
        _ ≤ 4 := by norm_num
    · have h3 := B.late (k + 1) hk (by omega)
      calc |D k 0 1| / (|h k 0| * |h (k + 1) 0|) ≤ 5.72 ^ 4 / (0.96 * 1e10) :=
            div_le_div₀ (by norm_num) (B.b_late k hk) (by norm_num) (by gcongr)
        _ ≤ 4 := by norm_num
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- The product of the determinants: `Δ_k ≤ (3.4e-7)^{ν_k - 1}`, where `ν_k` is the time number
`k` of `𝒩` (`ν_0 = 1`), because `0 < det DP ≤ 3.4e-7` by (F1) and a step from `ν_l` to `ν_{l+1}`
consists of `ν_{l+1} - ν_l` iterates of `P`. -/
lemma prod_det_le {ν : ℕ → ℕ} (hν0 : ν 0 = 1) (hν : ∀ l < n, ν l < ν (l + 1))
    (hdet : ∀ l < n, |(D l).det| ≤ 3.4e-7 ^ (ν (l + 1) - ν l)) {k : ℕ} (hk : k ≤ n) :
    1 ≤ ν k ∧ |∏ l ∈ range k, (D l).det| ≤ 3.4e-7 ^ (ν k - 1) := by
  induction k with
  | zero => simp [hν0]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := hν k (by omega)
    refine ⟨by omega, ?_⟩
    rw [prod_range_succ, abs_mul,
      show ν (k + 1) - 1 = (ν k - 1) + (ν (k + 1) - ν k) by omega, pow_add]
    exact mul_le_mul h2 (hdet k (by omega)) (abs_nonneg _) (by positivity)

/-- The tail of `eq:sigma`: "`|σ_n - σ_m| ≤ 8 (3.4e-7)^{n-1}`" (Lemma `le:stable`, Step 1), for the
terms between the times number `p` and `m`. -/
theorem tail_le (B : Bounds n J D h) {ν : ℕ → ℕ} (hν0 : ν 0 = 1) (hν : ∀ l < n, ν l < ν (l + 1))
    (hdet : ∀ l < n, |(D l).det| ≤ 3.4e-7 ^ (ν (l + 1) - ν l)) {p m : ℕ} (hm : m ≤ n) :
    |∑ k ∈ Ico p m, (∏ l ∈ range k, (D l).det) * (D k 0 1 / (h k 0 * h (k + 1) 0))| ≤
      8 * 3.4e-7 ^ (ν p - 1) := by
  rcases lt_or_ge p m with hpm | hpm
  swap
  · rw [Ico_eq_empty (by omega), sum_empty, abs_zero]; positivity
  -- `ν_{p+j} ≥ ν_p + j`
  have hmono : ∀ j, p + j < m → ν p + j ≤ ν (p + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hν (p + j) (by omega)
      rw [show p + (j + 1) = p + j + 1 by ring]; omega
  have h0 := (prod_det_le hν0 hν hdet (show p ≤ n by omega)).1
  have hterm : ∀ j ∈ range (m - p), |(∏ l ∈ range (p + j), (D l).det) *
      (D (p + j) 0 1 / (h (p + j) 0 * h (p + j + 1) 0))| ≤
        4 * 3.4e-7 ^ (ν p - 1) * (1 / 2) ^ j := by
    intro j hj
    have hj := mem_range.1 hj
    refine (term_le B (by omega) _).trans ?_
    have h1 := (prod_det_le hν0 hν hdet (show p + j ≤ n by omega)).2
    have h2 := hmono j (by omega)
    have h3 : (3.4e-7 : ℝ) ^ (ν (p + j) - 1) ≤ 3.4e-7 ^ (ν p - 1 + j) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 : (3.4e-7 : ℝ) ^ j ≤ (1 / 2) ^ j := by gcongr; norm_num
    calc 4 * |∏ l ∈ range (p + j), (D l).det| ≤ 4 * (3.4e-7 ^ (ν p - 1) * 3.4e-7 ^ j) := by
          rw [← pow_add]; gcongr; exact h1.trans h3
      _ ≤ 4 * (3.4e-7 ^ (ν p - 1) * (1 / 2) ^ j) := by gcongr
      _ = _ := by ring
  rw [sum_Ico_eq_sum_range]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  have h5 : ∑ j ∈ range (m - p), (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < (1 / 2) ^ (m - p) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  calc 4 * (3.4e-7 : ℝ) ^ (ν p - 1) * ∑ j ∈ range (m - p), (1 / 2 : ℝ) ^ j
      ≤ 4 * 3.4e-7 ^ (ν p - 1) * 2 := by gcongr
    _ = _ := by ring

/-! ### The hypotheses are compatible -/

/-- One large step, then steps that keep the horizontal vector. All vertical vectors are
contracted by `1e-7`, and `b = 1`. -/
noncomputable def exD (i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![if i = 0 then 1e10 else 1, 1; 0, 1e-7]

/-- The images of `(1, 0)`. -/
noncomputable def exh (i : ℕ) : Vec := ![if i = 0 then 1 else 1e10, 0]

/-- The preimages of a vertical vector, for two steps. -/
noncomputable def exv (i : ℕ) : Vec :=
  if i = 0 then ![-(1 + 1e-7) / 1e10, 1] else if i = 1 then ![-1e-7, 1e-7] else ![0, 1e-7 ^ 2]

/-- The hypotheses `Orbit` and `Bounds` are satisfied by an example with two steps. -/
theorem consistent : Orbit 2 exD exh exv ∧ Bounds 2 0 exD exh := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    interval_cases i <;> ext j <;> fin_cases j <;>
      simp [exD, exh, mulVec, dotProduct, Fin.sum_univ_two]
  · intro i hi
    interval_cases i <;> ext j <;> fin_cases j <;>
      norm_num [exD, exv, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [exh]
  · simp [exv]
  · simp [exv]
  · intro i hi
    interval_cases i <;> norm_num [exh]
  · intro i hi
    interval_cases i <;> norm_num [exD, det_fin_two]
  · intro i _ hi
    interval_cases i
    norm_num [exh]
  · intro i _ hi
    norm_num [exh, show i ≠ 0 by omega]
  · intro i hi
    interval_cases i <;> norm_num [tau, exD, exh, det_fin_two, abs_le]
  · intro i _ hi; omega
  · intro i _; norm_num [exD]
  · intro i _
    have : exh i 1 = 0 := by simp [exh]
    rw [this, abs_zero]; positivity

end RosslerNewhouse.StableLeaves
