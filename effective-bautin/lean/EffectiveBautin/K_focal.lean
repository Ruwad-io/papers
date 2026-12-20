import Mathlib

/-!
# Article K — `lem:vn` : la fonction de Lyapunov formelle et les premières valeurs focales

Récurrence de `sec:lyap` transcrite coefficient par coefficient. Un polynôme homogène de degré `j`
en `(z, w)` est représenté par ses coefficients `f : ℤ → ℂ` (`f l` = coefficient de `z^l w^{j-l}`,
nul hors de `[0, j]`). Pour `Q = (Az²+bzw+Cw²)∂_z + (Āw²+bzw+C̄z²)∂_w` (avec `A = a+ic`, `C = d+ie`,
`B = b` réel), le coefficient de `z^m w^{j+1-m}` dans `QF` est
`A(m-1)f_{m-1} + b m f_m + C(m+1)f_{m+1} + Ā(j-m)f_m + b(j-m+1)f_{m-1} + C̄(j-m+2)f_{m-2}`
(`Qc`). `J = i(z∂_z - w∂_w)` agit sur `z^l w^{j-l}` par `i(2l-j)`. `H₂ = zw` et
`J H_{j+1} = -Q H_j + [Q H_j]_diag`, `[H_{j+1}]_diag = 0` (`Hc`, `J_rec`). `v_n` est le
coefficient de `(zw)^{(n+2)/2}` dans `Q H_{n+1}` (`vn`).

Résultats : `v2_eq` (`v₂ = -2bc = -2g₁`, donc `T₁(v₂) = -2`) ; `v4_eq` (formule explicite) et
`v4_ideal` (`v₄ = g₁·X + (-2/3)·g₂`, donc `v₄ ∈ 𝓘` et `T₂(v₄) = -2/3`, `T₁(v₄) = X`).
-/

namespace EffectiveBautin
namespace Focal

open Complex

/-- Coefficient `m` of `Q F` for `F` homogeneous of degree `j` with coefficients `f`. -/
noncomputable def Qc (a b c d e : ℝ) (j : ℕ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  ((a : ℂ) + c * I) * (m - 1) * f (m - 1) + b * m * f m + ((d : ℂ) + e * I) * (m + 1) * f (m + 1) +
  ((a : ℂ) - c * I) * ((j : ℂ) - m) * f m + b * ((j : ℂ) - m + 1) * f (m - 1) +
  ((d : ℂ) - e * I) * ((j : ℂ) - m + 2) * f (m - 2)

/-- Coefficients of `H_j`. -/
noncomputable def Hc (a b c d e : ℝ) : ℕ → ℤ → ℂ
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | 2 => fun m => if m = 1 then 1 else 0
  | (j + 3) => fun m => if 2 * m = (j : ℤ) + 3 then 0 else
      I * Qc a b c d e (j + 2) (Hc a b c d e (j + 2)) m / (2 * (m : ℂ) - ((j : ℂ) + 3))

/-- The recursion `J H_{j+1} = -Q H_j` off the diagonal (`J` acts by `i(2m - (j+1))`). -/
theorem J_rec (a b c d e : ℝ) (j : ℕ) (m : ℤ) (hm : 2 * m ≠ (j : ℤ) + 3) :
    I * (2 * (m : ℂ) - ((j : ℂ) + 3)) * Hc a b c d e (j + 3) m =
      -(Qc a b c d e (j + 2) (Hc a b c d e (j + 2)) m) := by
  have h : (2 * (m : ℂ) - ((j : ℂ) + 3)) ≠ 0 := by
    intro h0
    apply hm
    have : ((2 * m - ((j : ℤ) + 3) : ℤ) : ℂ) = 0 := by push_cast; exact h0
    exact_mod_cast sub_eq_zero.mp (Int.cast_eq_zero.mp this)
  simp only [Hc, hm, if_false]
  field_simp
  rw [I_sq]; ring

/-- Żołądek's generators (`B = b` real). -/
def g1F (b c : ℝ) : ℝ := b * c
def g2F (a b e : ℝ) : ℝ := b * e * (2 * a + b) * (a - 2 * b)
def g3F (a b d e : ℝ) : ℝ := b ^ 2 * e * (2 * a + b) * (b ^ 2 - d ^ 2 - e ^ 2)

/-- `v_n`: coefficient of `(zw)^{(n+2)/2}` in `Q H_{n+1}`. -/
noncomputable def vn (a b c d e : ℝ) (n : ℕ) : ℂ :=
  Qc a b c d e (n + 1) (Hc a b c d e (n + 1)) (((n : ℤ) + 2) / 2)

lemma Hc_succ (a b c d e : ℝ) (j : ℕ) (m : ℤ) : Hc a b c d e (j + 3) m =
    if 2 * m = (j : ℤ) + 3 then 0 else
      I * Qc a b c d e (j + 2) (Hc a b c d e (j + 2)) m / (2 * (m : ℂ) - ((j : ℂ) + 3)) := rfl

/-- `H_j` has no monomial `z^m w^{j-m}` outside `0 ≤ m ≤ j`. -/
theorem Hc_out (a b c d e : ℝ) (j : ℕ) : ∀ m : ℤ, (m < 0 ∨ (j : ℤ) < m) → Hc a b c d e j m = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro m hm
    match j, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => simp only [Hc]; split_ifs with h <;> [omega; rfl]
    | (k + 3), ih =>
      rw [Hc_succ]
      split_ifs with h
      · rfl
      have ih' := ih (k + 2) (by omega)
      have hQ : Qc a b c d e (k + 2) (Hc a b c d e (k + 2)) m = 0 := by
        unfold Qc
        rcases hm with hm | hm
        · have h1 : Hc a b c d e (k + 2) (m - 1) = 0 := ih' _ (Or.inl (by omega))
          have h2 : Hc a b c d e (k + 2) m = 0 := ih' _ (Or.inl hm)
          have h4 : Hc a b c d e (k + 2) (m - 2) = 0 := ih' _ (Or.inl (by omega))
          have h3 : ((m : ℂ) + 1) * Hc a b c d e (k + 2) (m + 1) = 0 := by
            rcases lt_or_eq_of_le (show m + 1 ≤ 0 by omega) with h' | h'
            · rw [ih' _ (Or.inl h'), mul_zero]
            · have : (m : ℂ) + 1 = 0 := by exact_mod_cast h'
              rw [this, zero_mul]
          rw [h1, h2, h4]
          linear_combination ((d : ℂ) + e * I) * h3
        · push_cast at hm
          have h1 : Hc a b c d e (k + 2) (m - 1) = 0 := ih' _ (Or.inr (by push_cast; omega))
          have h2 : Hc a b c d e (k + 2) m = 0 := ih' _ (Or.inr (by push_cast; omega))
          have h3 : Hc a b c d e (k + 2) (m + 1) = 0 := ih' _ (Or.inr (by push_cast; omega))
          have h4 : (((k + 2 : ℕ) : ℂ) - m + 2) * Hc a b c d e (k + 2) (m - 2) = 0 := by
            rcases lt_or_eq_of_le (show (k : ℤ) + 2 ≤ m - 2 by omega) with h' | h'
            · rw [ih' _ (Or.inr (by push_cast; omega)), mul_zero]
            · have : ((k + 2 : ℕ) : ℂ) - m + 2 = 0 := by
                have : (m : ℂ) = (k : ℂ) + 4 := by
                  have h'' : m = (k : ℤ) + 4 := by omega
                  rw [h'']; push_cast; ring
                rw [this]; push_cast; ring
              rw [this, zero_mul]
          rw [h1, h2, h3]
          linear_combination ((d : ℂ) - e * I) * h4
      rw [hQ, mul_zero, zero_div]

lemma I3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
lemma I4 : I ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
lemma I5 : I ^ 5 = I := by rw [pow_succ, I4]; ring
lemma I6 : I ^ 6 = -1 := by rw [pow_succ, I5, I_mul_I]
lemma I7 : I ^ 7 = -I := by rw [pow_succ, I6]; ring
lemma I8 : I ^ 8 = 1 := by rw [pow_succ, I7]; rw [neg_mul, I_mul_I, neg_neg]

set_option maxRecDepth 100000
section explicit
variable (a b c d e : ℝ)

lemma H2v (m : ℤ) : Hc a b c d e 2 m = if m = 1 then 1 else 0 := rfl

lemma H2_n2 : Hc a b c d e 2 (-2) = 0 := Hc_out a b c d e 2 (-2) (by norm_num)

lemma H2_n1 : Hc a b c d e 2 (-1) = 0 := Hc_out a b c d e 2 (-1) (by norm_num)

lemma H2_3 : Hc a b c d e 2 (3) = 0 := Hc_out a b c d e 2 (3) (by norm_num)

lemma H2_4 : Hc a b c d e 2 (4) = 0 := Hc_out a b c d e 2 (4) (by norm_num)

lemma H3_n2 : Hc a b c d e 3 (-2) = 0 := Hc_out a b c d e 3 (-2) (by norm_num)

lemma H3_n1 : Hc a b c d e 3 (-1) = 0 := Hc_out a b c d e 3 (-1) (by norm_num)

lemma H3_4 : Hc a b c d e 3 (4) = 0 := Hc_out a b c d e 3 (4) (by norm_num)

lemma H3_5 : Hc a b c d e 3 (5) = 0 := Hc_out a b c d e 3 (5) (by norm_num)

lemma H4_n2 : Hc a b c d e 4 (-2) = 0 := Hc_out a b c d e 4 (-2) (by norm_num)

lemma H4_n1 : Hc a b c d e 4 (-1) = 0 := Hc_out a b c d e 4 (-1) (by norm_num)

lemma H4_5 : Hc a b c d e 4 (5) = 0 := Hc_out a b c d e 4 (5) (by norm_num)

lemma H4_6 : Hc a b c d e 4 (6) = 0 := Hc_out a b c d e 4 (6) (by norm_num)

lemma H5_n2 : Hc a b c d e 5 (-2) = 0 := Hc_out a b c d e 5 (-2) (by norm_num)

lemma H5_n1 : Hc a b c d e 5 (-1) = 0 := Hc_out a b c d e 5 (-1) (by norm_num)

lemma H5_6 : Hc a b c d e 5 (6) = 0 := Hc_out a b c d e 5 (6) (by norm_num)

lemma H5_7 : Hc a b c d e 5 (7) = 0 := Hc_out a b c d e 5 (7) (by norm_num)

lemma H6_n2 : Hc a b c d e 6 (-2) = 0 := Hc_out a b c d e 6 (-2) (by norm_num)

lemma H6_n1 : Hc a b c d e 6 (-1) = 0 := Hc_out a b c d e 6 (-1) (by norm_num)

lemma H6_7 : Hc a b c d e 6 (7) = 0 := Hc_out a b c d e 6 (7) (by norm_num)

lemma H6_8 : Hc a b c d e 6 (8) = 0 := Hc_out a b c d e 6 (8) (by norm_num)

lemma H7_n2 : Hc a b c d e 7 (-2) = 0 := Hc_out a b c d e 7 (-2) (by norm_num)

lemma H7_n1 : Hc a b c d e 7 (-1) = 0 := Hc_out a b c d e 7 (-1) (by norm_num)

lemma H7_8 : Hc a b c d e 7 (8) = 0 := Hc_out a b c d e 7 (8) (by norm_num)

lemma H7_9 : Hc a b c d e 7 (9) = 0 := Hc_out a b c d e 7 (9) (by norm_num)

lemma H3_0 : Hc a b c d e 3 0 = (((1/3) * e : ℝ) : ℂ) + (((-1/3) * d : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 3 0 = Hc a b c d e (0 + 3) 0 from rfl, Hc_succ]
  norm_num [Qc, H2v]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H3_1 : Hc a b c d e 3 1 = (((-1) * c : ℝ) : ℂ) + (((-1) * b + (-1) * a : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 3 1 = Hc a b c d e (0 + 3) 1 from rfl, Hc_succ]
  norm_num [Qc, H2v]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H3_2 : Hc a b c d e 3 2 = (((-1) * c : ℝ) : ℂ) + (((1) * b + (1) * a : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 3 2 = Hc a b c d e (0 + 3) 2 from rfl, Hc_succ]
  norm_num [Qc, H2v]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H3_3 : Hc a b c d e 3 3 = (((1/3) * e : ℝ) : ℂ) + (((1/3) * d : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 3 3 = Hc a b c d e (0 + 3) 3 from rfl, Hc_succ]
  norm_num [Qc, H2v]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H4_0 : Hc a b c d e 4 0 = (((-1/2) * c * e + (-1/4) * b * d + (-1/2) * a * d : ℝ) : ℂ) + (((1/2) * c * d + (-1/4) * b * e + (-1/2) * a * e : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 4 0 = Hc a b c d e (1 + 3) 0 from rfl, Hc_succ]
  norm_num [Qc, H3_n2, H3_n1, H3_0, H3_1]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H4_1 : Hc a b c d e 4 1 = (((-1) * c * e + (1) * c^2 + (1/2) * b * d + (-1/2) * b^2 + (1) * a * d + (-3/2) * a * b + (-1) * a^2 : ℝ) : ℂ) + (((1) * c * d + (1/2) * b * e + (3/2) * b * c + (1) * a * e + (2) * a * c : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 4 1 = Hc a b c d e (1 + 3) 1 from rfl, Hc_succ]
  norm_num [Qc, H3_n1, H3_0, H3_1, H3_2]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H4_2 : Hc a b c d e 4 2 = ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 4 2 = Hc a b c d e (1 + 3) 2 from rfl, Hc_succ]
  norm_num [Qc, H3_0, H3_1, H3_2, H3_3]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H4_3 : Hc a b c d e 4 3 = (((-1) * c * e + (1) * c^2 + (1/2) * b * d + (-1/2) * b^2 + (1) * a * d + (-3/2) * a * b + (-1) * a^2 : ℝ) : ℂ) + (((-1) * c * d + (-1/2) * b * e + (-3/2) * b * c + (-1) * a * e + (-2) * a * c : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 4 3 = Hc a b c d e (1 + 3) 3 from rfl, Hc_succ]
  norm_num [Qc, H3_1, H3_2, H3_3, H3_4]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H4_4 : Hc a b c d e 4 4 = (((-1/2) * c * e + (-1/4) * b * d + (-1/2) * a * d : ℝ) : ℂ) + (((-1/2) * c * d + (1/4) * b * e + (1/2) * a * e : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 4 4 = Hc a b c d e (1 + 3) 4 from rfl, Hc_succ]
  norm_num [Qc, H3_2, H3_3, H3_4, H3_5]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H5_0 : Hc a b c d e 5 0 = (((-1/5) * c * e^2 + (1/5) * c * d^2 + (3/5) * c^2 * e + (1/5) * b * d * e + (1/2) * b * c * d + (-1/10) * b^2 * e + (2/5) * a * d * e + (6/5) * a * c * d + (-1/2) * a * b * e + (-3/5) * a^2 * e : ℝ) : ℂ) + (((2/5) * c * d * e + (-3/5) * c^2 * d + (1/10) * b * e^2 + (-1/10) * b * d^2 + (1/2) * b * c * e + (1/10) * b^2 * d + (1/5) * a * e^2 + (-1/5) * a * d^2 + (6/5) * a * c * e + (1/2) * a * b * d + (3/5) * a^2 * d : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 5 0 = Hc a b c d e (2 + 3) 0 from rfl, Hc_succ]
  norm_num [Qc, H4_n2, H4_n1, H4_0, H4_1]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H5_1 : Hc a b c d e 5 1 = (((1) * c^2 * e + (-1) * c^3 + (1/2) * b * c * d + (-1/6) * b^2 * e + (1) * b^2 * c + (1/6) * a * b * e + (11/3) * a * b * c + (1) * a^2 * e + (3) * a^2 * c : ℝ) : ℂ) + (((-1) * c^2 * d + (1/2) * b * c * e + (-11/6) * b * c^2 + (1/6) * b^2 * d + (1/6) * b^3 + (-3) * a * c^2 + (-1/6) * a * b * d + (1) * a * b^2 + (-1) * a^2 * d + (11/6) * a^2 * b + (1) * a^3 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 5 1 = Hc a b c d e (2 + 3) 1 from rfl, Hc_succ]
  norm_num [Qc, H4_n1, H4_0, H4_1, H4_2]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H5_2 : Hc a b c d e 5 2 = (((-1) * c * e^2 + (-1) * c * d^2 + (2) * c^2 * e + (1) * c^3 + (-1) * b * c * d + (4) * b^2 * c + (-4) * a * c * d + (-1) * a * b * e + (6) * a * b * c + (-2) * a^2 * e + (1) * a^2 * c : ℝ) : ℂ) + (((-2) * c^2 * d + (-1/2) * b * e^2 + (-1/2) * b * d^2 + (-1) * b * c * e + (-3/2) * b * c^2 + (3/2) * b^3 + (-1) * a * e^2 + (-1) * a * d^2 + (-4) * a * c * e + (1) * a * c^2 + (1) * a * b * d + (5) * a * b^2 + (2) * a^2 * d + (9/2) * a^2 * b + (1) * a^3 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 5 2 = Hc a b c d e (2 + 3) 2 from rfl, Hc_succ]
  norm_num [Qc, H4_0, H4_1, H4_2, H4_3]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H5_3 : Hc a b c d e 5 3 = (((-1) * c * e^2 + (-1) * c * d^2 + (2) * c^2 * e + (1) * c^3 + (-1) * b * c * d + (4) * b^2 * c + (-4) * a * c * d + (-1) * a * b * e + (6) * a * b * c + (-2) * a^2 * e + (1) * a^2 * c : ℝ) : ℂ) + (((2) * c^2 * d + (1/2) * b * e^2 + (1/2) * b * d^2 + (1) * b * c * e + (3/2) * b * c^2 + (-3/2) * b^3 + (1) * a * e^2 + (1) * a * d^2 + (4) * a * c * e + (-1) * a * c^2 + (-1) * a * b * d + (-5) * a * b^2 + (-2) * a^2 * d + (-9/2) * a^2 * b + (-1) * a^3 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 5 3 = Hc a b c d e (2 + 3) 3 from rfl, Hc_succ]
  norm_num [Qc, H4_1, H4_2, H4_3, H4_4]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H5_4 : Hc a b c d e 5 4 = (((1) * c^2 * e + (-1) * c^3 + (1/2) * b * c * d + (-1/6) * b^2 * e + (1) * b^2 * c + (1/6) * a * b * e + (11/3) * a * b * c + (1) * a^2 * e + (3) * a^2 * c : ℝ) : ℂ) + (((1) * c^2 * d + (-1/2) * b * c * e + (11/6) * b * c^2 + (-1/6) * b^2 * d + (-1/6) * b^3 + (3) * a * c^2 + (1/6) * a * b * d + (-1) * a * b^2 + (1) * a^2 * d + (-11/6) * a^2 * b + (-1) * a^3 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 5 4 = Hc a b c d e (2 + 3) 4 from rfl, Hc_succ]
  norm_num [Qc, H4_2, H4_3, H4_4, H4_5]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H5_5 : Hc a b c d e 5 5 = (((-1/5) * c * e^2 + (1/5) * c * d^2 + (3/5) * c^2 * e + (1/5) * b * d * e + (1/2) * b * c * d + (-1/10) * b^2 * e + (2/5) * a * d * e + (6/5) * a * c * d + (-1/2) * a * b * e + (-3/5) * a^2 * e : ℝ) : ℂ) + (((-2/5) * c * d * e + (3/5) * c^2 * d + (-1/10) * b * e^2 + (1/10) * b * d^2 + (-1/2) * b * c * e + (-1/10) * b^2 * d + (-1/5) * a * e^2 + (1/5) * a * d^2 + (-6/5) * a * c * e + (-1/2) * a * b * d + (-3/5) * a^2 * d : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 5 5 = Hc a b c d e (2 + 3) 5 from rfl, Hc_succ]
  norm_num [Qc, H4_3, H4_4, H4_5, H4_6]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H6_0 : Hc a b c d e 6 0 = (((1/3) * c^2 * e^2 + (-1/3) * c^2 * d^2 + (-2/3) * c^3 * e + (-13/18) * b * c^2 * d + (-1/36) * b^2 * e^2 + (1/36) * b^2 * d^2 + (1/4) * b^2 * c * e + (1/36) * b^3 * d + (-2) * a * c^2 * d + (1/9) * a * b * e^2 + (-1/9) * a * b * d^2 + (13/9) * a * b * c * e + (1/4) * a * b^2 * d + (1/3) * a^2 * e^2 + (-1/3) * a^2 * d^2 + (2) * a^2 * c * e + (13/18) * a^2 * b * d + (2/3) * a^3 * d : ℝ) : ℂ) + (((-2/3) * c^2 * d * e + (2/3) * c^3 * d + (-13/18) * b * c^2 * e + (1/18) * b^2 * d * e + (-1/4) * b^2 * c * d + (1/36) * b^3 * e + (-2) * a * c^2 * e + (-2/9) * a * b * d * e + (-13/9) * a * b * c * d + (1/4) * a * b^2 * e + (-2/3) * a^2 * d * e + (-2) * a^2 * c * d + (13/18) * a^2 * b * e + (2/3) * a^3 * e : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 6 0 = Hc a b c d e (3 + 3) 0 from rfl, Hc_succ]
  norm_num [Qc, H5_n2, H5_n1, H5_0, H5_1]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H6_1 : Hc a b c d e 6 1 = (((-1/2) * c * e^3 + (-1/2) * c * d^2 * e + (1) * c^2 * e^2 + (-1) * c^2 * d^2 + (-1/2) * c^3 * e + (1) * c^4 + (-1/4) * b * d * e^2 + (-1/4) * b * d^3 + (-1/2) * b * c * d * e + (-9/4) * b * c^2 * d + (1/8) * b^2 * e^2 + (-1/8) * b^2 * d^2 + (35/12) * b^2 * c * e + (-35/24) * b^2 * c^2 + (11/12) * b^3 * d + (1/24) * b^4 + (-1/2) * a * d * e^2 + (-1/2) * a * d^3 + (-4) * a * c * d * e + (-1/2) * a * c^2 * d + (-1/4) * a * b * e^2 + (1/4) * a * b * d^2 + (29/6) * a * b * c * e + (-25/4) * a * b * c^2 + (13/4) * a * b^2 * d + (5/12) * a * b^3 + (-1) * a^2 * e^2 + (1) * a^2 * d^2 + (-1/2) * a^2 * c * e + (-6) * a^2 * c^2 + (31/12) * a^2 * b * d + (35/24) * a^2 * b^2 + (-1/2) * a^3 * d + (25/12) * a^3 * b + (1) * a^4 : ℝ) : ℂ) + (((1/2) * c * d * e^2 + (1/2) * c * d^3 + (-2) * c^2 * d * e + (1/2) * c^3 * d + (-1/4) * b * e^3 + (-1/4) * b * d^2 * e + (-1/4) * b * c * e^2 + (1/4) * b * c * d^2 + (-9/4) * b * c^2 * e + (25/12) * b * c^3 + (-1/4) * b^2 * d * e + (-35/12) * b^2 * c * d + (11/12) * b^3 * e + (-5/12) * b^3 * c + (-1/2) * a * e^3 + (-1/2) * a * d^2 * e + (-2) * a * c * e^2 + (2) * a * c * d^2 + (-1/2) * a * c^2 * e + (4) * a * c^3 + (1/2) * a * b * d * e + (-29/6) * a * b * c * d + (13/4) * a * b^2 * e + (-35/12) * a * b^2 * c + (2) * a^2 * d * e + (1/2) * a^2 * c * d + (31/12) * a^2 * b * e + (-25/4) * a^2 * b * c + (-1/2) * a^3 * e + (-4) * a^3 * c : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 6 1 = Hc a b c d e (3 + 3) 1 from rfl, Hc_succ]
  norm_num [Qc, H5_n1, H5_0, H5_1, H5_2]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H6_2 : Hc a b c d e 6 2 = (((-1) * c * e^3 + (-1) * c * d^2 * e + (3) * c^2 * e^2 + (3) * c^2 * d^2 + (-1) * c^3 * e + (-2) * c^4 + (1/2) * b * d * e^2 + (1/2) * b * d^3 + (-1/4) * b^2 * e^2 + (-1/4) * b^2 * d^2 + (71/12) * b^2 * c * e + (-32/3) * b^2 * c^2 + (-23/12) * b^3 * d + (11/6) * b^4 + (1) * a * d * e^2 + (1) * a * d^3 + (1) * a * c^2 * d + (-2) * a * b * e^2 + (-2) * a * b * d^2 + (16/3) * a * b * c * e + (-46/3) * a * b * c^2 + (-27/4) * a * b^2 * d + (28/3) * a * b^3 + (-3) * a^2 * e^2 + (-3) * a^2 * d^2 + (-1) * a^2 * c * e + (-16/3) * a^2 * b * d + (97/6) * a^2 * b^2 + (1) * a^3 * d + (32/3) * a^3 * b + (2) * a^4 : ℝ) : ℂ) + (((1) * c * d * e^2 + (1) * c * d^3 + (1) * c^3 * d + (1/2) * b * e^3 + (1/2) * b * d^2 * e + (2) * b * c * e^2 + (2) * b * c * d^2 + (7/3) * b * c^3 + (-71/12) * b^2 * c * d + (-23/12) * b^3 * e + (-49/6) * b^3 * c + (1) * a * e^3 + (1) * a * d^2 * e + (6) * a * c * e^2 + (6) * a * c * d^2 + (1) * a * c^2 * e + (-4) * a * c^3 + (-16/3) * a * b * c * d + (-27/4) * a * b^2 * e + (-161/6) * a * b^2 * c + (1) * a^2 * c * d + (-16/3) * a^2 * b * e + (-71/3) * a^2 * b * c + (1) * a^3 * e + (-4) * a^3 * c : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 6 2 = Hc a b c d e (3 + 3) 2 from rfl, Hc_succ]
  norm_num [Qc, H5_0, H5_1, H5_2, H5_3]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H6_3 : Hc a b c d e 6 3 = ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 6 3 = Hc a b c d e (3 + 3) 3 from rfl, Hc_succ]
  norm_num [Qc, H5_1, H5_2, H5_3, H5_4]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H6_4 : Hc a b c d e 6 4 = (((-1) * c * e^3 + (-1) * c * d^2 * e + (3) * c^2 * e^2 + (3) * c^2 * d^2 + (-1) * c^3 * e + (-2) * c^4 + (1/2) * b * d * e^2 + (1/2) * b * d^3 + (-1/4) * b^2 * e^2 + (-1/4) * b^2 * d^2 + (71/12) * b^2 * c * e + (-32/3) * b^2 * c^2 + (-23/12) * b^3 * d + (11/6) * b^4 + (1) * a * d * e^2 + (1) * a * d^3 + (1) * a * c^2 * d + (-2) * a * b * e^2 + (-2) * a * b * d^2 + (16/3) * a * b * c * e + (-46/3) * a * b * c^2 + (-27/4) * a * b^2 * d + (28/3) * a * b^3 + (-3) * a^2 * e^2 + (-3) * a^2 * d^2 + (-1) * a^2 * c * e + (-16/3) * a^2 * b * d + (97/6) * a^2 * b^2 + (1) * a^3 * d + (32/3) * a^3 * b + (2) * a^4 : ℝ) : ℂ) + (((-1) * c * d * e^2 + (-1) * c * d^3 + (-1) * c^3 * d + (-1/2) * b * e^3 + (-1/2) * b * d^2 * e + (-2) * b * c * e^2 + (-2) * b * c * d^2 + (-7/3) * b * c^3 + (71/12) * b^2 * c * d + (23/12) * b^3 * e + (49/6) * b^3 * c + (-1) * a * e^3 + (-1) * a * d^2 * e + (-6) * a * c * e^2 + (-6) * a * c * d^2 + (-1) * a * c^2 * e + (4) * a * c^3 + (16/3) * a * b * c * d + (27/4) * a * b^2 * e + (161/6) * a * b^2 * c + (-1) * a^2 * c * d + (16/3) * a^2 * b * e + (71/3) * a^2 * b * c + (-1) * a^3 * e + (4) * a^3 * c : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 6 4 = Hc a b c d e (3 + 3) 4 from rfl, Hc_succ]
  norm_num [Qc, H5_2, H5_3, H5_4, H5_5]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H6_5 : Hc a b c d e 6 5 = (((-1/2) * c * e^3 + (-1/2) * c * d^2 * e + (1) * c^2 * e^2 + (-1) * c^2 * d^2 + (-1/2) * c^3 * e + (1) * c^4 + (-1/4) * b * d * e^2 + (-1/4) * b * d^3 + (-1/2) * b * c * d * e + (-9/4) * b * c^2 * d + (1/8) * b^2 * e^2 + (-1/8) * b^2 * d^2 + (35/12) * b^2 * c * e + (-35/24) * b^2 * c^2 + (11/12) * b^3 * d + (1/24) * b^4 + (-1/2) * a * d * e^2 + (-1/2) * a * d^3 + (-4) * a * c * d * e + (-1/2) * a * c^2 * d + (-1/4) * a * b * e^2 + (1/4) * a * b * d^2 + (29/6) * a * b * c * e + (-25/4) * a * b * c^2 + (13/4) * a * b^2 * d + (5/12) * a * b^3 + (-1) * a^2 * e^2 + (1) * a^2 * d^2 + (-1/2) * a^2 * c * e + (-6) * a^2 * c^2 + (31/12) * a^2 * b * d + (35/24) * a^2 * b^2 + (-1/2) * a^3 * d + (25/12) * a^3 * b + (1) * a^4 : ℝ) : ℂ) + (((-1/2) * c * d * e^2 + (-1/2) * c * d^3 + (2) * c^2 * d * e + (-1/2) * c^3 * d + (1/4) * b * e^3 + (1/4) * b * d^2 * e + (1/4) * b * c * e^2 + (-1/4) * b * c * d^2 + (9/4) * b * c^2 * e + (-25/12) * b * c^3 + (1/4) * b^2 * d * e + (35/12) * b^2 * c * d + (-11/12) * b^3 * e + (5/12) * b^3 * c + (1/2) * a * e^3 + (1/2) * a * d^2 * e + (2) * a * c * e^2 + (-2) * a * c * d^2 + (1/2) * a * c^2 * e + (-4) * a * c^3 + (-1/2) * a * b * d * e + (29/6) * a * b * c * d + (-13/4) * a * b^2 * e + (35/12) * a * b^2 * c + (-2) * a^2 * d * e + (-1/2) * a^2 * c * d + (-31/12) * a^2 * b * e + (25/4) * a^2 * b * c + (1/2) * a^3 * e + (4) * a^3 * c : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 6 5 = Hc a b c d e (3 + 3) 5 from rfl, Hc_succ]
  norm_num [Qc, H5_3, H5_4, H5_5, H5_6]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H6_6 : Hc a b c d e 6 6 = (((1/3) * c^2 * e^2 + (-1/3) * c^2 * d^2 + (-2/3) * c^3 * e + (-13/18) * b * c^2 * d + (-1/36) * b^2 * e^2 + (1/36) * b^2 * d^2 + (1/4) * b^2 * c * e + (1/36) * b^3 * d + (-2) * a * c^2 * d + (1/9) * a * b * e^2 + (-1/9) * a * b * d^2 + (13/9) * a * b * c * e + (1/4) * a * b^2 * d + (1/3) * a^2 * e^2 + (-1/3) * a^2 * d^2 + (2) * a^2 * c * e + (13/18) * a^2 * b * d + (2/3) * a^3 * d : ℝ) : ℂ) + (((2/3) * c^2 * d * e + (-2/3) * c^3 * d + (13/18) * b * c^2 * e + (-1/18) * b^2 * d * e + (1/4) * b^2 * c * d + (-1/36) * b^3 * e + (2) * a * c^2 * e + (2/9) * a * b * d * e + (13/9) * a * b * c * d + (-1/4) * a * b^2 * e + (2/3) * a^2 * d * e + (2) * a^2 * c * d + (-13/18) * a^2 * b * e + (-2/3) * a^3 * e : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 6 6 = Hc a b c d e (3 + 3) 6 from rfl, Hc_succ]
  norm_num [Qc, H5_4, H5_5, H5_6, H5_7]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H7_0 : Hc a b c d e 7 0 = (((-1/14) * c * e^4 + (1/14) * c * d^4 + (1/7) * c^2 * e^3 + (-3/7) * c^2 * d^2 * e + (-5/14) * c^3 * e^2 + (5/14) * c^3 * d^2 + (5/7) * c^4 * e + (-1/14) * b * d * e^3 + (-1/14) * b * d^3 * e + (-3/28) * b * c * d * e^2 + (1/28) * b * c * d^3 + (-9/14) * b * c^2 * d * e + (11/12) * b * c^3 * d + (1/56) * b^2 * e^3 + (-3/56) * b^2 * d^2 * e + (37/84) * b^2 * c * e^2 + (-37/84) * b^2 * c * d^2 + (-71/168) * b^2 * c^2 * e + (11/42) * b^3 * d * e + (-1/12) * b^3 * c * d + (1/168) * b^4 * e + (-1/7) * a * d * e^3 + (-1/7) * a * d^3 * e + (-6/7) * a * c * d * e^2 + (2/7) * a * c * d^3 + (-5/7) * a * c^2 * d * e + (20/7) * a * c^3 * d + (-1/28) * a * b * e^3 + (3/28) * a * b * d^2 * e + (25/42) * a * b * c * e^2 + (-25/42) * a * b * c * d^2 + (-11/4) * a * b * c^2 * e + (41/42) * a * b^2 * d * e + (-71/84) * a * b^2 * c * d + (1/12) * a * b^3 * e + (-1/7) * a^2 * e^3 + (3/7) * a^2 * d^2 * e + (-5/14) * a^2 * c * e^2 + (5/14) * a^2 * c * d^2 + (-30/7) * a^2 * c^2 * e + (23/42) * a^2 * b * d * e + (-11/4) * a^2 * b * c * d + (71/168) * a^2 * b^2 * e + (-5/7) * a^3 * d * e + (-20/7) * a^3 * c * d + (11/12) * a^3 * b * e + (5/7) * a^4 * e : ℝ) : ℂ) + (((1/7) * c * d * e^3 + (1/7) * c * d^3 * e + (-3/7) * c^2 * d * e^2 + (1/7) * c^2 * d^3 + (5/7) * c^3 * d * e + (-5/7) * c^4 * d + (-1/28) * b * e^4 + (1/28) * b * d^4 + (-1/28) * b * c * e^3 + (3/28) * b * c * d^2 * e + (-9/28) * b * c^2 * e^2 + (9/28) * b * c^2 * d^2 + (11/12) * b * c^3 * e + (-3/56) * b^2 * d * e^2 + (1/56) * b^2 * d^3 + (-37/42) * b^2 * c * d * e + (71/168) * b^2 * c^2 * d + (11/84) * b^3 * e^2 + (-11/84) * b^3 * d^2 + (-1/12) * b^3 * c * e + (-1/168) * b^4 * d + (-1/14) * a * e^4 + (1/14) * a * d^4 + (-2/7) * a * c * e^3 + (6/7) * a * c * d^2 * e + (-5/14) * a * c^2 * e^2 + (5/14) * a * c^2 * d^2 + (20/7) * a * c^3 * e + (3/28) * a * b * d * e^2 + (-1/28) * a * b * d^3 + (-25/21) * a * b * c * d * e + (11/4) * a * b * c^2 * d + (41/84) * a * b^2 * e^2 + (-41/84) * a * b^2 * d^2 + (-71/84) * a * b^2 * c * e + (-1/12) * a * b^3 * d + (3/7) * a^2 * d * e^2 + (-1/7) * a^2 * d^3 + (5/7) * a^2 * c * d * e + (30/7) * a^2 * c^2 * d + (23/84) * a^2 * b * e^2 + (-23/84) * a^2 * b * d^2 + (-11/4) * a^2 * b * c * e + (-71/168) * a^2 * b^2 * d + (-5/14) * a^3 * e^2 + (5/14) * a^3 * d^2 + (-20/7) * a^3 * c * e + (-11/12) * a^3 * b * d + (-5/7) * a^4 * d : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 7 0 = Hc a b c d e (4 + 3) 0 from rfl, Hc_succ]
  norm_num [Qc, H6_n2, H6_n1, H6_0, H6_1]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H7_1 : Hc a b c d e 7 1 = (((-2/5) * c * e^4 + (2/5) * c * d^4 + (17/10) * c^2 * e^3 + (17/10) * c^2 * d^2 * e + (-7/5) * c^3 * e^2 + (7/5) * c^3 * d^2 + (-3/10) * c^4 * e + (-1) * c^5 + (2/5) * b * d * e^3 + (2/5) * b * d^3 * e + (23/20) * b * c * d * e^2 + (23/20) * b * c * d^3 + (-7/10) * b * c^2 * d * e + (49/12) * b * c^3 * d + (-3/20) * b^2 * e^3 + (-3/20) * b^2 * d^2 * e + (263/120) * b^2 * c * e^2 + (-263/120) * b^2 * c * d^2 + (-17/2) * b^2 * c^2 * e + (15/8) * b^2 * c^3 + (-91/60) * b^3 * d * e + (-76/15) * b^3 * c * d + (19/20) * b^4 * e + (-1/8) * b^4 * c + (4/5) * a * d * e^3 + (4/5) * a * d^3 * e + (17/5) * a * c * d * e^2 + (17/5) * a * c * d^3 + (14/5) * a * c^2 * d * e + (-3/5) * a * c^3 * d + (-23/20) * a * b * e^3 + (-23/20) * a * b * d^2 * e + (26/15) * a * b * c * e^2 + (-26/15) * a * b * c * d^2 + (-943/60) * a * b * c^2 * e + (137/15) * a * b * c^3 + (-349/60) * a * b^2 * d * e + (-98/5) * a * b^2 * c * d + (28/5) * a * b^3 * e + (-17/12) * a * b^3 * c + (-17/10) * a^2 * e^3 + (-17/10) * a^2 * d^2 * e + (-7/5) * a^2 * c * e^2 + (7/5) * a^2 * c * d^2 + (10) * a^2 * c^3 + (-25/6) * a^2 * b * d * e + (-1151/60) * a^2 * b * c * d + (111/10) * a^2 * b^2 * e + (-45/8) * a^2 * b^2 * c + (14/5) * a^3 * d * e + (-3/5) * a^3 * c * d + (151/20) * a^3 * b * e + (-137/15) * a^3 * b * c + (3/10) * a^4 * e + (-5) * a^4 * c : ℝ) : ℂ) + (((4/5) * c * d * e^3 + (4/5) * c * d^3 * e + (-17/10) * c^2 * d * e^2 + (-17/10) * c^2 * d^3 + (14/5) * c^3 * d * e + (3/10) * c^4 * d + (1/5) * b * e^4 + (-1/5) * b * d^4 + (23/20) * b * c * e^3 + (23/20) * b * c * d^2 * e + (-7/20) * b * c^2 * e^2 + (7/20) * b * c^2 * d^2 + (49/12) * b * c^3 * e + (-137/60) * b * c^4 + (3/20) * b^2 * d * e^2 + (3/20) * b^2 * d^3 + (-263/60) * b^2 * c * d * e + (17/2) * b^2 * c^2 * d + (-91/120) * b^3 * e^2 + (91/120) * b^3 * d^2 + (-76/15) * b^3 * c * e + (17/24) * b^3 * c^2 + (-19/20) * b^4 * d + (-1/120) * b^5 + (2/5) * a * e^4 + (-2/5) * a * d^4 + (17/5) * a * c * e^3 + (17/5) * a * c * d^2 * e + (7/5) * a * c^2 * e^2 + (-7/5) * a * c^2 * d^2 + (-3/5) * a * c^3 * e + (-5) * a * c^4 + (23/20) * a * b * d * e^2 + (23/20) * a * b * d^3 + (-52/15) * a * b * c * d * e + (943/60) * a * b * c^2 * d + (-349/120) * a * b^2 * e^2 + (349/120) * a * b^2 * d^2 + (-98/5) * a * b^2 * c * e + (45/8) * a * b^2 * c^2 + (-28/5) * a * b^3 * d + (-1/8) * a * b^4 + (17/10) * a^2 * d * e^2 + (17/10) * a^2 * d^3 + (14/5) * a^2 * c * d * e + (-25/12) * a^2 * b * e^2 + (25/12) * a^2 * b * d^2 + (-1151/60) * a^2 * b * c * e + (137/10) * a^2 * b * c^2 + (-111/10) * a^2 * b^2 * d + (-17/24) * a^2 * b^3 + (7/5) * a^3 * e^2 + (-7/5) * a^3 * d^2 + (-3/5) * a^3 * c * e + (10) * a^3 * c^2 + (-151/20) * a^3 * b * d + (-15/8) * a^3 * b^2 + (-3/10) * a^4 * d + (-137/60) * a^4 * b + (-1) * a^5 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 7 1 = Hc a b c d e (4 + 3) 1 from rfl, Hc_succ]
  norm_num [Qc, H6_n1, H6_0, H6_1, H6_2]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H7_2 : Hc a b c d e 7 2 = (((1/2) * c^2 * e^3 + (1/2) * c^2 * d^2 * e + (-7/3) * c^3 * e^2 + (-3) * c^3 * d^2 + (7/6) * c^4 * e + (3) * c^5 + (3/4) * b * c * d * e^2 + (3/4) * b * c * d^3 + (-7/2) * b * c^2 * d * e + (3/4) * b * c^3 * d + (-1/36) * b^2 * e^3 + (-1/36) * b^2 * d^2 * e + (19/24) * b^2 * c * e^2 + (37/24) * b^2 * c * d^2 + (-32/3) * b^2 * c^2 * e + (1351/72) * b^2 * c^3 + (-5/12) * b^3 * d * e + (-107/18) * b^3 * c * d + (1/4) * b^4 * e + (-617/72) * b^4 * c + (-2) * a * c^2 * d * e + (7/36) * a * b * e^3 + (7/36) * a * b * d^2 * e + (53/18) * a * b * c * e^2 + (179/18) * a * b * c * d^2 + (-77/12) * a * b * c^2 * e + (157/6) * a * b * c^3 + (3/4) * a * b^2 * d * e + (-187/18) * a * b^2 * c * d + (-4/3) * a * b^3 * e + (-553/12) * a * b^3 * c + (1/2) * a^2 * e^3 + (1/2) * a^2 * d^2 * e + (7) * a^2 * c * e^2 + (9) * a^2 * c * d^2 + (7/3) * a^2 * c^2 * e + (-6) * a^2 * c^3 + (7/2) * a^2 * b * d * e + (3/4) * a^2 * b * c * d + (-43/6) * a^2 * b^2 * e + (-6049/72) * a^2 * b^2 * c + (2/3) * a^3 * d * e + (-77/12) * a^3 * b * e + (-113/2) * a^3 * b * c + (7/6) * a^4 * e + (-9) * a^4 * c : ℝ) : ℂ) + (((-1/2) * c^2 * d * e^2 + (-1/2) * c^2 * d^3 + (-2/3) * c^3 * d * e + (-7/6) * c^4 * d + (3/4) * b * c * e^3 + (3/4) * b * c * d^2 * e + (-179/36) * b * c^2 * e^2 + (-53/36) * b * c^2 * d^2 + (3/4) * b * c^3 * e + (-11/4) * b * c^4 + (1/36) * b^2 * d * e^2 + (1/36) * b^2 * d^3 + (3/4) * b^2 * c * d * e + (32/3) * b^2 * c^2 * d + (-7/72) * b^3 * e^2 + (23/72) * b^3 * d^2 + (-107/18) * b^3 * c * e + (487/24) * b^3 * c^2 + (-1/4) * b^4 * d + (-31/24) * b^5 + (-9) * a * c^2 * e^2 + (-7) * a * c^2 * d^2 + (9) * a * c^4 + (-7/36) * a * b * d * e^2 + (-7/36) * a * b * d^3 + (7) * a * b * c * d * e + (77/12) * a * b * c^2 * d + (37/24) * a * b^2 * e^2 + (19/24) * a * b^2 * d^2 + (-187/18) * a * b^2 * c * e + (5051/72) * a * b^2 * c^2 + (4/3) * a * b^3 * d + (-75/8) * a * b^4 + (-1/2) * a^2 * d * e^2 + (-1/2) * a^2 * d^3 + (2) * a^2 * c * d * e + (-7/3) * a^2 * c^2 * d + (179/36) * a^2 * b * e^2 + (53/36) * a^2 * b * d^2 + (3/4) * a^2 * b * c * e + (62) * a^2 * b * c^2 + (43/6) * a^2 * b^2 * d + (-619/24) * a^2 * b^3 + (3) * a^3 * e^2 + (7/3) * a^3 * d^2 + (6) * a^3 * c^2 + (77/12) * a^3 * b * d + (-261/8) * a^3 * b^2 + (-7/6) * a^4 * d + (-215/12) * a^4 * b + (-3) * a^5 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 7 2 = Hc a b c d e (4 + 3) 2 from rfl, Hc_succ]
  norm_num [Qc, H6_0, H6_1, H6_2, H6_3]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H7_3 : Hc a b c d e 7 3 = (((-3/2) * c * e^4 + (-3) * c * d^2 * e^2 + (-3/2) * c * d^4 + (5) * c^2 * e^3 + (5) * c^2 * d^2 * e + (9/2) * c^3 * e^2 + (9/2) * c^3 * d^2 + (-15) * c^4 * e + (-4) * c^5 + (-7/4) * b * c * d * e^2 + (-7/4) * b * c * d^3 + (61/12) * b * c^3 * d + (3/8) * b^2 * e^3 + (3/8) * b^2 * d^2 * e + (199/12) * b^2 * c * e^2 + (199/12) * b^2 * c * d^2 + (-565/24) * b^2 * c^2 * e + (-12) * b^2 * c^3 + (37/12) * b^3 * c * d + (-13/24) * b^4 * e + (-29) * b^4 * c + (-10) * a * c * d * e^2 + (-10) * a * c * d^3 + (40) * a * c^3 * d + (-7/4) * a * b * e^3 + (-7/4) * a * b * d^2 * e + (127/6) * a * b * c * e^2 + (127/6) * a * b * c * d^2 + (-185/12) * a * b * c^2 * e + (-42) * a * b * c^3 + (553/12) * a * b^2 * c * d + (53/12) * a * b^3 * e + (-105) * a * b^3 * c + (-5) * a^2 * e^3 + (-5) * a^2 * d^2 * e + (9/2) * a^2 * c * e^2 + (9/2) * a^2 * c * d^2 + (30) * a^2 * c^2 * e + (-8) * a^2 * c^3 + (553/12) * a^2 * b * c * d + (541/24) * a^2 * b^2 * e + (-116) * a^2 * b^2 * c + (307/12) * a^3 * b * e + (-42) * a^3 * b * c + (5) * a^4 * e + (-4) * a^4 * c : ℝ) : ℂ) + (((-5) * c^2 * d * e^2 + (-5) * c^2 * d^3 + (5) * c^4 * d + (-3/4) * b * e^4 + (-3/2) * b * d^2 * e^2 + (-3/4) * b * d^4 + (-7/4) * b * c * e^3 + (-7/4) * b * c * d^2 * e + (13/4) * b * c^2 * e^2 + (13/4) * b * c^2 * d^2 + (-63/4) * b * c^3 * e + (38/3) * b * c^4 + (-3/8) * b^2 * d * e^2 + (-3/8) * b^2 * d^3 + (305/8) * b^2 * c^2 * d + (49/12) * b^3 * e^2 + (49/12) * b^3 * d^2 + (29/4) * b^3 * c * e + (79/3) * b^3 * c^2 + (1/8) * b^4 * d + (-22/3) * b^5 + (-3/2) * a * e^4 + (-3) * a * d^2 * e^2 + (-3/2) * a * d^4 + (-10) * a * c * e^3 + (-10) * a * c * d^2 * e + (9/2) * a * c^2 * e^2 + (9/2) * a * c^2 * d^2 + (-4) * a * c^4 + (7/4) * a * b * d * e^2 + (7/4) * a * b * d^3 + (935/12) * a * b * c^2 * d + (77/4) * a * b^2 * e^2 + (77/4) * a * b^2 * d^2 + (301/4) * a * b^2 * c * e + (29) * a * b^2 * c^2 + (-103/12) * a * b^3 * d + (-41) * a * b^4 + (5) * a^2 * d * e^2 + (5) * a^2 * d^3 + (30) * a^2 * c^2 * d + (293/12) * a^2 * b * e^2 + (293/12) * a^2 * b * d^2 + (1303/12) * a^2 * b * c * e + (-50/3) * a^2 * b * c^2 + (-297/8) * a^2 * b^2 * d + (-250/3) * a^2 * b^3 + (9/2) * a^3 * e^2 + (9/2) * a^3 * d^2 + (40) * a^3 * c * e + (-8) * a^3 * c^2 + (-557/12) * a^3 * b * d + (-75) * a^3 * b^2 + (-15) * a^4 * d + (-88/3) * a^4 * b + (-4) * a^5 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 7 3 = Hc a b c d e (4 + 3) 3 from rfl, Hc_succ]
  norm_num [Qc, H6_1, H6_2, H6_3, H6_4]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H7_4 : Hc a b c d e 7 4 = (((-3/2) * c * e^4 + (-3) * c * d^2 * e^2 + (-3/2) * c * d^4 + (5) * c^2 * e^3 + (5) * c^2 * d^2 * e + (9/2) * c^3 * e^2 + (9/2) * c^3 * d^2 + (-15) * c^4 * e + (-4) * c^5 + (-7/4) * b * c * d * e^2 + (-7/4) * b * c * d^3 + (61/12) * b * c^3 * d + (3/8) * b^2 * e^3 + (3/8) * b^2 * d^2 * e + (199/12) * b^2 * c * e^2 + (199/12) * b^2 * c * d^2 + (-565/24) * b^2 * c^2 * e + (-12) * b^2 * c^3 + (37/12) * b^3 * c * d + (-13/24) * b^4 * e + (-29) * b^4 * c + (-10) * a * c * d * e^2 + (-10) * a * c * d^3 + (40) * a * c^3 * d + (-7/4) * a * b * e^3 + (-7/4) * a * b * d^2 * e + (127/6) * a * b * c * e^2 + (127/6) * a * b * c * d^2 + (-185/12) * a * b * c^2 * e + (-42) * a * b * c^3 + (553/12) * a * b^2 * c * d + (53/12) * a * b^3 * e + (-105) * a * b^3 * c + (-5) * a^2 * e^3 + (-5) * a^2 * d^2 * e + (9/2) * a^2 * c * e^2 + (9/2) * a^2 * c * d^2 + (30) * a^2 * c^2 * e + (-8) * a^2 * c^3 + (553/12) * a^2 * b * c * d + (541/24) * a^2 * b^2 * e + (-116) * a^2 * b^2 * c + (307/12) * a^3 * b * e + (-42) * a^3 * b * c + (5) * a^4 * e + (-4) * a^4 * c : ℝ) : ℂ) + (((5) * c^2 * d * e^2 + (5) * c^2 * d^3 + (-5) * c^4 * d + (3/4) * b * e^4 + (3/2) * b * d^2 * e^2 + (3/4) * b * d^4 + (7/4) * b * c * e^3 + (7/4) * b * c * d^2 * e + (-13/4) * b * c^2 * e^2 + (-13/4) * b * c^2 * d^2 + (63/4) * b * c^3 * e + (-38/3) * b * c^4 + (3/8) * b^2 * d * e^2 + (3/8) * b^2 * d^3 + (-305/8) * b^2 * c^2 * d + (-49/12) * b^3 * e^2 + (-49/12) * b^3 * d^2 + (-29/4) * b^3 * c * e + (-79/3) * b^3 * c^2 + (-1/8) * b^4 * d + (22/3) * b^5 + (3/2) * a * e^4 + (3) * a * d^2 * e^2 + (3/2) * a * d^4 + (10) * a * c * e^3 + (10) * a * c * d^2 * e + (-9/2) * a * c^2 * e^2 + (-9/2) * a * c^2 * d^2 + (4) * a * c^4 + (-7/4) * a * b * d * e^2 + (-7/4) * a * b * d^3 + (-935/12) * a * b * c^2 * d + (-77/4) * a * b^2 * e^2 + (-77/4) * a * b^2 * d^2 + (-301/4) * a * b^2 * c * e + (-29) * a * b^2 * c^2 + (103/12) * a * b^3 * d + (41) * a * b^4 + (-5) * a^2 * d * e^2 + (-5) * a^2 * d^3 + (-30) * a^2 * c^2 * d + (-293/12) * a^2 * b * e^2 + (-293/12) * a^2 * b * d^2 + (-1303/12) * a^2 * b * c * e + (50/3) * a^2 * b * c^2 + (297/8) * a^2 * b^2 * d + (250/3) * a^2 * b^3 + (-9/2) * a^3 * e^2 + (-9/2) * a^3 * d^2 + (-40) * a^3 * c * e + (8) * a^3 * c^2 + (557/12) * a^3 * b * d + (75) * a^3 * b^2 + (15) * a^4 * d + (88/3) * a^4 * b + (4) * a^5 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 7 4 = Hc a b c d e (4 + 3) 4 from rfl, Hc_succ]
  norm_num [Qc, H6_2, H6_3, H6_4, H6_5]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H7_5 : Hc a b c d e 7 5 = (((1/2) * c^2 * e^3 + (1/2) * c^2 * d^2 * e + (-7/3) * c^3 * e^2 + (-3) * c^3 * d^2 + (7/6) * c^4 * e + (3) * c^5 + (3/4) * b * c * d * e^2 + (3/4) * b * c * d^3 + (-7/2) * b * c^2 * d * e + (3/4) * b * c^3 * d + (-1/36) * b^2 * e^3 + (-1/36) * b^2 * d^2 * e + (19/24) * b^2 * c * e^2 + (37/24) * b^2 * c * d^2 + (-32/3) * b^2 * c^2 * e + (1351/72) * b^2 * c^3 + (-5/12) * b^3 * d * e + (-107/18) * b^3 * c * d + (1/4) * b^4 * e + (-617/72) * b^4 * c + (-2) * a * c^2 * d * e + (7/36) * a * b * e^3 + (7/36) * a * b * d^2 * e + (53/18) * a * b * c * e^2 + (179/18) * a * b * c * d^2 + (-77/12) * a * b * c^2 * e + (157/6) * a * b * c^3 + (3/4) * a * b^2 * d * e + (-187/18) * a * b^2 * c * d + (-4/3) * a * b^3 * e + (-553/12) * a * b^3 * c + (1/2) * a^2 * e^3 + (1/2) * a^2 * d^2 * e + (7) * a^2 * c * e^2 + (9) * a^2 * c * d^2 + (7/3) * a^2 * c^2 * e + (-6) * a^2 * c^3 + (7/2) * a^2 * b * d * e + (3/4) * a^2 * b * c * d + (-43/6) * a^2 * b^2 * e + (-6049/72) * a^2 * b^2 * c + (2/3) * a^3 * d * e + (-77/12) * a^3 * b * e + (-113/2) * a^3 * b * c + (7/6) * a^4 * e + (-9) * a^4 * c : ℝ) : ℂ) + (((1/2) * c^2 * d * e^2 + (1/2) * c^2 * d^3 + (2/3) * c^3 * d * e + (7/6) * c^4 * d + (-3/4) * b * c * e^3 + (-3/4) * b * c * d^2 * e + (179/36) * b * c^2 * e^2 + (53/36) * b * c^2 * d^2 + (-3/4) * b * c^3 * e + (11/4) * b * c^4 + (-1/36) * b^2 * d * e^2 + (-1/36) * b^2 * d^3 + (-3/4) * b^2 * c * d * e + (-32/3) * b^2 * c^2 * d + (7/72) * b^3 * e^2 + (-23/72) * b^3 * d^2 + (107/18) * b^3 * c * e + (-487/24) * b^3 * c^2 + (1/4) * b^4 * d + (31/24) * b^5 + (9) * a * c^2 * e^2 + (7) * a * c^2 * d^2 + (-9) * a * c^4 + (7/36) * a * b * d * e^2 + (7/36) * a * b * d^3 + (-7) * a * b * c * d * e + (-77/12) * a * b * c^2 * d + (-37/24) * a * b^2 * e^2 + (-19/24) * a * b^2 * d^2 + (187/18) * a * b^2 * c * e + (-5051/72) * a * b^2 * c^2 + (-4/3) * a * b^3 * d + (75/8) * a * b^4 + (1/2) * a^2 * d * e^2 + (1/2) * a^2 * d^3 + (-2) * a^2 * c * d * e + (7/3) * a^2 * c^2 * d + (-179/36) * a^2 * b * e^2 + (-53/36) * a^2 * b * d^2 + (-3/4) * a^2 * b * c * e + (-62) * a^2 * b * c^2 + (-43/6) * a^2 * b^2 * d + (619/24) * a^2 * b^3 + (-3) * a^3 * e^2 + (-7/3) * a^3 * d^2 + (-6) * a^3 * c^2 + (-77/12) * a^3 * b * d + (261/8) * a^3 * b^2 + (7/6) * a^4 * d + (215/12) * a^4 * b + (3) * a^5 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 7 5 = Hc a b c d e (4 + 3) 5 from rfl, Hc_succ]
  norm_num [Qc, H6_3, H6_4, H6_5, H6_6]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H7_6 : Hc a b c d e 7 6 = (((-2/5) * c * e^4 + (2/5) * c * d^4 + (17/10) * c^2 * e^3 + (17/10) * c^2 * d^2 * e + (-7/5) * c^3 * e^2 + (7/5) * c^3 * d^2 + (-3/10) * c^4 * e + (-1) * c^5 + (2/5) * b * d * e^3 + (2/5) * b * d^3 * e + (23/20) * b * c * d * e^2 + (23/20) * b * c * d^3 + (-7/10) * b * c^2 * d * e + (49/12) * b * c^3 * d + (-3/20) * b^2 * e^3 + (-3/20) * b^2 * d^2 * e + (263/120) * b^2 * c * e^2 + (-263/120) * b^2 * c * d^2 + (-17/2) * b^2 * c^2 * e + (15/8) * b^2 * c^3 + (-91/60) * b^3 * d * e + (-76/15) * b^3 * c * d + (19/20) * b^4 * e + (-1/8) * b^4 * c + (4/5) * a * d * e^3 + (4/5) * a * d^3 * e + (17/5) * a * c * d * e^2 + (17/5) * a * c * d^3 + (14/5) * a * c^2 * d * e + (-3/5) * a * c^3 * d + (-23/20) * a * b * e^3 + (-23/20) * a * b * d^2 * e + (26/15) * a * b * c * e^2 + (-26/15) * a * b * c * d^2 + (-943/60) * a * b * c^2 * e + (137/15) * a * b * c^3 + (-349/60) * a * b^2 * d * e + (-98/5) * a * b^2 * c * d + (28/5) * a * b^3 * e + (-17/12) * a * b^3 * c + (-17/10) * a^2 * e^3 + (-17/10) * a^2 * d^2 * e + (-7/5) * a^2 * c * e^2 + (7/5) * a^2 * c * d^2 + (10) * a^2 * c^3 + (-25/6) * a^2 * b * d * e + (-1151/60) * a^2 * b * c * d + (111/10) * a^2 * b^2 * e + (-45/8) * a^2 * b^2 * c + (14/5) * a^3 * d * e + (-3/5) * a^3 * c * d + (151/20) * a^3 * b * e + (-137/15) * a^3 * b * c + (3/10) * a^4 * e + (-5) * a^4 * c : ℝ) : ℂ) + (((-4/5) * c * d * e^3 + (-4/5) * c * d^3 * e + (17/10) * c^2 * d * e^2 + (17/10) * c^2 * d^3 + (-14/5) * c^3 * d * e + (-3/10) * c^4 * d + (-1/5) * b * e^4 + (1/5) * b * d^4 + (-23/20) * b * c * e^3 + (-23/20) * b * c * d^2 * e + (7/20) * b * c^2 * e^2 + (-7/20) * b * c^2 * d^2 + (-49/12) * b * c^3 * e + (137/60) * b * c^4 + (-3/20) * b^2 * d * e^2 + (-3/20) * b^2 * d^3 + (263/60) * b^2 * c * d * e + (-17/2) * b^2 * c^2 * d + (91/120) * b^3 * e^2 + (-91/120) * b^3 * d^2 + (76/15) * b^3 * c * e + (-17/24) * b^3 * c^2 + (19/20) * b^4 * d + (1/120) * b^5 + (-2/5) * a * e^4 + (2/5) * a * d^4 + (-17/5) * a * c * e^3 + (-17/5) * a * c * d^2 * e + (-7/5) * a * c^2 * e^2 + (7/5) * a * c^2 * d^2 + (3/5) * a * c^3 * e + (5) * a * c^4 + (-23/20) * a * b * d * e^2 + (-23/20) * a * b * d^3 + (52/15) * a * b * c * d * e + (-943/60) * a * b * c^2 * d + (349/120) * a * b^2 * e^2 + (-349/120) * a * b^2 * d^2 + (98/5) * a * b^2 * c * e + (-45/8) * a * b^2 * c^2 + (28/5) * a * b^3 * d + (1/8) * a * b^4 + (-17/10) * a^2 * d * e^2 + (-17/10) * a^2 * d^3 + (-14/5) * a^2 * c * d * e + (25/12) * a^2 * b * e^2 + (-25/12) * a^2 * b * d^2 + (1151/60) * a^2 * b * c * e + (-137/10) * a^2 * b * c^2 + (111/10) * a^2 * b^2 * d + (17/24) * a^2 * b^3 + (-7/5) * a^3 * e^2 + (7/5) * a^3 * d^2 + (3/5) * a^3 * c * e + (-10) * a^3 * c^2 + (151/20) * a^3 * b * d + (15/8) * a^3 * b^2 + (3/10) * a^4 * d + (137/60) * a^4 * b + (1) * a^5 : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 7 6 = Hc a b c d e (4 + 3) 6 from rfl, Hc_succ]
  norm_num [Qc, H6_4, H6_5, H6_6, H6_7]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)

lemma H7_7 : Hc a b c d e 7 7 = (((-1/14) * c * e^4 + (1/14) * c * d^4 + (1/7) * c^2 * e^3 + (-3/7) * c^2 * d^2 * e + (-5/14) * c^3 * e^2 + (5/14) * c^3 * d^2 + (5/7) * c^4 * e + (-1/14) * b * d * e^3 + (-1/14) * b * d^3 * e + (-3/28) * b * c * d * e^2 + (1/28) * b * c * d^3 + (-9/14) * b * c^2 * d * e + (11/12) * b * c^3 * d + (1/56) * b^2 * e^3 + (-3/56) * b^2 * d^2 * e + (37/84) * b^2 * c * e^2 + (-37/84) * b^2 * c * d^2 + (-71/168) * b^2 * c^2 * e + (11/42) * b^3 * d * e + (-1/12) * b^3 * c * d + (1/168) * b^4 * e + (-1/7) * a * d * e^3 + (-1/7) * a * d^3 * e + (-6/7) * a * c * d * e^2 + (2/7) * a * c * d^3 + (-5/7) * a * c^2 * d * e + (20/7) * a * c^3 * d + (-1/28) * a * b * e^3 + (3/28) * a * b * d^2 * e + (25/42) * a * b * c * e^2 + (-25/42) * a * b * c * d^2 + (-11/4) * a * b * c^2 * e + (41/42) * a * b^2 * d * e + (-71/84) * a * b^2 * c * d + (1/12) * a * b^3 * e + (-1/7) * a^2 * e^3 + (3/7) * a^2 * d^2 * e + (-5/14) * a^2 * c * e^2 + (5/14) * a^2 * c * d^2 + (-30/7) * a^2 * c^2 * e + (23/42) * a^2 * b * d * e + (-11/4) * a^2 * b * c * d + (71/168) * a^2 * b^2 * e + (-5/7) * a^3 * d * e + (-20/7) * a^3 * c * d + (11/12) * a^3 * b * e + (5/7) * a^4 * e : ℝ) : ℂ) + (((-1/7) * c * d * e^3 + (-1/7) * c * d^3 * e + (3/7) * c^2 * d * e^2 + (-1/7) * c^2 * d^3 + (-5/7) * c^3 * d * e + (5/7) * c^4 * d + (1/28) * b * e^4 + (-1/28) * b * d^4 + (1/28) * b * c * e^3 + (-3/28) * b * c * d^2 * e + (9/28) * b * c^2 * e^2 + (-9/28) * b * c^2 * d^2 + (-11/12) * b * c^3 * e + (3/56) * b^2 * d * e^2 + (-1/56) * b^2 * d^3 + (37/42) * b^2 * c * d * e + (-71/168) * b^2 * c^2 * d + (-11/84) * b^3 * e^2 + (11/84) * b^3 * d^2 + (1/12) * b^3 * c * e + (1/168) * b^4 * d + (1/14) * a * e^4 + (-1/14) * a * d^4 + (2/7) * a * c * e^3 + (-6/7) * a * c * d^2 * e + (5/14) * a * c^2 * e^2 + (-5/14) * a * c^2 * d^2 + (-20/7) * a * c^3 * e + (-3/28) * a * b * d * e^2 + (1/28) * a * b * d^3 + (25/21) * a * b * c * d * e + (-11/4) * a * b * c^2 * d + (-41/84) * a * b^2 * e^2 + (41/84) * a * b^2 * d^2 + (71/84) * a * b^2 * c * e + (1/12) * a * b^3 * d + (-3/7) * a^2 * d * e^2 + (1/7) * a^2 * d^3 + (-5/7) * a^2 * c * d * e + (-30/7) * a^2 * c^2 * d + (-23/84) * a^2 * b * e^2 + (23/84) * a^2 * b * d^2 + (11/4) * a^2 * b * c * e + (71/168) * a^2 * b^2 * d + (5/14) * a^3 * e^2 + (-5/14) * a^3 * d^2 + (20/7) * a^3 * c * e + (11/12) * a^3 * b * d + (5/7) * a^4 * d : ℝ) : ℂ) * I := by
  rw [show Hc a b c d e 7 7 = Hc a b c d e (4 + 3) 7 from rfl, Hc_succ]
  norm_num [Qc, H6_5, H6_6, H6_7, H6_8]
  try (push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf; done)


/-- **`lem:vn`, `n = 2`**: `v₂ = -2bc = -2 g₁`, hence `T₁(v₂) = -2`. -/
theorem v2_eq : vn a b c d e 2 = ((-2 * b * c : ℝ) : ℂ) := by
  simp only [vn, Qc]
  norm_num [H3_0, H3_1, H3_2, H3_3]
  push_cast; ring_nf; simp only [I_sq, I3, I4]; ring_nf

/-- **`lem:vn`, `n = 4`** (explicit value). -/
theorem v4_eq : vn a b c d e 4 = (((4/3) * b * c^2 * e + (12) * b * c^3 + (2) * b^2 * c * d + (4/3) * b^3 * e + (18) * b^3 * c + (-8/3) * a * b * c * d + (2) * a * b^2 * e + (32) * a * b^2 * c + (-4/3) * a^2 * b * e + (12) * a^2 * b * c : ℝ) : ℂ) := by
  simp only [vn, Qc]
  norm_num [H5_2, H5_3, H5_4, H5_1]
  push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6]; ring_nf

/-- **`lem:vn`, `n = 6`** (explicit value, 44 monomials). -/
theorem v6_eq : vn a b c d e 6 = (((7/9) * b * c^2 * e^3 + (7/9) * b * c^2 * d^2 * e + (24) * b * c^3 * e^2 + (24) * b * c^3 * d^2 + (-53) * b * c^4 * e + (-108) * b * c^5 + (11/3) * b^2 * c * d * e^2 + (11/3) * b^2 * c * d^3 + (-4/9) * b^2 * c^3 * d + (73/36) * b^3 * e^3 + (73/36) * b^3 * d^2 * e + (877/18) * b^3 * c * e^2 + (877/18) * b^3 * c * d^2 + (-347/12) * b^3 * c^2 * e + (-254) * b^3 * c^3 + (-556/9) * b^4 * c * d + (-69/4) * b^5 * e + (-188) * b^5 * c + (-14/9) * a * b * c * d * e^2 + (-14/9) * a * b * c * d^3 + (434/3) * a * b * c^3 * d + (11/3) * a * b^2 * e^3 + (11/3) * a * b^2 * d^2 * e + (445/9) * a * b^2 * c * e^2 + (445/9) * a * b^2 * c * d^2 + (-131/9) * a * b^2 * c^2 * e + (-582) * a * b^2 * c^3 + (-133/6) * a * b^3 * c * d + (-185/3) * a * b^4 * e + (-768) * a * b^4 * c + (-7/9) * a^2 * b * e^3 + (-7/9) * a^2 * b * d^2 * e + (24) * a^2 * b * c * e^2 + (24) * a^2 * b * c * d^2 + (116) * a^2 * b * c^2 * e + (-216) * a^2 * b * c^3 + (250/9) * a^2 * b^2 * c * d + (-613/12) * a^2 * b^3 * e + (-1058) * a^2 * b^3 * c + (-10) * a^3 * b * c * d + (41/3) * a^3 * b^2 * e + (-582) * a^3 * b^2 * c + (43/3) * a^4 * b * e + (-108) * a^4 * b * c : ℝ) : ℂ) := by
  simp only [vn, Qc]
  norm_num [H7_3, H7_4, H7_5, H7_2]
  push_cast; ring_nf; simp only [I_sq, I3, I4, I5, I6, I7, I8]; ring_nf

/-- **`lem:vn`, decomposition in the Bautin ideal** `𝓘 = (g₁, g₂, g₃)` with the operators of
`prop:ideal`: `v₂ = -2 g₁`; `v₄ = g₁ T₁(v₄) - (2/3) g₂`; `v₆ = g₁ T₁(v₆) + g₂ T₂(v₆) - (5/4) g₃`.
Hence `T₁(v₂) = -2`, `T₂(v₄) = -2/3`, `T₃(v₆) = -5/4`, and `T₂(v₂) = T₃(v₂) = T₃(v₄) = 0`.
The quotients are those of `prop:ideal`: `T₁(p) = (p - p|_{c=0})/(bc)`,
`p|_{c=0} = be(2a+b) U`, `T₂(p) = (U - U|_{a=2b})/(a-2b)`, `p(2b,b,0,d,e) = 5b³e(b²-d²-e²) T₃(p)`
(`v4_T`, `v6_T`). -/
theorem vn_ideal :
    vn a b c d e 2 = ((g1F b c * (-2) : ℝ) : ℂ) ∧
    vn a b c d e 4 = ((g1F b c * ((4/3) * c * e + (12) * c^2 + (2) * b * d + (18) * b^2 + (-8/3) * a * d + (32) * a * b + (12) * a^2) + g2F a b e * (-2 / 3) : ℝ) : ℂ) ∧
    vn a b c d e 6 = ((g1F b c * ((7/9) * c * e^3 + (7/9) * c * d^2 * e + (24) * c^2 * e^2 + (24) * c^2 * d^2 + (-53) * c^3 * e + (-108) * c^4 + (11/3) * b * d * e^2 + (11/3) * b * d^3 + (-4/9) * b * c^2 * d + (877/18) * b^2 * e^2 + (877/18) * b^2 * d^2 + (-347/12) * b^2 * c * e + (-254) * b^2 * c^2 + (-556/9) * b^3 * d + (-188) * b^4 + (-14/9) * a * d * e^2 + (-14/9) * a * d^3 + (434/3) * a * c^2 * d + (445/9) * a * b * e^2 + (445/9) * a * b * d^2 + (-131/9) * a * b * c * e + (-582) * a * b * c^2 + (-133/6) * a * b^2 * d + (-768) * a * b^3 + (24) * a^2 * e^2 + (24) * a^2 * d^2 + (116) * a^2 * c * e + (-216) * a^2 * c^2 + (250/9) * a^2 * b * d + (-1058) * a^2 * b^2 + (-10) * a^3 * d + (-582) * a^3 * b + (-108) * a^4) + g2F a b e * ((-7/18) * e^2 + (-7/18) * d^2 + (8) * b^2 + (211/12) * a * b + (43/6) * a^2) +
      g3F a b d e * (-5 / 4) : ℝ) : ℂ) := by
  refine ⟨by rw [v2_eq]; unfold g1F; ring_nf, by rw [v4_eq]; unfold g1F g2F; push_cast; ring,
    by rw [v6_eq]; unfold g1F g2F g3F; push_cast; ring⟩

/-- `prop:ideal` formulas for `v₄`: `v₄|_{c=0} = be(2a+b)·U` with `U = -(2/3)(a-2b)`,
so `T₂(v₄) = -2/3`, and `v₄(2b,b,0,d,e) = 0` (`T₃(v₄) = 0`). -/
theorem v4_T : (vn a b c d e 4 - vn a b 0 d e 4 = (((b * c) * ((4/3) * c * e + (12) * c^2 + (2) * b * d + (18) * b^2 + (-8/3) * a * d + (32) * a * b + (12) * a^2) : ℝ) : ℂ)) ∧
    vn a b 0 d e 4 = (((b * e * (2 * a + b)) * (-(2 / 3) * (a - 2 * b)) : ℝ) : ℂ) ∧
    vn (2 * b) b 0 d e 4 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [v4_eq] <;> push_cast <;> ring

/-- `prop:ideal` formula for `T₃(v₆)`: `v₆(2b,b,0,d,e) = 5b³e(b²-d²-e²)·(-5/4)`. -/
theorem v6_T : vn (2 * b) b 0 d e 6 = ((5 * b ^ 3 * e * (b ^ 2 - d ^ 2 - e ^ 2) * (-5 / 4) : ℝ) : ℂ) := by
  rw [v6_eq]; push_cast; ring
end explicit

end Focal
end EffectiveBautin

#print axioms EffectiveBautin.Focal.J_rec
#print axioms EffectiveBautin.Focal.Hc_out
#print axioms EffectiveBautin.Focal.v2_eq
#print axioms EffectiveBautin.Focal.v4_eq
#print axioms EffectiveBautin.Focal.v6_eq
#print axioms EffectiveBautin.Focal.vn_ideal
#print axioms EffectiveBautin.Focal.v4_T
#print axioms EffectiveBautin.Focal.v6_T
