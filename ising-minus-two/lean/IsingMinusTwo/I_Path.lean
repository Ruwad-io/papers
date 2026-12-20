import Mathlib
import IsingMinusTwo.I_Threshold

/-!
# Article I — paths between two ports (`lem:path`, the form used in `thm:hard`)

* `PQ T L v = T Σ_{0<i<L} v_i² + 2 Σ_{i<L} v_i v_{i+1}`: the quadratic form of `TI + A` of a
  positive path `v_0 … v_L` (ends included in the cross terms only).
* `cs T c j`: `c_0 = c`, `c_{j+1} = T - 1/c_j` (pivots of the elimination from one end).
* `path_psd` : if all pivots `c_0, …, c_{L-1}` are positive and `e c_{L-1} ≥ 1`, then
  `c v_0² + PQ + e v_L² ≥ 0`.
* `path_eventually` : for `r(T) < b ≤ 1` there is `L₀` with `b v_0² + PQ T L v + b v_L² ≥ 0`
  for every `L ≥ L₀` (the matrix `[[α,β],[β,α]]` of `lem:path` is `⪯ b I` for long paths:
  this is the content of `b_L - r → 0` used in the proof of `thm:hard`).
* `path_cost` : a positive path of length `L` with spins `y` has at least
  `[y_L ≠ (-1)^L y_0]` frustrated edges; `path_cost_alt` : the alternating colouring attains it.
-/

namespace IsingMinusTwo.Path

open Finset IsingMinusTwo.Threshold

noncomputable section

def PQ (T : ℝ) (L : ℕ) (v : ℕ → ℝ) : ℝ :=
  T * ∑ i ∈ range (L - 1), v (i + 1) ^ 2 + 2 * ∑ i ∈ range L, v i * v (i + 1)

def cs (T c : ℝ) : ℕ → ℝ
  | 0 => c
  | j + 1 => T - 1 / cs T c j

lemma cs_succ' (T c : ℝ) : ∀ j, cs T c (j + 1) = cs T (T - 1 / c) j
  | 0 => rfl
  | j + 1 => by
    show T - 1 / cs T c (j + 1) = T - 1 / cs T (T - 1 / c) j
    rw [cs_succ' T c j]

lemma PQ_succ (T : ℝ) (L : ℕ) (hL : 1 ≤ L) (v : ℕ → ℝ) :
    PQ T (L + 1) v = 2 * v 0 * v 1 + T * v 1 ^ 2 + PQ T L (fun i => v (i + 1)) := by
  unfold PQ
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ' (fun i => v (i + 1) ^ 2), Finset.sum_range_succ' (fun i => v i * v (i + 1))]
  ring

theorem path_psd (T : ℝ) : ∀ L : ℕ, 1 ≤ L → ∀ (c e : ℝ) (v : ℕ → ℝ),
    (∀ j < L, 0 < cs T c j) → 1 ≤ e * cs T c (L - 1) →
    0 ≤ c * v 0 ^ 2 + PQ T L v + e * v L ^ 2
  | 0, h, _, _, _, _, _ => absurd h (by norm_num)
  | 1, _, c, e, v, hc, he => by
    have hc0 : 0 < c := hc 0 (by norm_num)
    have he' : 1 ≤ e * c := he
    have hPQ : PQ T 1 v = 2 * (v 0 * v 1) := by rw [PQ]; norm_num
    rw [hPQ]
    have : 0 ≤ c * (c * v 0 ^ 2 + 2 * (v 0 * v 1) + e * v 1 ^ 2) := by
      nlinarith [sq_nonneg (c * v 0 + v 1), sq_nonneg (v 1)]
    nlinarith
  | L + 2, _, c, e, v, hc, he => by
    have hc0 : 0 < c := hc 0 (by norm_num)
    rw [PQ_succ T (L + 1) (by omega)]
    have ih := path_psd T (L + 1) (by omega) (T - 1 / c) e (fun i => v (i + 1))
      (fun j hj => by rw [← cs_succ']; exact hc (j + 1) (by omega))
      (by rw [← cs_succ']; simpa using he)
    have hsq : c * v 0 ^ 2 + 2 * v 0 * v 1 = c * (v 0 + v 1 / c) ^ 2 - 1 / c * v 1 ^ 2 := by
      field_simp; ring
    have : 0 ≤ c * (v 0 + v 1 / c) ^ 2 := by positivity
    have e2 : v (L + 1 + 1) = v (L + 2) := rfl
    rw [e2] at ih
    have hc1 : 0 < T - 1 / c := hc 1 (by omega)
    have hcs : (T - 1 / c) * v 1 ^ 2 = T * v 1 ^ 2 - 1 / c * v 1 ^ 2 := by ring
    nlinarith

/-- `T - 1/c - c = (c - r)(t - c)/c` with `t = 1/r`. -/
lemma f_sub {T : ℝ} (hT : 2 ≤ T) {c : ℝ} (hc : 0 < c) :
    T - 1 / c - c = (c - rT T) * (1 / rT T - c) / c := by
  have hr := rT_pos hT
  have hq := rT_quad hT
  have hT' : T = rT T + 1 / rT T := by field_simp; linarith
  conv_lhs => rw [hT']
  field_simp; ring

lemma cs_inv {T b : ℝ} (hT : 2 < T) (hb : rT T < b) (hb1 : b ≤ 1) :
    ∀ j, b ≤ cs T b j ∧ cs T b j < 1 / rT T ∧ cs T b j ≤ cs T b (j + 1)
  | 0 => by
    have hr := rT_pos hT.le
    have hr1 := rT_lt_one hT
    have ht : 1 < 1 / rT T := by rw [lt_div_iff₀ hr]; linarith
    refine ⟨le_rfl, by show b < _; linarith, ?_⟩
    show b ≤ T - 1 / b
    have hb0 : 0 < b := by linarith
    have := f_sub hT.le hb0
    have : 0 ≤ (b - rT T) * (1 / rT T - b) / b := by
      apply div_nonneg _ hb0.le; apply mul_nonneg <;> linarith
    linarith
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := cs_inv hT hb hb1 j
    have hr := rT_pos hT.le
    have hc0 : 0 < cs T b j := by linarith
    have hc1 : b ≤ cs T b (j + 1) := le_trans h1 h3
    have hc10 : 0 < cs T b (j + 1) := by linarith
    have hlt : cs T b (j + 1) < 1 / rT T := by
      show T - 1 / cs T b j < 1 / rT T
      have hq := rT_quad hT.le
      have hT' : T = rT T + 1 / rT T := by field_simp; linarith
      have : rT T < 1 / cs T b j := by
        rw [lt_div_iff₀ hc0]; rw [lt_div_iff₀ hr] at h2; linarith
      linarith
    refine ⟨hc1, hlt, ?_⟩
    show cs T b (j + 1) ≤ T - 1 / cs T b (j + 1)
    have := f_sub hT.le hc10
    have : 0 ≤ (cs T b (j + 1) - rT T) * (1 / rT T - cs T b (j + 1)) / cs T b (j + 1) := by
      apply div_nonneg _ hc10.le; apply mul_nonneg <;> linarith
    linarith

lemma cs_mono {T b : ℝ} (hT : 2 < T) (hb : rT T < b) (hb1 : b ≤ 1) :
    Monotone (cs T b) := monotone_nat_of_le_succ fun j => (cs_inv hT hb hb1 j).2.2

lemma cs_eventually {T b : ℝ} (hT : 2 < T) (hb : rT T < b) (hb1 : b ≤ 1) :
    ∃ N, 1 / b < cs T b N := by
  have hr := rT_pos hT.le
  have hb0 : 0 < b := by linarith
  set t := 1 / rT T
  have hbt : 1 / b < t := one_div_lt_one_div_of_lt hr hb
  set κ := b * (b - rT T) * (t - 1 / b) with hκ
  have hκ0 : 0 < κ := by
    apply mul_pos (mul_pos hb0 (by linarith)) (by linarith)
  by_contra hno; push Not at hno
  have step : ∀ j, cs T b j + κ ≤ cs T b (j + 1) := by
    intro j
    obtain ⟨h1, h2, -⟩ := cs_inv hT hb hb1 j
    have hc0 : 0 < cs T b j := by linarith
    have hle := hno j
    show cs T b j + κ ≤ T - 1 / cs T b j
    have hf := f_sub hT.le hc0
    have hbc : b ≤ 1 / cs T b j := by
      rw [le_div_iff₀ hc0]; rw [le_div_iff₀ hb0] at hle; linarith
    have e1 : 0 ≤ (cs T b j - rT T) - (b - rT T) := by linarith
    have e2 : 0 ≤ (t - cs T b j) - (t - 1 / b) := by linarith
    have : κ ≤ (cs T b j - rT T) * (t - cs T b j) / cs T b j := by
      rw [hκ, div_eq_mul_one_div ((cs T b j - rT T) * (t - cs T b j))]
      have p1 : 0 ≤ b - rT T := by linarith
      have p2 : 0 ≤ t - 1 / b := by linarith
      calc b * (b - rT T) * (t - 1 / b) = (b - rT T) * (t - 1 / b) * b := by ring
        _ ≤ (cs T b j - rT T) * (t - cs T b j) * (1 / cs T b j) := by
          apply mul_le_mul _ hbc hb0.le
          · apply mul_nonneg <;> linarith
          · apply mul_le_mul <;> linarith
    linarith
  have lin : ∀ j : ℕ, b + j * κ ≤ cs T b j := by
    intro j; induction j with
    | zero => simp; rfl
    | succ j ih => have := step j; push_cast; linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((1 / b) / κ)
  have := lin j
  have h1 := hno j
  have : (1 / b) / κ * κ < j * κ := mul_lt_mul_of_pos_right hj hκ0
  rw [div_mul_cancel₀ _ hκ0.ne'] at this
  linarith

/-- Long paths: for `r(T) < b ≤ 1` there is `L₀ ≥ 1` such that
`b v_0² + PQ T L v + b v_L² ≥ 0` for all `L ≥ L₀` and all `v`. -/
theorem path_eventually {T b : ℝ} (hT : 2 < T) (hb : rT T < b) (hb1 : b ≤ 1) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L, L₀ ≤ L → ∀ v : ℕ → ℝ, 0 ≤ b * v 0 ^ 2 + PQ T L v + b * v L ^ 2 := by
  obtain ⟨N, hN⟩ := cs_eventually hT hb hb1
  refine ⟨N + 1, by omega, fun L hL v => ?_⟩
  have hb0 : 0 < b := by linarith [rT_pos hT.le]
  apply path_psd T L (by omega) b b v
  · intro j _; have := (cs_inv hT hb hb1 j).1; linarith
  · have hm := cs_mono hT hb hb1 (show N ≤ L - 1 by omega)
    rw [div_lt_iff₀ hb0] at hN; nlinarith

/-! ### Frustration on a positive path -/

/-- Number (times 4) of frustrated edges of a positive path with spins `y_0 … y_L`. -/
def pathF (L : ℕ) (y : ℕ → ℤ) : ℤ := ∑ i ∈ range L, 2 * (1 + y i * y (i + 1))

lemma pathF_ge : ∀ (L : ℕ) (y : ℕ → ℤ), (∀ i, y i = 1 ∨ y i = -1) →
    4 * (if y L = (-1) ^ L * y 0 then 0 else 1) ≤ pathF L y
  | 0, y, _ => by simp [pathF]
  | L + 1, y, hy => by
    have ih := pathF_ge L y hy
    have hpos : 0 ≤ pathF L y := le_trans (by split_ifs <;> norm_num) ih
    unfold pathF at ih hpos ⊢
    rw [Finset.sum_range_succ]
    have ha : y L * y L = 1 := by rcases hy L with h | h <;> rw [h] <;> norm_num
    have hb : y (L + 1) = y L ∨ y (L + 1) = -y L := by
      rcases hy L with h1 | h1 <;> rcases hy (L + 1) with h2 | h2 <;> rw [h1, h2] <;> norm_num
    rcases hb with hb | hb
    · rw [hb, ha]
      have : (if y L = (-1) ^ (L + 1) * y 0 then (0 : ℤ) else 1) ≤ 1 := by split_ifs <;> norm_num
      linarith
    · rw [hb]
      have hiff : (-y L = (-1) ^ (L + 1) * y 0) ↔ (y L = (-1) ^ L * y 0) := by
        rw [pow_succ]; constructor <;> intro h <;> linarith
      simp only [hiff]
      have : y L * -y L = -1 := by linarith
      rw [this]; linarith

lemma pathF_alt (L : ℕ) (hL : 1 ≤ L) (y : ℕ → ℤ) (hy0 : y 0 = 1 ∨ y 0 = -1)
    (hyL : y L = 1 ∨ y L = -1)
    (halt : ∀ i, 0 < i → i < L → y i = (-1) ^ i * y 0) :
    pathF L y = 4 * (if y L = (-1) ^ L * y 0 then 0 else 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  unfold pathF
  rw [Finset.sum_range_succ]
  have hz : ∀ i ∈ range M, 2 * (1 + y i * y (i + 1)) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : y (i + 1) = (-1) ^ (i + 1) * y 0 := halt (i + 1) (by omega) (by omega)
    have h0 : y i = (-1) ^ i * y 0 := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp
      · exact halt i h (by omega)
    rw [h0, h1, pow_succ]
    have hy : y 0 * y 0 = 1 := by rcases hy0 with h | h <;> rw [h] <;> norm_num
    have hp : ((-1 : ℤ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-2 * ((-1 : ℤ) ^ i * (-1) ^ i)) * hy + (-2) * hp
  rw [Finset.sum_eq_zero hz, zero_add]
  have hM : y M = (-1) ^ M * y 0 := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp
    · exact halt M h (by omega)
  rw [hM, pow_succ]
  rcases hy0 with h0 | h0 <;> rcases hyL with h2 | h2 <;> rw [h0, h2] <;>
    rcases neg_one_pow_eq_or ℤ M with hp | hp <;> rw [hp] <;> norm_num

end

end IsingMinusTwo.Path

#print axioms IsingMinusTwo.Path.path_psd
#print axioms IsingMinusTwo.Path.path_eventually
#print axioms IsingMinusTwo.Path.pathF_alt
