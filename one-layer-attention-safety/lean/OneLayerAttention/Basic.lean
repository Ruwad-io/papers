import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two softmax heads in one layer encode quadratic Diophantine systems

We build, for every system of quadratic equations over `ℕ`, a transformer with one softmax
attention layer, two heads, no positional encoding, rational scores and values, and a
feed-forward ReLU layer, read at the end marker `$`.  Its output is `≥ 0` on every text,
and it is `0` on some text exactly when the system has a solution in `ℕ`.

A text matters only through its letter counts `n : Letter ν → ℕ`, since there is no
positional encoding; the end marker has count one.
-/

open Finset Polynomial

namespace OneLayerAttention

/-! ## Integer combinations of powers of `e` -/

/-- `e` is transcendental over `ℤ`, as a real number (from Lindemann–Weierstrass in Mathlib). -/
theorem transcendental_real_e : Transcendental ℤ (Real.exp 1) := by
  intro h
  apply Complex.transcendental_e
  have h' := h.algebraMap (A := ℂ)
  simpa [Complex.ofReal_exp] using h'

/-- An integer combination of `1, e, e², …, e^k` vanishes only if all coefficients do. -/
theorem int_comb_eq_zero {k : ℕ} (Y0 : ℤ) (Y : Fin k → ℤ)
    (h : (Y0 : ℝ) + ∑ j, (Y j : ℝ) * Real.exp 1 ^ (j.val + 1) = 0) :
    Y0 = 0 ∧ ∀ j, Y j = 0 := by
  set p : ℤ[X] := C Y0 + ∑ j : Fin k, C (Y j) * X ^ (j.val + 1) with hp
  have hp0 : p = 0 := by
    by_contra hne
    exact transcendental_real_e ⟨p, hne, by simpa [hp, map_sum] using h⟩
  constructor
  · have := congrArg (fun q : ℤ[X] => q.coeff 0) hp0
    simpa [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C] using this
  · intro j
    have := congrArg (fun q : ℤ[X] => q.coeff (j.val + 1)) hp0
    simp only [hp, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C, coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro i _ hij
      have : (j.val + 1 ≠ i.val + 1) := by
        intro h'; exact hij (Fin.ext (by omega))
      exact ite_eq_right_iff.mpr (fun h => absurd h this)
    · simp

/-! ## The transformer -/

/-- Letters: `q i j` (in the set `S j`), `p i` (outside every `S j`), `f j` (filler of
`S j`), `g` (filler outside). -/
abbrev Letter (ν : ℕ) := (Fin (ν + 1) × Fin (ν + 1)) ⊕ (Fin (ν + 1) ⊕ (Fin (ν + 1) ⊕ Unit))

/-- Output of one coordinate of a softmax head read at the end marker `$` (= `none`):
scores and values are rational, the attention weight of a letter is `exp score`. -/
noncomputable def head {L : Type*} [Fintype L] (score val : Option L → ℚ) (n : L → ℕ) : ℝ :=
  (∑ l, Real.exp (score (some l)) * n l * val (some l) + Real.exp (score none) * val none) /
    (∑ l, Real.exp (score (some l)) * n l + Real.exp (score none))

variable {ν : ℕ}

/-- Head 1: uniform. -/
def score1 : Option (Letter ν) → ℚ := fun _ => 0

/-- Head 2: score `j + 1` on the set `S j`, `0` elsewhere. -/
def score2 : Option (Letter ν) → ℚ
  | some (Sum.inl (_, j)) => j.val + 1
  | some (Sum.inr (Sum.inr (Sum.inl j))) => j.val + 1
  | _ => 0

/-- Value: count of the letter `q 0 0`, minus the end marker. -/
def valOne : Option (Letter ν) → ℚ
  | some (Sum.inl (i, j)) => if i = 0 ∧ j = 0 then 1 else 0
  | none => -1
  | _ => 0

/-- Value: letters of the set `S i`. -/
def valSet (i : Fin (ν + 1)) : Option (Letter ν) → ℚ
  | some (Sum.inl (_, j)) => if j = i then 1 else 0
  | some (Sum.inr (Sum.inr (Sum.inl j))) => if j = i then 1 else 0
  | _ => 0

/-- Value: letters `p i` and `q i j`. -/
def valRow (i : Fin (ν + 1)) : Option (Letter ν) → ℚ
  | some (Sum.inl (i', _)) => if i' = i then 1 else 0
  | some (Sum.inr (Sum.inl i')) => if i' = i then 1 else 0
  | _ => 0

/-- Value: the equation `∑ a i j · q i j`. -/
def valEq (a : Fin (ν + 1) → Fin (ν + 1) → ℤ) : Option (Letter ν) → ℚ
  | some (Sum.inl (i, j)) => a i j
  | _ => 0

/-- The ReLU form of the absolute value. -/
def absR (x : ℝ) : ℝ := max x 0 + max (-x) 0

/-- A system of `m` quadratic equations in `v 1, …, v ν`, with `v 0 = 1`:
equation `k` is `∑ i j, A k i j * v i * v j = 0`. -/
abbrev System (m ν : ℕ) := Fin m → Fin (ν + 1) → Fin (ν + 1) → ℤ

/-- Output of the transformer on the letter counts `n`. -/
noncomputable def out {m : ℕ} (A : System m ν) (n : Letter ν → ℕ) : ℝ :=
  absR (head score1 valOne n)
    + ∑ i, absR (head score1 (valSet i) n - head score2 (valRow i) n)
    + ∑ k, absR (head score1 (valEq (A k)) n)

def Solvable {m : ℕ} (A : System m ν) : Prop :=
  ∃ v : Fin (ν + 1) → ℕ, v 0 = 1 ∧ ∀ k, ∑ i, ∑ j, A k i j * ((v i : ℤ) * v j) = 0

/-! ## Counts -/

section counts
variable (n : Letter ν → ℕ)
def Q (i j : Fin (ν + 1)) : ℕ := n (Sum.inl (i, j))
def P (i : Fin (ν + 1)) : ℕ := n (Sum.inr (Sum.inl i))
def F (j : Fin (ν + 1)) : ℕ := n (Sum.inr (Sum.inr (Sum.inl j)))
def G : ℕ := n (Sum.inr (Sum.inr (Sum.inr ())))
/-- Number of letters in the set `S j`. -/
def W (j : Fin (ν + 1)) : ℕ := ∑ i, Q n i j + F n j
/-- Weight 1 part of head 2: letters outside the sets, and `$`. -/
def R : ℕ := ∑ i, P n i + G n + 1
/-- Length of the text plus one. -/
def N : ℕ := ∑ j, W n j + R n
end counts

lemma sum_letter {M : Type*} [AddCommMonoid M] (φ : Letter ν → M) :
    ∑ l, φ l = ∑ i, ∑ j, φ (Sum.inl (i, j)) + (∑ i, φ (Sum.inr (Sum.inl i))
      + (∑ j, φ (Sum.inr (Sum.inr (Sum.inl j))) + φ (Sum.inr (Sum.inr (Sum.inr ()))))) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type]

lemma N_pos (n : Letter ν → ℕ) : 0 < (N n : ℝ) := by
  unfold N R; positivity

lemma exp_score (j : Fin (ν + 1)) :
    Real.exp (((j.val : ℚ) + 1 : ℚ) : ℝ) = Real.exp 1 ^ (j.val + 1) := by
  rw [Real.exp_one_pow]; push_cast; ring_nf

lemma head1 (val : Option (Letter ν) → ℚ) (n : Letter ν → ℕ) :
    head score1 val n = (∑ l, (n l : ℝ) * val (some l) + val none) / N n := by
  unfold head score1
  congr 1
  · simp
  · simp only [Real.exp_zero, one_mul, Rat.cast_zero]
    rw [sum_letter]; unfold N R W Q P F G; push_cast
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => (n (Sum.inl (j, i)) : ℝ))]
    ring

lemma head1_one (n : Letter ν → ℕ) :
    head score1 valOne n = ((Q n 0 0 : ℝ) - 1) / N n := by
  rw [head1, sum_letter]; congr 1
  rw [Finset.sum_eq_single (0 : Fin (ν + 1)), Finset.sum_eq_single (0 : Fin (ν + 1))]
  · simp [valOne, Q]; ring
  · intro j _ hj; simp [valOne, hj]
  · simp
  · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [valOne, hi]
  · simp

lemma head1_set (i : Fin (ν + 1)) (n : Letter ν → ℕ) :
    head score1 (valSet i) n = (W n i : ℝ) / N n := by
  rw [head1, sum_letter]; congr 1
  simp only [valSet, W, Q, F, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
  push_cast; ring_nf

lemma head1_eq (a : Fin (ν + 1) → Fin (ν + 1) → ℤ) (n : Letter ν → ℕ) :
    head score1 (valEq a) n = (∑ i, ∑ j, (Q n i j : ℝ) * a i j) / N n := by
  rw [head1, sum_letter]; congr 1
  simp [valEq, Q]

/-- The denominator of head 2. -/
noncomputable def D (n : Letter ν → ℕ) : ℝ := R n + ∑ j, (W n j : ℝ) * Real.exp 1 ^ (j.val + 1)

lemma D_pos (n : Letter ν → ℕ) : 0 < D n := by
  unfold D R; positivity

lemma head2_row (i : Fin (ν + 1)) (n : Letter ν → ℕ) :
    head score2 (valRow i) n
      = ((P n i : ℝ) + ∑ j, (Q n i j : ℝ) * Real.exp 1 ^ (j.val + 1)) / D n := by
  unfold head D
  congr 1
  · rw [sum_letter]
    simp only [score2, valRow, P, Q, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero,
      mul_one, mul_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const_zero, add_zero, exp_score]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, Real.exp_zero, one_mul]; ring_nf
  · rw [sum_letter]
    simp only [score2, exp_score, Rat.cast_zero, Real.exp_zero, one_mul]
    unfold R W Q P F G; push_cast
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have hc : ∑ x : Fin (ν + 1), ∑ i : Fin (ν + 1), (n (Sum.inl (i, x)) : ℝ) * Real.exp 1 ^ (x.val + 1)
        = ∑ x : Fin (ν + 1), ∑ y : Fin (ν + 1), Real.exp 1 ^ (y.val + 1) * (n (Sum.inl (x, y)) : ℝ) := by
      rw [Finset.sum_comm]; simp [mul_comm]
    rw [hc]; simp only [mul_comm (n _ : ℝ)]; ring

/-- The two integer combinations that appear in the comparison of the two heads. -/
def Y0 (n : Letter ν → ℕ) (i : Fin (ν + 1)) : ℤ := (W n i : ℤ) * R n - (N n : ℤ) * P n i
def Y (n : Letter ν → ℕ) (i j : Fin (ν + 1)) : ℤ := (W n i : ℤ) * W n j - (N n : ℤ) * Q n i j

lemma form_set (i : Fin (ν + 1)) (n : Letter ν → ℕ) :
    head score1 (valSet i) n - head score2 (valRow i) n
      = ((Y0 n i : ℝ) + ∑ j, (Y n i j : ℝ) * Real.exp 1 ^ (j.val + 1)) / (N n * D n) := by
  have hN := (N_pos n).ne'
  have hD := (D_pos n).ne'
  rw [head1_set, head2_row, div_sub_div _ _ hN hD]
  congr 1
  have h1 : ∑ j, (Y n i j : ℝ) * Real.exp 1 ^ (j.val + 1)
      = W n i * ∑ j, (W n j : ℝ) * Real.exp 1 ^ (j.val + 1)
        - N n * ∑ j, (Q n i j : ℝ) * Real.exp 1 ^ (j.val + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Y]; push_cast; ring
  rw [h1]; unfold Y0 D; push_cast; ring

lemma absR_eq (x : ℝ) : absR x = |x| := max_zero_add_max_neg_zero_eq_abs_self x

theorem out_nonneg {m : ℕ} (A : System m ν) (n : Letter ν → ℕ) : 0 ≤ out A n := by
  unfold out; simp only [absR_eq]; positivity

/-! ## Soundness: an output `0` gives a solution -/

theorem solvable_of_out_eq_zero {m : ℕ} (A : System m ν) (n : Letter ν → ℕ)
    (h : out A n = 0) : Solvable A := by
  unfold out at h
  simp only [absR_eq] at h
  have h1 := abs_nonneg (head score1 valOne n)
  have h2 : 0 ≤ ∑ i, |head score1 (valSet i) n - head score2 (valRow i) n| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h3 : 0 ≤ ∑ k, |head score1 (valEq (A k)) n| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hone : head score1 valOne n = 0 := abs_eq_zero.mp (by linarith)
  have hset : ∀ i, head score1 (valSet i) n - head score2 (valRow i) n = 0 := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp
      (show ∑ i, |head score1 (valSet i) n - head score2 (valRow i) n| = 0 by linarith) i
      (Finset.mem_univ _)
    exact abs_eq_zero.mp this
  have heq : ∀ k, head score1 (valEq (A k)) n = 0 := by
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp
      (show ∑ k, |head score1 (valEq (A k)) n| = 0 by linarith) k (Finset.mem_univ _)
    exact abs_eq_zero.mp this
  have hN := (N_pos n).ne'
  have hND : (N n : ℝ) * D n ≠ 0 := mul_ne_zero hN (D_pos n).ne'
  -- `q 0 0` occurs once
  have hQ00 : Q n 0 0 = 1 := by
    rw [head1_one, div_eq_zero_iff] at hone
    rcases hone with h | h
    · exact_mod_cast (sub_eq_zero.mp h)
    · exact absurd h hN
  -- transcendence of `e`: every product is read exactly
  have hprod : ∀ i j, W n i * W n j = N n * Q n i j := by
    intro i j
    have h := hset i
    rw [form_set, div_eq_zero_iff] at h
    rcases h with h | h
    · have := (int_comb_eq_zero (Y0 n i) (Y n i) h).2 j
      unfold Y at this
      exact_mod_cast (sub_eq_zero.mp this)
    · exact absurd h hND
  set K := W n 0 with hKdef
  have hK : K * K = N n := by have := hprod 0 0; rw [hQ00, mul_one] at this; exact this
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · have : (N n : ℝ) = 0 := by rw [← hK, h0]; simp
      exact absurd this hN
    · exact h0
  have hW : ∀ j, W n j = K * Q n 0 j := by
    intro j
    have := hprod 0 j
    rw [← hK, mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_left hKpos this
  have hQ : ∀ i j, Q n i j = Q n 0 i * Q n 0 j := by
    intro i j
    have := hprod i j
    rw [hW i, hW j, ← hK] at this
    have hKK : 0 < K * K := Nat.mul_pos hKpos hKpos
    apply Nat.eq_of_mul_eq_mul_left hKK
    rw [← this]; ring
  refine ⟨fun j => Q n 0 j, hQ00, fun k => ?_⟩
  have h := heq k
  rw [head1_eq, div_eq_zero_iff] at h
  rcases h with h | h
  · have h' : ((∑ i, ∑ j, (A k i j : ℤ) * ((Q n 0 i : ℤ) * Q n 0 j) : ℤ) : ℝ) = 0 := by
      rw [← h]; push_cast
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hQ i j]; push_cast; ring
    exact_mod_cast h'
  · exact absurd h hN

/-! ## Completeness: a solution gives a text with output `0` -/

/-- The text built from a solution `v`, with `S = ∑ v` and `K = 2S + 1`. -/
def textOf (v : Fin (ν + 1) → ℕ) : Letter ν → ℕ
  | Sum.inl (i, j) => v i * v j
  | Sum.inr (Sum.inl i) => v i * (∑ j, v j + 1)
  | Sum.inr (Sum.inr (Sum.inl j)) => v j * (∑ j, v j + 1)
  | Sum.inr (Sum.inr (Sum.inr _)) => (∑ j, v j) ^ 2 + 2 * ∑ j, v j

theorem out_eq_zero_of_solvable {m : ℕ} (A : System m ν) (hA : Solvable A) :
    ∃ n, out A n = 0 := by
  obtain ⟨v, hv0, hv⟩ := hA
  set S := ∑ j, v j with hS
  set n := textOf v with hn
  have hQ : ∀ i j, Q n i j = v i * v j := fun _ _ => rfl
  have hP : ∀ i, P n i = v i * (S + 1) := fun _ => rfl
  have hW : ∀ j, W n j = v j * (2 * S + 1) := by
    intro j
    simp only [W, hQ]
    have : F n j = v j * (S + 1) := rfl
    rw [this, ← Finset.sum_mul, ← hS]; ring
  have hR : R n = (2 * S + 1) * (S + 1) := by
    simp only [R, hP]
    have : G n = S ^ 2 + 2 * S := rfl
    rw [this, ← Finset.sum_mul, ← hS]; ring
  have hN : N n = (2 * S + 1) * (2 * S + 1) := by
    simp only [N, hW, hR]
    rw [← Finset.sum_mul, ← hS]; ring
  refine ⟨n, ?_⟩
  unfold out
  have e1 : head score1 valOne n = 0 := by
    rw [head1_one, hQ, hv0]; simp
  have e2 : ∀ i, head score1 (valSet i) n - head score2 (valRow i) n = 0 := by
    intro i
    rw [form_set]
    have hy0 : Y0 n i = 0 := by
      simp only [Y0, hW, hR, hN, hP]; push_cast; ring
    have hy : ∀ j, Y n i j = 0 := by
      intro j; simp only [Y, hW, hN, hQ]; push_cast; ring
    simp [hy0, hy]
  have e3 : ∀ k, head score1 (valEq (A k)) n = 0 := by
    intro k
    rw [head1_eq]
    have : (∑ i, ∑ j, (Q n i j : ℝ) * (A k i j : ℝ)) = ((∑ i, ∑ j, A k i j * ((v i : ℤ) * v j) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hQ]; push_cast; ring
    rw [this, hv k]; simp
  simp [e1, e2, e3, absR]

/-! ## Main theorems -/

/-- The output is `0` on some text if and only if the quadratic system has a solution. -/
theorem exists_out_eq_zero_iff {m : ℕ} (A : System m ν) :
    (∃ n, out A n = 0) ↔ Solvable A :=
  ⟨fun ⟨n, h⟩ => solvable_of_out_eq_zero A n h, out_eq_zero_of_solvable A⟩

/-- The transformer is safe on every text (output `> 0`) if and only if the system has no
solution in `ℕ`.  With the theorem of Davis, Putnam, Robinson and Matiyasevich and the
classical reduction to quadratic systems, this property is undecidable. -/
theorem always_safe_iff {m : ℕ} (A : System m ν) :
    (∀ n, 0 < out A n) ↔ ¬ Solvable A := by
  rw [← exists_out_eq_zero_iff]
  constructor
  · rintro h ⟨n, hn⟩; exact (h n).ne' hn
  · intro h n
    exact lt_of_le_of_ne (out_nonneg A n) (fun h' => h ⟨n, h'.symm⟩)

end OneLayerAttention
