/-
# Article D — `thm:F` (no constant factor for `p = 2`), from the results it uses as hypotheses
-/
import CompleteInstances.D_Fekete

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace CompleteInstances

/-- What the proof of `thm:F` uses about `W_2` (results of the article not formalised here, admitted):
`W_2 > 0` on `k ≥ 16`; `cor:proof`(i): `W_2(k) ≤ R 2^{bk} k^{-1/6}` for `k ≥ 655`
(`R = R_0 + 11456`, `b = σ_2`); `cor:proof`: `W_2(k)^{1/k} → 2^b`; `rem:quant`: eventually
`W_2(k) ≥ 2^{bk - 3√k - 1}`. -/
structure FHyp (W : ℕ → ℝ) (b R : ℝ) : Prop where
  pos : ∀ k, 16 ≤ k → 0 < W k
  up : ∀ k, 655 ≤ k → W k ≤ R * (2 : ℝ) ^ (b * k) * (k : ℝ) ^ (-(1 / 6 : ℝ))
  lim : Tendsto (fun k : ℕ => W k ^ (1 / (k : ℝ))) atTop (𝓝 ((2 : ℝ) ^ b))
  low : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (b * k - 3 * Real.sqrt k - 1) ≤ W k

variable {W : ℕ → ℝ} {b R : ℝ}

/-- `thm:F`, first statement: for `C ≥ 1`, `0 ≤ c`, `n ≥ 655` with `n^{1/6-c} > 2^c C R`, some
`m = 2^i n` has `W_2(2m) > C m^c W_2(m)^2`. -/
theorem thmF_main (h : FHyp W b R) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 ≤ c) {n : ℕ} (hn : 655 ≤ n)
    (hnc : (2 : ℝ) ^ c * C * R < (n : ℝ) ^ (1 / 6 - c)) :
    ∃ i : ℕ, C * ((2 ^ i * n : ℕ) : ℝ) ^ c * W (2 ^ i * n) ^ 2 < W (2 * (2 ^ i * n)) := by
  by_contra hcon
  push_neg at hcon
  have hlow := doubling_i (n0 := 16) h.pos (by positivity) h.lim (by omega) (by omega) hC hc hcon
  have hup := h.up n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2b : (0 : ℝ) < (2 : ℝ) ^ (b * n) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hlow
  have := hlow.trans hup
  rw [div_le_iff₀ (by positivity)] at this
  -- `2^{bn} ≤ R 2^{bn} n^{-1/6} C (2n)^c`, hence `n^{1/6} ≤ R C 2^c n^c`
  have e1 : (2 * (n : ℝ)) ^ c = 2 ^ c * (n : ℝ) ^ c := Real.mul_rpow (by norm_num) hnpos.le
  have e2 : (n : ℝ) ^ (1 / 6 - c) * (n : ℝ) ^ c * (n : ℝ) ^ (-(1 / 6 : ℝ)) = 1 := by
    rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; norm_num
  have key : (n : ℝ) ^ (1 / 6 - c) ≤ 2 ^ c * C * R := by
    have h3 : (2 : ℝ) ^ (b * n) * 1 ≤ (2 : ℝ) ^ (b * n) * (R * (n : ℝ) ^ (-(1 / 6 : ℝ)) * C *
        (2 ^ c * (n : ℝ) ^ c)) := by rw [← e1]; linarith
    have h4 := le_of_mul_le_mul_left h3 h2b
    have hnc0 : 0 < (n : ℝ) ^ (1 / 6 - c) := by positivity
    calc (n : ℝ) ^ (1 / 6 - c) = (n : ℝ) ^ (1 / 6 - c) * 1 := by ring
      _ ≤ (n : ℝ) ^ (1 / 6 - c) * (R * (n : ℝ) ^ (-(1 / 6 : ℝ)) * C * (2 ^ c * (n : ℝ) ^ c)) :=
          mul_le_mul_of_nonneg_left h4 hnc0.le
      _ = 2 ^ c * C * R * ((n : ℝ) ^ (1 / 6 - c) * (n : ℝ) ^ c * (n : ℝ) ^ (-(1 / 6 : ℝ))) := by ring
      _ = 2 ^ c * C * R := by rw [e2, mul_one]
  linarith

/-- Large `n` with `n^{1/6-c} > X` exist beyond any bound. -/
lemma exists_large {c : ℝ} (hc : c < 1 / 6) (X : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 655 ≤ n ∧ X < (n : ℝ) ^ (1 / 6 - c) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 6 - c)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := (((ht.eventually_gt_atTop X).and (eventually_ge_atTop N)).and
    (eventually_ge_atTop 655)).exists
  exact ⟨n, hn.1.2, hn.2, hn.1.1⟩

/-- `thm:F`: there is no constant `C` with `W_2(a+b) ≤ C W_2(a) W_2(b)` for all sufficiently
large `a, b`. -/
theorem thmF_no_const (h : FHyp W b R) (hR : 0 < R) :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b → W (a + b) ≤ C * W a * W b := by
  rintro ⟨C, N, hCN⟩
  set C' := max C 1
  obtain ⟨n, hNn, hn, hnc⟩ := exists_large (c := 0) (by norm_num) (2 ^ (0 : ℝ) * C' * R) N
  obtain ⟨i, hi⟩ := thmF_main h (le_max_right C 1) le_rfl hn hnc
  set m := 2 ^ i * n
  have hm : N ≤ m := hNn.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have := hCN m m hm hm
  rw [← two_mul] at this
  have hW : 0 ≤ W m ^ 2 := sq_nonneg _
  simp only [Real.rpow_zero, mul_one] at hi
  nlinarith [le_max_left C 1, mul_le_mul_of_nonneg_right (le_max_left C 1) hW]

/-- `thm:F`: `sup_m W_2(2m)/(m^c W_2(m)^2) = ∞` for every `0 ≤ c < 1/6`. -/
theorem thmF_sup (h : FHyp W b R) (hR : 0 < R) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 6) (B : ℝ) :
    ∃ m : ℕ, B < W (2 * m) / ((m : ℝ) ^ c * W m ^ 2) := by
  set C' := max B 1
  obtain ⟨n, -, hn, hnc⟩ := exists_large hc (2 ^ c * C' * R) 0
  obtain ⟨i, hi⟩ := thmF_main h (le_max_right B 1) hc0 hn hnc
  refine ⟨2 ^ i * n, ?_⟩
  have hm : 655 ≤ 2 ^ i * n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hWm : 0 < W (2 ^ i * n) := h.pos (2 ^ i * n) (by omega)
  have hden : 0 < ((2 ^ i * n : ℕ) : ℝ) ^ c * W (2 ^ i * n) ^ 2 := by
    have : (0 : ℝ) < ((2 ^ i * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 ^ i * n by omega)
    have := Real.rpow_pos_of_pos this c
    positivity
  rw [lt_div_iff₀ hden]
  calc B * (((2 ^ i * n : ℕ) : ℝ) ^ c * W (2 ^ i * n) ^ 2)
      ≤ C' * (((2 ^ i * n : ℕ) : ℝ) ^ c * W (2 ^ i * n) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left B 1) hden.le
    _ < W (2 * (2 ^ i * n)) := by rw [← mul_assoc]; exact hi

/-- `thm:F`, last statement: `W_2(a+b) ≤ 2^{O(√(a+b))} W_2(a) W_2(b)` for all large `a, b`. -/
theorem thmF_upper (h : FHyp W b R) (hR : 1 ≤ R) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ a c, N ≤ a → N ≤ c →
      W (a + c) ≤ (2 : ℝ) ^ (K * Real.sqrt (a + c : ℕ)) * W a * W c := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 h.low
  refine ⟨Real.logb 2 R + 8, max N0 655, fun a c ha hc => ?_⟩
  have ha' : N0 ≤ a := le_of_max_le_left ha
  have hc' : N0 ≤ c := le_of_max_le_left hc
  have hWa := hN0 a ha'
  have hWc := hN0 c hc'
  have hup := h.up (a + c) (by have := le_of_max_le_right ha; omega)
  have hac : (1 : ℝ) ≤ (a + c : ℕ) := by exact_mod_cast (show 1 ≤ a + c by have := le_of_max_le_right ha; omega)
  -- `k^{-1/6} ≤ 1`
  have hk : ((a + c : ℕ) : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hac (by norm_num)
  have hup' : W (a + c) ≤ R * (2 : ℝ) ^ (b * (a + c : ℕ)) := by
    have : 0 ≤ R * (2 : ℝ) ^ (b * (a + c : ℕ)) := by positivity
    nlinarith
  have hsa : Real.sqrt a ≤ Real.sqrt (a + c : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith [(c.cast_nonneg : (0:ℝ) ≤ c)])
  have hsc : Real.sqrt c ≤ Real.sqrt (a + c : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith [(a.cast_nonneg : (0:ℝ) ≤ a)])
  have hs1 : 1 ≤ Real.sqrt (a + c : ℕ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using hac
  have hlR : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  -- `W(a+b) ≤ R 2^{b(a+c)} = R 2^{3√a+3√c+2} 2^{ba-3√a-1} 2^{bc-3√c-1}`
  have hR2 : R = (2 : ℝ) ^ (Real.logb 2 R) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
  calc W (a + c) ≤ R * (2 : ℝ) ^ (b * (a + c : ℕ)) := hup'
    _ = (2 : ℝ) ^ (Real.logb 2 R + 3 * Real.sqrt a + 3 * Real.sqrt c + 2) *
        ((2 : ℝ) ^ (b * a - 3 * Real.sqrt a - 1) * (2 : ℝ) ^ (b * c - 3 * Real.sqrt c - 1)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        conv_lhs => rw [hR2, ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
    _ ≤ (2 : ℝ) ^ ((Real.logb 2 R + 8) * Real.sqrt (a + c : ℕ)) * (W a * W c) := by
        apply mul_le_mul _ (mul_le_mul hWa hWc (by positivity) (by linarith [h.pos a (by
          have := le_of_max_le_right ha; omega)])) (by positivity) (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith
    _ = (2 : ℝ) ^ ((Real.logb 2 R + 8) * Real.sqrt (a + c : ℕ)) * W a * W c := by ring

end CompleteInstances

#print axioms CompleteInstances.thmF_main
#print axioms CompleteInstances.thmF_no_const
#print axioms CompleteInstances.thmF_sup
#print axioms CompleteInstances.thmF_upper
