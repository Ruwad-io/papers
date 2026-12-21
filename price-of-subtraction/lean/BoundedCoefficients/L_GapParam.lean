/-
# Part I — parameters of `app:gap` and `thm:gap`
-/
import BoundedCoefficients.L_GapCore

open Finset Real

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

/-- `log m ≤ r·log r + 2r·log(2r) + 2r·log l + 2r²·log(r+1)` (real form of the bound on `m`). -/
theorem mpar_le (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    (mpar r l : ℝ) ≤ (r : ℝ) ^ r * (2 * r : ℝ) ^ (2 * r) * ((l : ℝ) * ((r : ℝ) + 1) ^ r) ^ (2 * r) := by
  have h1 : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
  have h2 : (2 * r).factorial ≤ (2 * r) ^ (2 * r) := Nat.factorial_le_pow _
  have h3 : Lpar r l - 1 ≤ l * (r + 1) ^ r := by unfold Lpar; omega
  have : mpar r l ≤ r ^ r * (2 * r) ^ (2 * r) * (l * (r + 1) ^ r) ^ (2 * r) := by
    unfold mpar
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.pow_le_pow_left h3 _)
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- The deterministic part of the parameter computation: under explicit largeness conditions on `n`
(uniform in `ε`), every separating circuit has at least `exp(log²n / (256(log log n + log(4/ε))))` gates. -/
theorem gap_bound (n : ℕ) (ε : ℝ) (hε1 : ε ≤ 1) (hεn : (n : ℝ) ^ (-(1 / 65 : ℝ)) ≤ ε)
    (E1 : 64 * (log (log n) + log 4 + log n / 65) ≤ log n)
    (E2 : 7 * log (log n) + 2 * log 2 + 2 * log 8 ≤ log n / 16)
    (E3 : 4 * log 2 ≤ log n) (E3' : 2 ≤ log n)
    (E4 : log n / 64 + log 2 ≤ (n : ℝ) ^ (64 / 65 : ℝ) / 8)
    (C : BCirc (Fin n × Fin n)) (hpos : ∀ G, HasPM G → C.eval G = true)
    (hneg : ∀ G, (nu G : ℝ) ≤ ε * n → C.eval G = false) :
    exp (log n ^ 2 / (256 * (log (log n) + log (4 / ε)))) ≤ BCirc.gates C := by
  set L := log (n : ℝ) with hLdef
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [L] at E3'; linarith
    · exact_mod_cast h
  have hn1 : (1 : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hn0
    · exact_mod_cast h
  have hε0 : 0 < ε := lt_of_lt_of_le (rpow_pos_of_pos hn0 _) hεn
  set q := ε / 4 with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by linarith
  set β := log (4 / ε) with hβdef
  have hlog4 : (1 : ℝ) < log 4 := by
    have := Real.log_two_gt_d9
    have : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith
  have hβlo : log 4 ≤ β := log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hβhi : β ≤ log 4 + L / 65 := by
    have h1 : 1 / ε ≤ (n : ℝ) ^ (1 / 65 : ℝ) := by
      rw [div_le_iff₀ hε0]
      calc (1 : ℝ) = (n : ℝ) ^ (1 / 65 : ℝ) * (n : ℝ) ^ (-(1 / 65 : ℝ)) := by
            rw [← rpow_add hn0]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hεn (by positivity)
    have h2 : log (1 / ε) ≤ L / 65 := by
      calc log (1 / ε) ≤ log ((n : ℝ) ^ (1 / 65 : ℝ)) := log_le_log (by positivity) h1
        _ = L / 65 := by rw [log_rpow hn0]; ring
    calc β = log 4 + log (1 / ε) := by
          rw [hβdef, show 4 / ε = 4 * (1 / ε) by ring, log_mul (by norm_num) (by positivity)]
      _ ≤ _ := by linarith
  have hlogq : log (1 / q) = β := by rw [hqdef, hβdef]; congr 1; field_simp
  set B := log L + β with hBdef
  have hlogL0 : 0 < log L := log_pos (by linarith)
  have hB1 : 1 < B := by linarith
  have hB0 : 0 < B := by linarith
  have h64B : 64 * B ≤ L := by linarith
  set x := L / (64 * B) with hxdef
  have hx1 : 1 ≤ x := by rw [le_div_iff₀ (by positivity)]; linarith
  have hxL : x ≤ L / 64 := by
    rw [hxdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  set r := ⌊x⌋₊ with hrdef
  have hr1 : 1 ≤ r := Nat.le_floor (by exact_mod_cast hx1)
  have hrx : (r : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxr : x < r + 1 := Nat.lt_floor_add_one x
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr2x : x ≤ 2 * r := by linarith
  have hrβ : (r : ℝ) * β ≤ L / 64 := by
    calc (r : ℝ) * β ≤ x * B := mul_le_mul hrx (by linarith) (by linarith) (by linarith)
      _ = L / 64 := by rw [hxdef]; field_simp
  have hrB : (r : ℝ) * B ≤ L / 64 := by
    calc (r : ℝ) * B ≤ x * B := mul_le_mul_of_nonneg_right hrx hB0.le
      _ = L / 64 := by rw [hxdef]; field_simp
  have hr1L : (r : ℝ) + 1 ≤ L := by linarith
  -- `q^r ≥ exp(-L/64)`
  have hqr : exp (-(L / 64)) ≤ q ^ r := by
    have : q ^ r = exp (-((r : ℝ) * β)) := by
      rw [← hlogq, one_div, log_inv, mul_neg, neg_neg, ← log_pow, exp_log (by positivity)]
    rw [this]; exact exp_le_exp.2 (by linarith)
  have hqr1 : q ^ r ≤ 1 := pow_le_one₀ hq0.le hq1
  have hqr0 : 0 < q ^ r := by positivity
  -- `l`
  set l := ⌈4 * ((r : ℝ) + 1) * L / q ^ r⌉₊ with hldef
  have hlge : 4 * ((r : ℝ) + 1) * L / q ^ r ≤ l := Nat.le_ceil _
  have hbig : 16 ≤ 4 * ((r : ℝ) + 1) * L / q ^ r := by
    rw [le_div_iff₀ hqr0]
    have h16 : (16 : ℝ) ≤ 4 * ((r : ℝ) + 1) * L := by nlinarith
    nlinarith
  have hl2 : 2 ≤ l := by
    have : (2 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have hlle : (l : ℝ) ≤ 8 * ((r : ℝ) + 1) * L / q ^ r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * ((r : ℝ) + 1) * L / q ^ r by positivity)
    have h8 : 8 * ((r : ℝ) + 1) * L / q ^ r = 2 * (4 * ((r : ℝ) + 1) * L / q ^ r) := by ring
    rw [h8]; linarith
  have hl0 : (0 : ℝ) < l := by have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
                               linarith
  -- `log m ≤ r L / 8`
  set M := (mpar r l : ℝ) with hMdef
  have hM1 : (1 : ℝ) ≤ M := by
    have : 1 ≤ mpar r l := by
      unfold mpar
      have h2 : 2 ≤ Lpar r l := by
        unfold Lpar; have := Nat.one_le_pow r (r+1) (by omega); nlinarith
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.one_le_pow _ _ (by omega))
    rw [hMdef]; exact_mod_cast this
  have hlogr : log r ≤ log L := log_le_log (by linarith) (by linarith)
  have hlog2r : log (2 * r) ≤ log 2 + log L := by
    rw [← log_mul (by norm_num) (by linarith)]; exact log_le_log (by linarith) (by linarith)
  have hlogr1 : log ((r : ℝ) + 1) ≤ log L := log_le_log (by linarith) hr1L
  have hlogl : log l ≤ log 8 + 2 * log L + (r : ℝ) * β := by
    have h8 : 8 * ((r : ℝ) + 1) * L / q ^ r = 8 * ((r : ℝ) + 1) * L * (1 / q) ^ r := by
      rw [div_eq_mul_one_div, one_div_pow]
    calc log l ≤ log (8 * ((r : ℝ) + 1) * L * (1 / q) ^ r) := log_le_log hl0 (h8 ▸ hlle)
      _ = log 8 + log ((r : ℝ) + 1) + log L + r * log (1 / q) := by
          rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
            log_mul (by positivity) (by positivity), log_pow]
      _ ≤ _ := by rw [hlogq]; linarith
  have hlogM : log M ≤ (r : ℝ) * L / 8 := by
    have hb := mpar_le r l hr1 (by omega)
    have hpos : (0 : ℝ) < (r : ℝ) ^ r * (2 * r : ℝ) ^ (2 * r) * ((l : ℝ) * ((r : ℝ) + 1) ^ r) ^ (2 * r) := by
      positivity
    calc log M ≤ log ((r : ℝ) ^ r * (2 * r : ℝ) ^ (2 * r) * ((l : ℝ) * ((r : ℝ) + 1) ^ r) ^ (2 * r)) :=
          log_le_log (by linarith) hb
      _ = r * log r + (2 * r) * log (2 * r) + (2 * r) * (log l + r * log ((r : ℝ) + 1)) := by
          have ha : (0:ℝ) < (r:ℝ)^r := by positivity
          have hb : (0:ℝ) < (2*r:ℝ)^(2*r) := by positivity
          have hc : (0:ℝ) < ((l:ℝ) * ((r:ℝ)+1)^r)^(2*r) := by positivity
          have hd : (0:ℝ) < ((r:ℝ)+1)^r := by positivity
          rw [log_mul (mul_pos ha hb).ne' hc.ne', log_mul ha.ne' hb.ne', log_pow, log_pow, log_pow,
            log_mul hl0.ne' hd.ne', log_pow]
          push_cast; ring
      _ ≤ r * log L + (2 * r) * (log 2 + log L) + (2 * r) * ((log 8 + 2 * log L + r * β) + r * log L) := by
          have : (0 : ℝ) ≤ r := by linarith
          gcongr
      _ = r * (7 * log L + 2 * log 2 + 2 * log 8) + 2 * r * (r * B) := by rw [hBdef]; ring
      _ ≤ r * (L / 16) + 2 * r * (L / 64) := by gcongr
      _ = r * L * (3 / 32) := by ring
      _ ≤ r * L / 8 := by have : (0 : ℝ) ≤ r * L := by positivity
                          linarith
  have hlogM0 : 0 ≤ log M := log_nonneg hM1
  -- the alternative of `gap_core`
  set K := ⌊ε * n⌋₊ with hKdef
  have hneg' : ∀ G, nu G ≤ K → C.eval G = false := by
    intro G hG
    apply hneg
    calc (nu G : ℝ) ≤ K := by exact_mod_cast hG
      _ ≤ ε * n := Nat.floor_le (by positivity)
  set t := (BCirc.gates C : ℝ) with htdef
  have key : r * L / 2 ≤ log t ∧ 0 < t := by
    rcases gap_core q hq0.le hq1 r l hr1 hl2 K C hpos hneg' with ha | hb
    · -- case (a)
      have hfac : ((n - r : ℕ) : ℝ) ^ (r + 1) * ((n - (r + 1)).factorial : ℝ) ≤ n.factorial := by
        have h1 := Nat.pow_sub_le_descFactorial n (r + 1)
        have h2 := Nat.factorial_mul_descFactorial (show r + 1 ≤ n by
          have : (r : ℝ) + 1 ≤ n := hr1L.trans ((log_le_sub_one_of_pos hn0).trans (by linarith))
          exact_mod_cast this)
        have : (n - r) ^ (r + 1) * (n - (r + 1)).factorial ≤ n.factorial := by
          rw [← h2, mul_comm]
          exact Nat.mul_le_mul_left _ (by simpa [Nat.add_sub_add_right] using h1)
        exact_mod_cast this
      have hfpos : (0 : ℝ) < (n - (r + 1)).factorial := by exact_mod_cast Nat.factorial_pos _
      have hnr : ((n - r : ℕ) : ℝ) ^ (r + 1) ≤ t * M ^ 2 := by
        have := hfac.trans ha
        exact le_of_mul_le_mul_right this hfpos
      have hrn : (r : ℝ) ≤ n / 2 := by
        have := log_le_sub_one_of_pos hn0
        linarith
      have hnr2 : (n : ℝ) / 2 ≤ ((n - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by exact_mod_cast (show (r : ℝ) ≤ n by linarith))]; linarith
      have hn2pos : (0 : ℝ) < n / 2 := by positivity
      have htpos : 0 < t := by
        by_contra h
        push Not at h
        have : t * M ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
        have : (0 : ℝ) < ((n - r : ℕ) : ℝ) ^ (r + 1) := pow_pos (by linarith) _
        linarith
      refine ⟨?_, htpos⟩
      have := log_le_log (pow_pos hn2pos _) ((pow_le_pow_left₀ hn2pos.le hnr2 _).trans hnr)
      rw [log_pow, log_mul htpos.ne' (by positivity), log_pow, log_div hn0.ne' (by norm_num)] at this
      push_cast at this
      have expand : ((r : ℝ) + 1) * (L - log 2) = r * L + L - r * log 2 - log 2 := by ring
      have h1 : (r : ℝ) * (4 * log 2) ≤ r * L := mul_le_mul_of_nonneg_left E3 (by linarith)
      have hl2' : 0 < log 2 := log_pos (by norm_num)
      linarith
    · -- case (b)
      have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; ring
      have hP := Pr_manyFalse (V := Fin n ⊕ Fin n) hq0.le hq1 (K + 1)
      rw [hcard] at hP
      have hεn' : (n : ℝ) ^ (64 / 65 : ℝ) ≤ ε * n := by
        calc (n : ℝ) ^ (64 / 65 : ℝ) = (n : ℝ) ^ (-(1 / 65 : ℝ)) * n := by
              rw [show (64 / 65 : ℝ) = -(1 / 65) + 1 by norm_num, rpow_add hn0, rpow_one]
          _ ≤ ε * n := mul_le_mul_of_nonneg_right hεn hn0.le
      have hK : ε * n ≤ (K + 1 : ℕ) := by
        push_cast; exact (Nat.lt_floor_add_one _).le
      have h2K : exp (ε * n * log 2) ≤ (2 : ℝ) ^ (K + 1) := by
        rw [← exp_log (show (0 : ℝ) < 2 ^ (K + 1) by positivity), log_pow]
        exact exp_le_exp.2 (mul_le_mul_of_nonneg_right hK (log_nonneg (by norm_num)))
      have h1q : (1 + q) ^ (2 * n) ≤ exp (ε * n / 2) := by
        calc (1 + q) ^ (2 * n) ≤ exp q ^ (2 * n) := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp q]) _
          _ = exp (ε * n / 2) := by rw [← exp_nat_mul, hqdef]; push_cast; ring_nf
      set P := Pr q (fun x : Fin n ⊕ Fin n → Bool => K + 1 ≤ falseCount x)
      have hPle : P ≤ exp (-(L / 64)) / 2 := by
        have hl2 := Real.log_two_gt_d9
        have h1 : P * exp (ε * n * log 2) ≤ exp (ε * n / 2) := by
          have hP0 : 0 ≤ P := Pr_nonneg hq0.le hq1 _
          calc P * exp (ε * n * log 2) ≤ P * 2 ^ (K + 1) := mul_le_mul_of_nonneg_left h2K hP0
            _ ≤ _ := hP.trans h1q
        have h2 : P ≤ exp (-(ε * n / 8)) := by
          rw [← le_div_iff₀ (exp_pos _), ← exp_sub] at h1
          have hεn0 : 0 ≤ ε * n := by positivity
          have : ε * n * (5 / 8) ≤ ε * n * log 2 := mul_le_mul_of_nonneg_left (by linarith) hεn0
          exact h1.trans (exp_le_exp.2 (by linarith))
        refine h2.trans ?_
        rw [show exp (-(L / 64)) / 2 = exp (-(L / 64) - log 2) by rw [exp_sub, exp_log (by norm_num)]]
        exact exp_le_exp.2 (by linarith)
      have hδ : (1 - q ^ r) ^ l ≤ exp (-(4 * ((r : ℝ) + 1) * L)) := by
        calc (1 - q ^ r) ^ l ≤ exp (-q ^ r) ^ l :=
              pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-q ^ r)]) _
          _ = exp (-(q ^ r * l)) := by rw [← exp_nat_mul]; ring_nf
          _ ≤ _ := by
              apply exp_le_exp.2
              have : 4 * ((r : ℝ) + 1) * L ≤ q ^ r * l := by
                rw [div_le_iff₀ hqr0] at hlge; linarith
              linarith
      have hlhs : exp (-(L / 64)) / 2 ≤ t * M ^ 2 * exp (-(4 * ((r : ℝ) + 1) * L)) := by
        have := hb
        calc exp (-(L / 64)) / 2 ≤ q ^ r - P := by linarith
          _ ≤ _ := this.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
      have htpos : 0 < t := by
        by_contra h
        push Not at h
        have : t * M ^ 2 * exp (-(4 * ((r : ℝ) + 1) * L)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (by positivity)) (by positivity)
        have : 0 < exp (-(L / 64)) / 2 := by positivity
        linarith
      refine ⟨?_, htpos⟩
      have := log_le_log (by positivity) hlhs
      rw [log_div (by positivity) (by norm_num), log_exp, log_mul (by positivity) (by positivity),
        log_mul htpos.ne' (by positivity), log_pow, log_exp] at this
      have hlog2 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      push_cast at this
      have : (0 : ℝ) ≤ r * L := by positivity
      have expand : 4 * ((r : ℝ) + 1) * L = 4 * (r * L) + 4 * L := by ring
      linarith
  obtain ⟨hlt, htpos⟩ := key
  rw [← exp_log htpos]
  apply exp_le_exp.2
  refine le_trans ?_ hlt
  rw [div_le_iff₀ (by positivity)]
  have : L ^ 2 = 64 * B * x * L := by rw [hxdef]; field_simp
  rw [this]
  have h := mul_le_mul_of_nonneg_left hr2x (show (0 : ℝ) ≤ 64 * B * L by positivity)
  have e1 : (r : ℝ) * L / 2 * (256 * B) = 64 * B * L * (2 * r) := by ring
  have e2 : 64 * B * x * L = 64 * B * L * x := by ring
  rw [e1, e2]; exact h

end BoundedCoefficients

#print axioms BoundedCoefficients.gap_bound
