/-
# Article D — `thm:U` (width at a finite level), first statement and the upper bound on `W₃(k)`

`w(Φ) ≤ 3 + 4τ ln N (1 + 281306 τ² m₃(3k)^{1/3})` for every unsatisfiable instance `Φ` of `LS₃` on
`𝔽₃^k`: Algorithm T as a refutation (`solve_width`, `D_Solve`) with the counting bound of a phase
proved from `lem:countfin` and `lem:mgrow` (proof of `thm:U`, cases `j ≥ 1` and `j ≤ 0`).
-/
import CompleteInstances.D_Solve
import CompleteInstances.D_Fekete

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace CompleteInstances

/-- `B_k = 558.1451 · m₃(3k)^{1/3}`. -/
noncomputable def Bk (k : ℕ) : ℝ := 558.1451 * (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3)

lemma m3_ge (k : ℕ) (hk : 1 ≤ k) : (2 : ℝ) ^ (3 * k - 2) ≤ mp 3 (3 * k) := by
  have h1 := two_pow_le_r3 (3 * k - 2)
  have h2 := (m3_r3 (3 * k - 2)).2
  rw [show 3 * k - 2 + 2 = 3 * k by omega] at h2
  exact_mod_cast h1.trans h2

lemma Bk_nonneg (k : ℕ) : 0 ≤ Bk k := by unfold Bk; positivity

/-- The counting bound of a phase on `𝔽₃^k` (proof of `thm:U`): `T ≤ 558.1451 m₃(3k)^{1/3} √Π`. -/
theorem countHyp_V (k : ℕ) (hk : 1 ≤ k) : CountHyp (V 3 k) (Bk k) := by
  classical
  intro S0 T c1 c2 c3 hT hord
  set Pp : ℕ := 2 ^ (c1 + c2 + c3) with hPdef
  have hPr : (2:ℝ) ^ c1 * (2:ℝ) ^ c2 * (2:ℝ) ^ c3 = (Pp : ℝ) := by
    rw [hPdef]; push_cast; rw [pow_add, pow_add]
  rw [hPr]
  have hPpos : (1 : ℝ) ≤ Pp := by rw [hPdef]; exact_mod_cast Nat.one_le_two_pow
  set m : ℝ := (mp 3 (3 * k) : ℝ) with hm
  have hm1 : (2 : ℝ) ^ (3 * k - 2) ≤ m := m3_ge k hk
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm1
  set C6 : ℝ := 558.1451 ^ 6 with hC6
  -- it suffices to compare sixth powers
  suffices h6 : (T.card : ℝ) ^ 6 ≤ C6 * m ^ 2 * (Pp : ℝ) ^ 3 by
    have hB : (Bk k * Real.sqrt Pp) ^ 6 = C6 * m ^ 2 * (Pp : ℝ) ^ 3 := by
      unfold Bk
      rw [mul_pow, mul_pow, hC6, ← hm]
      have e1 : (m ^ ((1 : ℝ) / 3)) ^ 6 = m ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
      have e2 : (Real.sqrt Pp) ^ 6 = (Pp : ℝ) ^ 3 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      rw [e1, e2]
    have h0 : 0 ≤ Bk k * Real.sqrt Pp := mul_nonneg (Bk_nonneg k) (Real.sqrt_nonneg _)
    rw [← hB] at h6
    exact (pow_le_pow_iff_left₀ (by positivity) h0 (by norm_num)).1 h6
  have hex : ∃ t : ℕ, 6000 * Pp ≤ 3 ^ t := ⟨6000 * Pp, (Nat.lt_pow_self (by norm_num)).le⟩
  set t := Nat.find hex with ht
  have hspec : 6000 * Pp ≤ 3 ^ t := Nat.find_spec hex
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    rw [this] at hspec; have : 1 ≤ Pp := Nat.one_le_two_pow; simp at hspec; omega
  have hmin : 3 ^ (t - 1) < 6000 * Pp := by
    have := Nat.find_min hex (show t - 1 < t by omega); omega
  have hmin' : (3 : ℝ) ^ t < 18000 * Pp := by
    have : 3 ^ t < 18000 * Pp := by
      rw [show t = t - 1 + 1 by omega, pow_succ]; omega
    exact_mod_cast this
  have hT0 : (0 : ℝ) ≤ T.card := by positivity
  by_cases htk : t < 3 * k
  · -- case `j ≥ 1`
    set j := 3 * k - t with hj
    have hj1 : 1 ≤ j := by omega
    have hcf := countfin (j := j) S0 T (2 * 2 ^ c1) (2 * 2 ^ c2) (2 * 2 ^ c3) hT ?_ hj1 ?_
    rotate_left
    · intro ℓ hℓ
      obtain ⟨x, y, z, e, s, n1, n2, n3, dx, dy, dz⟩ := hord ℓ hℓ
      refine ⟨x, y, z, e, s, n1, n2, n3, ?_, ?_, ?_⟩
      · have : deg S0 x ≤ 2 ^ (c1 + 1) := dx.le
        have : (deg S0 x : ℝ) ≤ (2 : ℝ) ^ (c1 + 1) := by exact_mod_cast this
        rwa [pow_succ, mul_comm] at this
      · have : deg S0 y ≤ 2 ^ (c2 + 1) := dy.le
        have : (deg S0 y : ℝ) ≤ (2 : ℝ) ^ (c2 + 1) := by exact_mod_cast this
        rwa [pow_succ, mul_comm] at this
      · have : deg S0 z ≤ 2 ^ (c3 + 1) := dz.le
        have : (deg S0 z : ℝ) ≤ (2 : ℝ) ^ (c3 + 1) := by exact_mod_cast this
        rwa [pow_succ, mul_comm] at this
    · have e : (3 : ℝ) ^ j * (750 * (2 * 2 ^ c1 * (2 * 2 ^ c2) * (2 * 2 ^ c3))) =
          3 ^ j * (6000 * Pp) := by rw [← hPr]; ring
      rw [e, show 3 * k = j + t by omega, pow_add]
      have : (6000 : ℝ) * Pp ≤ 3 ^ t := by exact_mod_cast hspec
      exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [show 3 * k - j = t by omega] at hcf
    -- `lem:mgrow`, squared: `m(j)² 3^t ≤ 16 m(3k)²`
    have hg := mgrow j t hj1
    rw [show j + t = 3 * k by omega] at hg
    have hmj0 : (0 : ℝ) ≤ mp 3 j := by positivity
    have hsq : ((3 : ℝ) ^ ((t : ℝ) / 2)) ^ 2 = 3 ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hg2 : ((mp 3 j : ℝ)) ^ 2 * 3 ^ t ≤ 16 * m ^ 2 := by
      have h0 : 0 ≤ (mp 3 j : ℝ) * 3 ^ ((t : ℝ) / 2) / 4 := by positivity
      have := pow_le_pow_left₀ h0 hg 2
      rw [div_pow, mul_pow, hsq] at this
      rw [← hm] at this; nlinarith
    have hc2 : (T.card : ℝ) ^ 6 ≤ (18 * mp 3 j * 3 ^ (2 * t)) ^ 2 := by
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hcf 2
    have e1 : (18 * (mp 3 j : ℝ) * 3 ^ (2 * t)) ^ 2 = 324 * ((mp 3 j : ℝ) ^ 2 * 3 ^ t) * ((3 : ℝ) ^ t) ^ 3 := by
      ring
    rw [e1] at hc2
    have h27 : ((3 : ℝ) ^ t) ^ 3 ≤ (18000 * Pp) ^ 3 := pow_le_pow_left₀ (by positivity) hmin'.le 3
    have hnum : (324 * 16 * 18000 ^ 3 : ℝ) ≤ C6 := by rw [hC6]; norm_num
    calc (T.card : ℝ) ^ 6 ≤ 324 * ((mp 3 j : ℝ) ^ 2 * 3 ^ t) * ((3 : ℝ) ^ t) ^ 3 := hc2
      _ ≤ 324 * (16 * m ^ 2) * (18000 * Pp) ^ 3 := by gcongr
      _ = (324 * 16 * 18000 ^ 3) * m ^ 2 * (Pp : ℝ) ^ 3 := by ring
      _ ≤ C6 * m ^ 2 * (Pp : ℝ) ^ 3 := by gcongr
  · -- case `j ≤ 0`: `Π > N³/18000` and `T ≤ |𝓛| < N²/6`
    have h3k : (3 : ℝ) ^ (3 * k) < 18000 * Pp := by
      have : 3 ^ (3 * k - 1) < 6000 * Pp := by
        by_contra h; push Not at h
        have := Nat.find_min' hex h; omega
      have : 3 ^ (3 * k) < 18000 * Pp := by
        rw [show 3 * k = 3 * k - 1 + 1 by omega, pow_succ]; omega
      exact_mod_cast this
    have hL := card_lines_le S0
    rw [card_V] at hL
    have hTL : (T.card : ℝ) ≤ (linesIn S0).card := by exact_mod_cast card_le_card hT
    set N : ℝ := (3 : ℝ) ^ k with hN
    have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hT6 : (6 * T.card : ℝ) ≤ N ^ 2 := by push_cast at hL; rw [hN]; linarith
    have h6 : (6 : ℝ) ^ 6 * (T.card : ℝ) ^ 6 ≤ N ^ 12 := by
      have := pow_le_pow_left₀ (by positivity) hT6 6
      rw [mul_pow, ← pow_mul] at this; exact this
    have hN3 : N ^ 3 < 18000 * Pp := by rw [hN, ← pow_mul, mul_comm]; exact h3k
    have hN9 : N ^ 9 ≤ 18000 ^ 3 * (Pp : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hN3.le 3
      rw [← pow_mul, mul_pow] at this; exact this
    -- `N³ = 27^k ≤ 64^k ≤ 16 m²`
    have hm2 : N ^ 3 ≤ 16 * m ^ 2 := by
      have a : N ^ 3 ≤ (64 : ℝ) ^ k := by
        rw [hN, ← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have b : (64 : ℝ) ^ k = 16 * ((2 : ℝ) ^ (3 * k - 2)) ^ 2 := by
        rw [← pow_mul, show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul]
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
        congr 1; omega
      have c : ((2 : ℝ) ^ (3 * k - 2)) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) hm1 2
      linarith
    have hnum : (16 * 18000 ^ 3 : ℝ) ≤ 6 ^ 6 * C6 := by rw [hC6]; norm_num
    have hN9' : 0 ≤ N ^ 9 := by positivity
    have key : (6 : ℝ) ^ 6 * (T.card : ℝ) ^ 6 ≤ 6 ^ 6 * (C6 * m ^ 2 * (Pp : ℝ) ^ 3) := by
      calc (6 : ℝ) ^ 6 * (T.card : ℝ) ^ 6 ≤ N ^ 12 := h6
        _ = N ^ 3 * N ^ 9 := by ring
        _ ≤ (16 * m ^ 2) * (18000 ^ 3 * (Pp : ℝ) ^ 3) := by gcongr
        _ = (16 * 18000 ^ 3) * (m ^ 2 * (Pp : ℝ) ^ 3) := by ring
        _ ≤ (6 ^ 6 * C6) * (m ^ 2 * (Pp : ℝ) ^ 3) := by gcongr
        _ = 6 ^ 6 * (C6 * m ^ 2 * (Pp : ℝ) ^ 3) := by ring
    nlinarith

/-- `τ = C(⌊log₂ N⌋ + 2, 3)`, `N = 3^k`. -/
noncomputable def tauU (k : ℕ) : ℝ := ((Nat.log 2 (3 ^ k) + 2).choose 3 : ℕ)

lemma one_le_log_three_pow {k : ℕ} (hk : 1 ≤ k) : 1 ≤ Nat.log 2 (3 ^ k) :=
  Nat.log_pos (by norm_num) (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

lemma one_le_tauU {k : ℕ} (hk : 1 ≤ k) : 1 ≤ tauU k := by
  have h := one_le_log_three_pow hk
  unfold tauU; have := @Nat.choose_pos (Nat.log 2 (3 ^ k) + 2) 3 (by omega)
  exact_mod_cast this

/-- On `𝔽₃^k`, `d_S(x) < 2^Λ` with `Λ = ⌊log₂ N⌋` (as `d_S(x) ≤ (N-1)/2`). -/
lemma deg_lt_V (k : ℕ) (S : Finset (V 3 k)) (x : V 3 k) : deg S x < 2 ^ Nat.log 2 (3 ^ k) := by
  have h1 := two_deg_le S x
  rw [card_V] at h1
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (3 ^ k)
  rw [pow_succ] at h2
  omega

/-- `thm:U`, first statement: every unsatisfiable instance `Φ` of `LS₃` on `𝔽₃^k` has
`w(Φ) ≤ 3 + 4τ ln N (1 + 281306 τ² m₃(3k)^{1/3})` (`w` = smallest width of a resolution refutation
of the CNF `⋀_ℓ C_ℓ`). -/
theorem thmU {k : ℕ} (hk : 1 ≤ k) (Φ : Finset (V 3 k) → V 3 k → Bool) (hun : ¬ ∃ v, LSSat Φ v) :
    (wid (cnf Φ) : ℝ) ≤ 3 + 4 * tauU k * Real.log ((3 : ℝ) ^ k) *
      (1 + 281306 * tauU k ^ 2 * (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3)) := by
  classical
  have hΛ : 1 ≤ Nat.log 2 (3 ^ k) := one_le_log_three_pow hk
  have hun' : ∀ v, ¬ CSat (cnf Φ) v := fun v h => hun ⟨v, (lssat_iff Φ v).2 h⟩
  have hD := solve_width hΛ (deg_lt_V k) (Bk_nonneg k) (countHyp_V k hk) Φ hun' (fun _ => none) _
    le_rfl
  rw [restr_none] at hD
  have hw := wid_le hD
  set τ := tauU k with hτdef
  have hτ : 1 ≤ τ := one_le_tauU hk
  have hτ' : ((Nat.log 2 (3 ^ k) + 2).choose 3 : ℝ) = τ := by rw [hτdef, tauU]
  rw [hτ'] at hw
  set E : ℝ := ((linesIn (freeSet (fun _ : V 3 k => (none : Option Bool)))).card : ℝ) with hE
  set N : ℝ := (3 : ℝ) ^ k with hN
  have hN1 : 3 ≤ N := by
    rw [hN]; calc (3 : ℝ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hE6 : 6 * E ≤ N ^ 2 := by
    have := card_lines_le (freeSet (fun _ : V 3 k => (none : Option Bool)))
    rw [card_V] at this; rw [hE, hN]; push_cast at this ⊢; exact this
  have hRf : Rf τ E ≤ 4 * τ * Real.log N := by
    unfold Rf; split_ifs with h
    · positivity
    · have hE1 : 1 ≤ E := not_lt.1 h
      have l1 : Real.log E ≤ Real.log (N ^ 2 / 6) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at l1
      have l6 : Real.log 2 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
      have l2 := Real.log_two_gt_d9
      push_cast at l1
      nlinarith
  set J : ℝ := 1 + 504 * τ ^ 2 * Bk k
  have hJ0 : 0 ≤ J := by have := Bk_nonneg k; positivity
  have hJ : J ≤ 1 + 281306 * τ ^ 2 * (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3) := by
    have hm : 0 ≤ (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have : 504 * τ ^ 2 * Bk k ≤ 281306 * τ ^ 2 * (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3) := by
      unfold Bk
      have : (504 : ℝ) * 558.1451 ≤ 281306 := by norm_num
      have hτ2 : 0 ≤ τ ^ 2 := by positivity
      nlinarith [mul_nonneg hτ2 hm]
    linarith
  have hX0 : 0 ≤ 3 + Rf τ E * J := by have := Rf_nonneg (E := E) (by linarith : (0:ℝ) ≤ τ); positivity
  have h1 : (wid (cnf Φ) : ℝ) ≤ 3 + Rf τ E * J :=
    le_trans (by exact_mod_cast hw) (Nat.floor_le hX0)
  have h2 : Rf τ E * J ≤ 4 * τ * Real.log N * J := mul_le_mul_of_nonneg_right hRf hJ0
  have h3 : 4 * τ * Real.log N * J ≤ 4 * τ * Real.log N *
      (1 + 281306 * τ ^ 2 * (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_left hJ (by positivity)
  linarith

/-- `W₃(k)`: the largest width `w(Φ)` of an unsatisfiable instance of `LS₃` on `𝔽₃^k` (`0` if there
is none). -/
noncomputable def W3 (k : ℕ) : ℕ :=
  sSup {w | ∃ Φ : Finset (V 3 k) → V 3 k → Bool, (¬ ∃ v, LSSat Φ v) ∧ wid (cnf Φ) = w}

/-- `thm:U` for `W₃` (first statement, maximised over instances). -/
theorem W3_le {k : ℕ} (hk : 1 ≤ k) :
    (W3 k : ℝ) ≤ 3 + 4 * tauU k * Real.log ((3 : ℝ) ^ k) *
      (1 + 281306 * tauU k ^ 2 * (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3)) := by
  set X := 3 + 4 * tauU k * Real.log ((3 : ℝ) ^ k) *
      (1 + 281306 * tauU k ^ 2 * (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3))
  have hX : 0 ≤ X := by
    have := one_le_tauU hk
    have : 0 ≤ Real.log ((3 : ℝ) ^ k) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    positivity
  have h : W3 k ≤ ⌊X⌋₊ := by
    apply csSup_le'
    rintro w ⟨Φ, hΦ, rfl⟩
    exact Nat.le_floor (thmU hk Φ hΦ)
  exact le_trans (by exact_mod_cast h) (Nat.floor_le hX)

/-- `thm:U`, second statement, with an explicit (cruder) constant:
`W₃(k) ≤ c₁ k^{10} m₃(3k)^{1/3}` for every `k ≥ 1` with `c₁ = 6·10^{11}`.  (The article's
`c₁ = 8.3·10^5` comes from an exact computation of `(3 + 4τ ln N (1 + 281306τ²))/k^{10}` for
`3 ≤ k ≤ 5000`, not reproduced here; `thm:E` only needs some constant.) -/
theorem W3_up {k : ℕ} (hk : 1 ≤ k) :
    (W3 k : ℝ) ≤ 6e11 * (k : ℝ) ^ 10 * (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3) := by
  refine (W3_le hk).trans ?_
  set μ : ℝ := (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3)
  have hm1 : (1 : ℝ) ≤ mp 3 (3 * k) := by
    have := m3_ge k hk; exact le_trans (one_le_pow₀ (by norm_num)) this
  have hμ : 1 ≤ μ := Real.one_le_rpow hm1 (by norm_num)
  set τ := tauU k
  have hτ1 : 1 ≤ τ := one_le_tauU hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- `τ ≤ 64 k³`
  have hΛ : Nat.log 2 (3 ^ k) ≤ 2 * k := by
    have : Nat.log 2 (3 ^ k) ≤ Nat.log 2 (2 ^ (2 * k)) :=
      Nat.log_mono_right (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k)
    rwa [Nat.log_pow (by norm_num)] at this
  have hτ : τ ≤ 64 * (k : ℝ) ^ 3 := by
    have a : (Nat.log 2 (3 ^ k) + 2).choose 3 ≤ (Nat.log 2 (3 ^ k) + 2) ^ 3 := Nat.choose_le_pow _ _
    have b : (Nat.log 2 (3 ^ k) + 2) ^ 3 ≤ (4 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have c : (((Nat.log 2 (3 ^ k) + 2).choose 3 : ℕ) : ℝ) ≤ ((4 * k) ^ 3 : ℕ) := by
      exact_mod_cast a.trans b
    simp only [τ, tauU]; push_cast at c ⊢; nlinarith
  -- `ln N ≤ 2k`
  have hl : Real.log ((3 : ℝ) ^ k) ≤ 2 * k := by
    rw [Real.log_pow]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    nlinarith
  have hl0 : 0 ≤ Real.log ((3 : ℝ) ^ k) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hk10 : (1 : ℝ) ≤ (k : ℝ) ^ 10 := one_le_pow₀ hk1
  have h4 : 4 * τ * Real.log ((3 : ℝ) ^ k) ≤ 512 * (k : ℝ) ^ 4 := by
    have := mul_le_mul hτ hl hl0 (by positivity)
    nlinarith
  have h5 : 1 + 281306 * τ ^ 2 * μ ≤ (1 + 281306 * 4096 * (k : ℝ) ^ 6) * μ := by
    have : τ ^ 2 ≤ 4096 * (k : ℝ) ^ 6 := by
      have := pow_le_pow_left₀ (by linarith) hτ 2; nlinarith
    nlinarith
  have hk6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hk1
  have h6 : (1 + 281306 * 4096 * (k : ℝ) ^ 6) ≤ 1152229377 * (k : ℝ) ^ 6 := by nlinarith
  have hA : 0 ≤ 4 * τ * Real.log ((3 : ℝ) ^ k) := by positivity
  calc 3 + 4 * τ * Real.log ((3 : ℝ) ^ k) * (1 + 281306 * τ ^ 2 * μ)
      ≤ 3 * μ + 512 * (k : ℝ) ^ 4 * ((1152229377 * (k : ℝ) ^ 6) * μ) := by
        have e1 : 4 * τ * Real.log ((3 : ℝ) ^ k) * (1 + 281306 * τ ^ 2 * μ) ≤
            4 * τ * Real.log ((3 : ℝ) ^ k) * ((1152229377 * (k : ℝ) ^ 6) * μ) :=
          mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_right h6 (by linarith))) hA
        have e2 : 4 * τ * Real.log ((3 : ℝ) ^ k) * ((1152229377 * (k : ℝ) ^ 6) * μ) ≤
            512 * (k : ℝ) ^ 4 * ((1152229377 * (k : ℝ) ^ 6) * μ) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        linarith
    _ = (3 + 512 * 1152229377 * (k : ℝ) ^ 10) * μ := by ring
    _ ≤ 6e11 * (k : ℝ) ^ 10 * μ := by
        have : 3 + 512 * 1152229377 * (k : ℝ) ^ 10 ≤ 6e11 * (k : ℝ) ^ 10 := by norm_num; nlinarith
        nlinarith

end CompleteInstances

#print axioms CompleteInstances.countHyp_V
#print axioms CompleteInstances.thmU
#print axioms CompleteInstances.W3_up
