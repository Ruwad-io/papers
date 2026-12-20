/-
# Article D — `thm:E` for the concrete `W₃` (the upper half of `thm:U` proved)

`D_ThmE` proves `thm:E` for any function `W` satisfying `UHyp W c₀ c₁`.  Here `W = W₃` (defined in
`D_ThmU` as the largest refutation width of an unsatisfiable instance on `𝔽₃^k`) and the upper bound
`up` of `UHyp` is proved (`W3_up`, from Algorithm T, `lem:countfin`, `lem:mgrow`; constant
`c₁ = 6·10^{11}`).  The remaining fields of `UHyp` are the lower half of `thm:U` (`LowHyp`): the
lower bound `c₀ m₃(k-7) - 1 < W₃(k)` (from `rem:quant` / `lem:expand` and `lem:pcsim`: polynomial-
calculus degree lower bounds, not formalised) and an unsatisfiable instance on `𝔽₃^3` (computer
search).  `W₃(k) ≥ 3` and `W₃(k)^{1/k} → γ₃` are proved from these.
-/
import CompleteInstances.D_ThmE
import CompleteInstances.D_ThmU

open Filter Topology

namespace CompleteInstances

/-! ## `W₃(k)^{1/k} → γ₃` from the two bounds of `thm:U` -/

lemma tendsto_const_root {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => c ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have := (tendsto_const_nhds (x := c)).rpow h0 (Or.inl hc.ne')
  simpa using this

lemma tendsto_poly_root (D : ℕ) :
    Tendsto (fun k : ℕ => ((k : ℝ) ^ D) ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
  have h := (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow D
  simp only [one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), mul_comm]

lemma m3_shift_root : Tendsto (fun k : ℕ => (mp 3 (k - 7) : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 gamma3) := by
  have h1 : Tendsto (fun k : ℕ => (mp 3 (k - 7) : ℝ) ^ (1 / ((k - 7 : ℕ) : ℝ))) atTop (𝓝 gamma3) :=
    m3_root.comp (tendsto_sub_atTop_nat 7)
  have h2 : Tendsto (fun k : ℕ => ((k - 7 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 1 - 7 * (1 / (k : ℝ))) atTop (𝓝 (1 - 7 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))))
    simp only [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 8] with k hk
    have hk' : (0 : ℝ) < k := by positivity
    rw [Nat.cast_sub (by omega)]; field_simp; push_cast; ring
  have := h1.rpow h2 (Or.inl gamma3_pos.ne')
  rw [Real.rpow_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with k hk
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  have : ((k - 7 : ℕ) : ℝ) ≠ 0 := by rw [Nat.cast_sub (by omega)]; push_cast; intro h
                                     have : (k : ℝ) = 7 := by linarith
                                     have : k = 7 := by exact_mod_cast this
                                     omega
  field_simp

/-- `W₃(k)^{1/k} → γ₃` follows from the two bounds of `thm:U`. -/
theorem W3_lim {c0 : ℝ} (hc0 : 0 < c0) (hlow : ∀ᶠ k in atTop, c0 * (mp 3 (k - 7) : ℝ) - 1 < W3 k) :
    Tendsto (fun k : ℕ => (W3 k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 gamma3) := by
  have hγ := gamma3_pos
  -- upper bound
  have hu : Tendsto (fun k : ℕ => (6e11 * (k : ℝ) ^ 10) ^ (1 / (k : ℝ)) * gamma3) atTop
      (𝓝 gamma3) := by
    have := ((tendsto_const_root (c := 6e11) (by norm_num)).mul (tendsto_poly_root 10)).mul_const
      gamma3
    simp only [one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.mul_rpow (by norm_num) (by positivity)]
  -- lower bound
  have hl : Tendsto (fun k : ℕ => (c0 / 2) ^ (1 / (k : ℝ)) * (mp 3 (k - 7) : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 gamma3) := by
    have := (tendsto_const_root (c := c0 / 2) (by positivity)).mul m3_shift_root
    simpa using this
  -- `c₀ m₃(k-7) ≥ 2` eventually
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (2 / c0) (by norm_num : (1 : ℝ) < 2)
  have hbig : ∀ᶠ k : ℕ in atTop, 2 ≤ c0 * (mp 3 (k - 7) : ℝ) := by
    filter_upwards [eventually_ge_atTop (n0 + 9)] with k hk
    have a : (2 : ℝ) ^ (k - 9) ≤ mp 3 (k - 7) := by
      have h1 := two_pow_le_r3 (k - 9)
      have h2 := (m3_r3 (k - 9)).2
      rw [show k - 9 + 2 = k - 7 by omega] at h2
      exact_mod_cast h1.trans h2
    have b : (2 : ℝ) ^ n0 ≤ 2 ^ (k - 9) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 2 / c0 ≤ mp 3 (k - 7) := by linarith
    rwa [div_le_iff₀ hc0, mul_comm] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hlow, hbig, eventually_ge_atTop 1] with k h1 h2 hk
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hW := W3_up (k := k) hk
    have hm := m3_cube_le k
    have hb : (W3 k : ℝ) ≤ 6e11 * (k : ℝ) ^ 10 * gamma3 ^ k :=
      hW.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    calc (W3 k : ℝ) ^ (1 / (k : ℝ)) ≤ (6e11 * (k : ℝ) ^ 10 * gamma3 ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hb (by positivity)
      _ = (6e11 * (k : ℝ) ^ 10) ^ (1 / (k : ℝ)) * gamma3 := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast gamma3,
            ← Real.rpow_mul hγ.le, mul_one_div_cancel hk0.ne', Real.rpow_one]


/-! ## `W₃(k) ≥ 3` from one unsatisfiable instance on `𝔽₃^3` -/

/-- An unsatisfiable instance of `LS₃` on `𝔽₃^3` exists (the article: computer search, checked on
all `2^{27}` assignments, `dt_test_fekete.py`; admitted as a computational certificate). -/
def Unsat33 : Prop := ∃ Φ : Finset (V 3 3) → V 3 3 → Bool, ¬ ∃ v, LSSat Φ v

/-- Padding by zero coordinates, `𝔽₃^3 → 𝔽₃^k`. -/
def pad {k : ℕ} (h : 3 ≤ k) : V 3 3 →+ V 3 k where
  toFun v i := if hi : i.val < 3 then v ⟨i.val, hi⟩ else 0
  map_zero' := by funext i; simp
  map_add' v w := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp

lemma pad_inj {k : ℕ} (h : 3 ≤ k) : Function.Injective (pad h) := by
  intro v w hvw; funext i
  have := congrFun hvw ⟨i.val, lt_of_lt_of_le i.2 h⟩
  simpa [pad] using this

lemma RDer.axiom_le {α : Type*} [DecidableEq α] {F : Finset (Clause α)} {w : ℕ} {C : Clause α}
    (h : RDer F w C) : ∃ D ∈ F, D.card ≤ w := by
  induction h with
  | ax h1 h2 => exact ⟨_, h1, h2⟩
  | res x b _ _ _ _ _ ih1 _ => exact ih1

/-- Every refutation of an instance contains one of its clauses, so `w(Φ) ≥ 3`. -/
lemma three_le_wid {k : ℕ} (Φ : Finset (V 3 k) → V 3 k → Bool) (hun : ¬ ∃ v, LSSat Φ v) :
    3 ≤ wid (cnf Φ) := by
  classical
  have hun' : ∀ v, ¬ CSat (cnf Φ) v := fun v h => hun ⟨v, (lssat_iff Φ v).2 h⟩
  have hne : {w | RDer (cnf Φ) w ∅}.Nonempty := by
    obtain ⟨C', hC', r⟩ := (complete hun' (fun _ => none)).toRDer
    rw [Finset.subset_empty] at hC'; subst hC'
    rw [restr_none] at r
    exact ⟨_, r⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨D, hD, hDw⟩ := RDer.axiom_le hmem
  obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hD
  rw [card_clauseOf, (mem_linesIn.1 hℓ).2.card_eq] at hDw
  exact hDw

theorem W3_ge3 (hU : Unsat33) {k : ℕ} (hk : 3 ≤ k) : 3 ≤ W3 k := by
  classical
  obtain ⟨Φ0, hΦ0⟩ := hU
  obtain ⟨Φ, hΦ⟩ := lift_unsat (pad hk) (pad_inj hk) Φ0 (fun v hv => hΦ0 ⟨v, hv⟩)
  have hΦ' : ¬ ∃ v, LSSat Φ v := fun ⟨v, hv⟩ => hΦ v hv
  have hbdd : BddAbove {w | ∃ Φ : Finset (V 3 k) → V 3 k → Bool, (¬ ∃ v, LSSat Φ v) ∧
      wid (cnf Φ) = w} := by
    refine ⟨⌊3 + 4 * tauU k * Real.log ((3 : ℝ) ^ k) *
      (1 + 281306 * tauU k ^ 2 * (mp 3 (3 * k) : ℝ) ^ ((1 : ℝ) / 3))⌋₊, ?_⟩
    rintro w ⟨Ψ, hΨ, rfl⟩
    exact Nat.le_floor (thmU (by omega) Ψ hΨ)
  exact (three_le_wid Φ hΦ').trans (le_csSup hbdd ⟨Φ, hΦ', rfl⟩)

/-- The admitted part of `thm:U` (lower bound): `c₀ m₃(k-7) - 1 < W₃(k)` for large `k` (`rem:quant`
with `δ₃ = 7`, `lem:expand`, `lem:pcsim`: polynomial-calculus degree lower bounds, not formalised),
and the computer-found unsatisfiable instance on `𝔽₃^3`. -/
structure LowHyp (c0 : ℝ) : Prop where
  c0pos : 0 < c0
  low : ∀ᶠ k in atTop, c0 * (mp 3 (k - 7) : ℝ) - 1 < W3 k
  unsat33 : Unsat33

/-- `UHyp` for `W₃`: the upper bound, `W₃ ≥ 3` and the limit are proved. -/
theorem uhyp_W3 {c0 : ℝ} (h : LowHyp c0) : UHyp W3 c0 6e11 :=
  ⟨h.c0pos, by norm_num, fun k hk => W3_up (by omega), h.low, fun k hk => W3_ge3 h.unsat33 hk,
    W3_lim h.c0pos h.low⟩

/-- `thm:E` for `W₃`: for `0 ≤ α < 1`, (A) ⇔ (A') ⇔ (M) ⇔ (C) ⇔ (B). -/
theorem thmE_W3 {c0 : ℝ} (h : LowHyp c0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (EA α ↔ EA' α) ∧ (EA α ↔ EM α) ∧ (EM α ↔ EC W3 α) ∧ (EC W3 α ↔ EB W3 α) :=
  thmE (uhyp_W3 h) hα0 hα1

/-- `thm:E`, constant factor, for `W₃` (with the proved constant `c₁ = 6·10^{11}`). -/
theorem thmE_const_W3 {c0 : ℝ} (h : LowHyp c0) {C : ℝ} (hC : 1 ≤ C)
    (hd : ∀ k, 3 ≤ k → (W3 (2 * k) : ℝ) ≤ C * (W3 k : ℝ) ^ 2) (k : ℕ) (hk : 3 ≤ k) :
    gamma3 ^ k / C ≤ W3 k ∧ 2 * gamma3 ^ (3 * k) / (C * 6e11 * (k : ℝ) ^ 10) ^ 3 ≤ r3 (3 * k) :=
  thmE_const (uhyp_W3 h) hC hd k hk

/-- `thm:E`, `C = 1`, for `W₃`, under Tyrrell's bound `γ₃ ≥ 2.218`. -/
theorem thmE_C1_W3 {c0 : ℝ} (h : LowHyp c0) (hT : TyrrellHyp)
    (hd : ∀ k, 3 ≤ k → (W3 (2 * k) : ℝ) ≤ 1 * (W3 k : ℝ) ^ 2) : 11 ≤ W3 3 ∧ 25 ≤ W3 4 :=
  thmE_C1 (uhyp_W3 h) hT hd

end CompleteInstances

#print axioms CompleteInstances.W3_lim
#print axioms CompleteInstances.W3_ge3
#print axioms CompleteInstances.uhyp_W3
#print axioms CompleteInstances.thmE_W3
#print axioms CompleteInstances.thmE_const_W3
#print axioms CompleteInstances.thmE_C1_W3
