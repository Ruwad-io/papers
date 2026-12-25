/-
# Article D — `prop:sigma` and `thm:main`(a): the exponent `σ_p`

`V p d = 𝔽_p^d`; `mp p d = m_p(d)`, `tcp p d = tc_p(d)`, `r3 d = r_3(d)`, `Mp p d = M_p(d)`
(`= tc_p(d)` for `p ≠ 3`, `= m_3(d)` for `p = 3`). For `p = 2` the points of the article are the non-zero
vectors; a 3-set with sum `0` never contains `0` when `p = 2`, so working in all of `𝔽_2^d` changes
nothing.
-/
import CompleteInstances.D_Match

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace CompleteInstances

/-! ## Fekete's lemma in the form used -/

/-- Fekete's lemma for a supermultiplicative sequence `1 ≤ M(d) ≤ p^d` (`d ≥ 1`), `M(0) ≤ 1`:
`log_p M(d)/d` converges to its supremum `σ ≤ 1`. -/
theorem fekete_sup (b : ℝ) (hb : 1 < b) (M : ℕ → ℕ) (h0 : M 0 ≤ 1) (h1 : ∀ d, 1 ≤ d → 1 ≤ M d)
    (hup : ∀ d, (M d : ℝ) ≤ b ^ d) (hsup : ∀ a c, 1 ≤ a → 1 ≤ c → M a * M c ≤ M (a + c)) :
    ∃ σ : ℝ, Tendsto (fun d : ℕ => Real.logb b (M d) / d) atTop (𝓝 σ) ∧
      (∀ d, 1 ≤ d → Real.logb b (M d) / d ≤ σ) ∧ σ ≤ 1 := by
  set u : ℕ → ℝ := fun d => -Real.logb b (max 1 (M d : ℝ)) with hu
  have hpos : ∀ d, 0 < max 1 (M d : ℝ) := fun d => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax1 : ∀ d, 1 ≤ d → max 1 (M d : ℝ) = M d := fun d hd =>
    max_eq_right (by exact_mod_cast h1 d hd)
  have hu0 : u 0 = 0 := by
    simp only [hu, max_eq_left (show (M 0 : ℝ) ≤ 1 by exact_mod_cast h0), Real.logb_one, neg_zero]
  have hsub : Subadditive u := by
    intro a c
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [hu0]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [hu0]
    simp only [hu, hmax1 _ ha, hmax1 _ hc, hmax1 _ (by omega : 1 ≤ a + c)]
    have hMa : (0 : ℝ) < M a := by exact_mod_cast h1 a ha
    have hMc : (0 : ℝ) < M c := by exact_mod_cast h1 c hc
    have : Real.logb b (M a) + Real.logb b (M c) ≤ Real.logb b (M (a + c)) := by
      rw [← Real.logb_mul hMa.ne' hMc.ne']
      exact (Real.logb_le_logb hb (mul_pos hMa hMc) (by exact_mod_cast h1 (a + c) (by omega))).2
        (by exact_mod_cast hsup a c ha hc)
    linarith
  have hlow : ∀ d, -1 ≤ u d / d := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [le_div_iff₀ hdpos]
    have : Real.logb b (M d) ≤ d := by
      rw [Real.logb_le_iff_le_rpow hb (by exact_mod_cast h1 d hd)]
      simpa using hup d
    simp only [hu, hmax1 d hd]; linarith
  have hbdd : BddBelow (Set.range fun n => u n / n) := ⟨-1, by rintro _ ⟨d, rfl⟩; exact hlow d⟩
  have ht := hsub.tendsto_lim hbdd
  have heq : ∀ᶠ d : ℕ in atTop, -(u d / d) = Real.logb b (M d) / d := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    simp only [hu, hmax1 d hd]; ring
  have ht' : Tendsto (fun d : ℕ => Real.logb b (M d) / d) atTop (𝓝 (-hsub.lim)) :=
    (ht.neg).congr' heq
  refine ⟨-hsub.lim, ht', fun d hd => ?_, ?_⟩
  · have := hsub.lim_le_div hbdd (by omega : d ≠ 0)
    simp only [hu, hmax1 d hd] at this
    rw [neg_div] at this; linarith
  · refine le_of_tendsto ht' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [div_le_one hdpos, Real.logb_le_iff_le_rpow hb (by exact_mod_cast h1 d hd)]
    simpa using hup d

/-! ## Dimensions -/

/-- `𝔽_p^d`. -/
abbrev V (p d : ℕ) := Fin d → ZMod p

variable (p : ℕ) [hp : Fact p.Prime]

/-- `m_p(d)`. -/
noncomputable def mp (d : ℕ) : ℕ := mG (V p d)
/-- `tc_p(d)`. -/
noncomputable def tcp (d : ℕ) : ℕ := tcG (V p d)
/-- `r_3(d)`. -/
noncomputable def r3 (d : ℕ) : ℕ := rG (V 3 d)
/-- `M_p(d) = tc_p(d)` for `p ≠ 3`, `M_3(d) = m_3(d)`. -/
noncomputable def Mp (d : ℕ) : ℕ := if p = 3 then mp p d else tcp p d

variable {p}

/-- `𝔽_p^{a+b} ≅ 𝔽_p^a × 𝔽_p^b`. -/
def eSplit (a b : ℕ) : V p (a + b) ≃+ V p a × V p b where
  toFun x := (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j))
  invFun y := Fin.append y.1 y.2
  left_inv x := Fin.append_castAdd_natAdd
  right_inv y := by ext i <;> simp
  map_add' x y := rfl

/-- `𝔽_p^{d+2} ≅ 𝔽_p × 𝔽_p × 𝔽_p^d`. -/
def eTwo (d : ℕ) : V p (d + 2) ≃+ ZMod p × ZMod p × V p d where
  toFun x := (x 0, x 1, fun i => x i.succ.succ)
  invFun y := Fin.cons y.1 (Fin.cons y.2.1 y.2.2)
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp
  right_inv y := by ext <;> simp
  map_add' x y := rfl

lemma exp3 (d : ℕ) : ∀ x : V 3 d, x + x + x = 0 := by
  intro x; funext i
  have : ∀ z : ZMod 3, z + z + z = 0 := by decide
  exact this (x i)

lemma card_V (d : ℕ) : Fintype.card (V p d) = p ^ d := by
  simp [ZMod.card]

/-- `lem:prod`(i): `tc_p(a+b) ≥ tc_p(a) tc_p(b)`. -/
theorem tcp_supermul (a b : ℕ) : tcp p a * tcp p b ≤ tcp p (a + b) := by
  unfold tcp; rw [tcG_congr (eSplit (p := p) a b)]; exact tcG_prod

/-- `lem:prod`(ii): `m_3(a+b) ≥ m_3(a) m_3(b)`. -/
theorem m3_supermul (a b : ℕ) : mp 3 a * mp 3 b ≤ mp 3 (a + b) := by
  unfold mp; rw [mG_congr (eSplit (p := 3) a b)]; exact mG_prod (exp3 a) (exp3 b)

/-- `lem:im`(i): `m_p(d) ≤ tc_p(d)`. -/
theorem mp_le_tcp (d : ℕ) : mp p d ≤ tcp p d := mG_le_tcG

/-- `lem:im`(ii): `tc_p(d) ≤ m_p(d+2)` for `p ≠ 3`. -/
theorem tcp_le_mp (hp3 : p ≠ 3) (d : ℕ) : tcp p d ≤ mp p (d + 2) := by
  unfold tcp mp; rw [mG_congr (eTwo d)]
  refine tcG_le_mG_two one_ne_zero ?_
  intro h
  have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 this)

/-- `lem:im`(iii): `2 m_3(d) ≤ r_3(d)` and `r_3(d) ≤ m_3(d+2)`. -/
theorem m3_r3 (d : ℕ) : 2 * mp 3 d ≤ r3 d ∧ r3 d ≤ mp 3 (d + 2) := by
  refine ⟨two_mG_le_rG, ?_⟩
  unfold r3 mp; rw [mG_congr (eTwo d)]; exact rG_le_mG_two (exp3 d)

lemma tcp_le (d : ℕ) : tcp p d ≤ p ^ d := by
  unfold tcp; rw [← card_V]; exact tcG_le_card

lemma mp_le (d : ℕ) : mp p d ≤ p ^ d := by
  unfold mp; rw [← card_V]; have := three_mG_le_card (G := V p d); omega

lemma one_le_tcp (d : ℕ) : 1 ≤ tcp p d := one_le_tcG

lemma one_le_m3 (d : ℕ) (hd : 1 ≤ d) : 1 ≤ mp 3 d := by
  unfold mp
  let c : V 3 d := fun _ => 1
  have hc : ∀ z : ZMod 3, z ≠ 0 → z ≠ -z ∧ z + -z = 0 := by decide
  have h0 : c ⟨0, hd⟩ ≠ 0 := by decide
  refine one_le_mG (ℓ := {0, c, -c}) ⟨0, c, -c, fun e => h0 (congrFun e ⟨0, hd⟩).symm,
    fun e => h0 (by simpa using (congrFun e ⟨0, hd⟩).symm),
    fun e => (hc _ h0).1 (congrFun e ⟨0, hd⟩), rfl, by simp⟩

lemma Mp_le (d : ℕ) : Mp p d ≤ p ^ d := by
  unfold Mp; split_ifs; exacts [mp_le d, tcp_le d]

lemma one_le_Mp (d : ℕ) (hd : 1 ≤ d) : 1 ≤ Mp p d := by
  unfold Mp; split_ifs with h
  · subst h; exact one_le_m3 d hd
  · exact one_le_tcp d

lemma Mp_supermul (a b : ℕ) : Mp p a * Mp p b ≤ Mp p (a + b) := by
  unfold Mp; split_ifs with h
  · subst h; exact m3_supermul a b
  · exact tcp_supermul a b

lemma mp_le_Mp (d : ℕ) : mp p d ≤ Mp p d := by
  unfold Mp; split_ifs; exacts [le_rfl, mp_le_tcp d]

/-! ## Limits -/

lemma tend_shift_up {u : ℕ → ℝ} {σ : ℝ} (hu : Tendsto (fun d : ℕ => u d / d) atTop (𝓝 σ)) :
    Tendsto (fun d : ℕ => u (d + 2) / d) atTop (𝓝 σ) := by
  have h1 : Tendsto (fun d : ℕ => u (d + 2) / ((d + 2 : ℕ) : ℝ)) atTop (𝓝 σ) :=
    (tendsto_add_atTop_iff_nat 2).2 hu
  have h2 : Tendsto (fun d : ℕ => ((d : ℝ) / (d + 2))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (2 : ℝ)).inv₀ one_ne_zero
  have := h1.mul h2
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  push_cast
  field_simp

lemma tend_shift_down {u : ℕ → ℝ} {σ : ℝ} (hu : Tendsto (fun d : ℕ => u (d + 2) / d) atTop (𝓝 σ)) :
    Tendsto (fun d : ℕ => u d / d) atTop (𝓝 σ) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have := hu.mul (tendsto_natCast_div_add_atTop (2 : ℝ))
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  push_cast
  field_simp

/-- If `F(d) ≤ G(d) ≤ F(d+2)` and `log_b F(d)/d → σ`, then `log_b G(d)/d → σ`. -/
lemma squeeze_log {b : ℝ} (hb : 1 < b) {F G : ℕ → ℕ} {σ : ℝ}
    (hF : Tendsto (fun d : ℕ => Real.logb b (F d) / d) atTop (𝓝 σ)) (hF1 : ∀ d, 1 ≤ d → 1 ≤ F d)
    (h1 : ∀ d, F d ≤ G d) (h2 : ∀ d, G d ≤ F (d + 2)) :
    Tendsto (fun d : ℕ => Real.logb b (G d) / d) atTop (𝓝 σ) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hF (tend_shift_up hF) ?_ ?_
  all_goals filter_upwards [eventually_ge_atTop 1] with d hd
  all_goals have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  all_goals have hFd : (0 : ℝ) < F d := by exact_mod_cast hF1 d hd
  · apply div_le_div_of_nonneg_right _ hdpos.le
    exact (Real.logb_le_logb hb hFd (by exact_mod_cast (hF1 d hd).trans (h1 d))).2
      (by exact_mod_cast h1 d)
  · apply div_le_div_of_nonneg_right _ hdpos.le
    exact (Real.logb_le_logb hb (by exact_mod_cast (hF1 d hd).trans (h1 d))
      (by exact_mod_cast hF1 (d + 2) (by omega))).2 (by exact_mod_cast h2 d)

/-- `{0,1}^d` is a cap of `𝔽_3^d`: `r_3(d) ≥ 2^d`. -/
theorem two_pow_le_r3 (d : ℕ) : 2 ^ d ≤ r3 d := by
  let φ : (Fin d → Bool) → V 3 d := fun v i => if v i then 1 else 0
  have hφ : Function.Injective φ := by
    intro v w h; funext i
    have := congrFun h i
    simp only [φ] at this
    cases hv : v i <;> cases hw : w i <;> simp_all
  have key : ∀ a b c : Bool, ((if a then 1 else 0 : ZMod 3) + (if b then 1 else 0) +
      (if c then 1 else 0) = 0) → a = b ∧ b = c := by decide
  have hcap : IsCap (univ.image φ) := by
    intro ℓ hsub hl
    obtain ⟨x, y, z, hxy, -, -, rfl, hs⟩ := hl
    obtain ⟨v, -, hv⟩ := mem_image.1 (hsub (show x ∈ ({x, y, z} : Finset _) by simp))
    obtain ⟨w, -, hw⟩ := mem_image.1 (hsub (show y ∈ ({x, y, z} : Finset _) by simp))
    obtain ⟨u, -, hu⟩ := mem_image.1 (hsub (show z ∈ ({x, y, z} : Finset _) by simp))
    subst hv hw hu
    apply hxy; congr 1; funext i
    exact (key (v i) (w i) (u i) (congrFun hs i)).1
  have := le_rG hcap
  rw [card_image_of_injective _ hφ] at this
  unfold r3; simpa using this

/-! ## `prop:sigma` and `thm:main`(a) -/

variable (p) in
/-- `σ_p := lim_d (1/d) log_p M_p(d)`. -/
noncomputable def sigma : ℝ := limUnder atTop fun d : ℕ => Real.logb p (Mp p d) / d

lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

/-- `prop:sigma`: the limit `σ_p = lim (1/d) log_p M_p(d)` exists and is the supremum of
`(1/d) log_p M_p(d)`, `d ≥ 1`; hence `m_p(d) ≤ M_p(d) ≤ p^{σ_p d}`; moreover
`lim (1/d) log_p m_p(d) = σ_p`, `1/2 ≤ σ_p ≤ 1`, and `σ_3 = lim (1/d) log_3 r_3(d)`. -/
theorem prop_sigma :
    Tendsto (fun d : ℕ => Real.logb p (Mp p d) / d) atTop (𝓝 (sigma p)) ∧
    IsLUB {x | ∃ d, 1 ≤ d ∧ x = Real.logb p (Mp p d) / d} (sigma p) ∧
    (∀ d, 1 ≤ d → (mp p d : ℝ) ≤ Mp p d ∧ (Mp p d : ℝ) ≤ (p : ℝ) ^ (sigma p * d)) ∧
    Tendsto (fun d : ℕ => Real.logb p (mp p d) / d) atTop (𝓝 (sigma p)) ∧
    1 / 2 ≤ sigma p ∧ sigma p ≤ 1 ∧
    (p = 3 → Tendsto (fun d : ℕ => Real.logb 3 (r3 d) / d) atTop (𝓝 (sigma p))) := by
  have hb := one_lt_p (p := p)
  have h00 : Mp p 0 ≤ 1 := by simpa using Mp_le (p := p) 0
  obtain ⟨σ, ht, hle, h1⟩ := fekete_sup (p : ℝ) hb (Mp p) h00 (fun d hd => one_le_Mp d hd)
    (fun d => by exact_mod_cast Mp_le d) (fun a c _ _ => Mp_supermul a c)
  have hσ : sigma p = σ := ht.limUnder_eq
  rw [hσ]
  have hlub : IsLUB {x | ∃ d, 1 ≤ d ∧ x = Real.logb p (Mp p d) / d} σ := by
    refine ⟨fun x ⟨d, hd, hx⟩ => hx ▸ hle d hd, fun B hB => le_of_tendsto ht ?_⟩
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact hB ⟨d, hd, rfl⟩
  -- the limit for `m_p`
  have hm : Tendsto (fun d : ℕ => Real.logb p (mp p d) / d) atTop (𝓝 σ) := by
    by_cases h3 : p = 3
    · refine ht.congr fun d => ?_
      simp [Mp, h3]
    · have htc : Tendsto (fun d : ℕ => Real.logb p (tcp p d) / d) atTop (𝓝 σ) :=
        ht.congr fun d => by simp [Mp, h3]
      apply tend_shift_down (u := fun d => Real.logb p (mp p d))
      exact squeeze_log hb htc (fun d _ => one_le_tcp d) (fun d => tcp_le_mp h3 d)
        (fun d => mp_le_tcp (d + 2))
  -- the limit for `r_3`
  have hr : p = 3 → Tendsto (fun d : ℕ => Real.logb 3 (r3 d) / d) atTop (𝓝 σ) := by
    intro h3
    subst h3
    have hm3 : Tendsto (fun d : ℕ => Real.logb 3 (mp 3 d) / d) atTop (𝓝 σ) := by
      simpa using hm
    exact squeeze_log (by norm_num) hm3 (fun d hd => one_le_m3 d hd)
      (fun d => by have := (m3_r3 d).1; omega) (fun d => (m3_r3 d).2)
  refine ⟨ht, hlub, fun d hd => ⟨by exact_mod_cast mp_le_Mp d, ?_⟩, hm, ?_, h1, hr⟩
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have := hle d hd
    rw [div_le_iff₀ hdpos] at this
    exact (Real.logb_le_iff_le_rpow hb (by exact_mod_cast one_le_Mp d hd)).1 this
  · by_cases h3 : p = 3
    · -- `σ_3 ≥ log_3 2 > 1/2`
      have hlim := hr h3
      have hge : Real.logb 3 2 ≤ σ := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [eventually_ge_atTop 1] with d hd
        have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        rw [le_div_iff₀ hdpos, mul_comm, ← Real.logb_pow]
        exact (Real.logb_le_logb (by norm_num) (by positivity)
          (by exact_mod_cast (Nat.one_le_two_pow).trans (two_pow_le_r3 d))).2
          (by exact_mod_cast two_pow_le_r3 d)
      refine le_trans ?_ hge
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
      rw [show (3 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 3 from (Real.sqrt_eq_rpow 3).symm]
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    · -- `tc_p(2) ≥ p`
      have h2 : p ≤ tcp p 2 := by
        unfold tcp
        rw [tcG_congr (eSplit (p := p) 1 1)]
        have := card_le_tcG_sq (G := V p 1)
        rwa [card_V, pow_one] at this
      have := hle 2 (by norm_num)
      simp only [Mp, h3, ite_false] at this
      refine le_trans ?_ this
      rw [le_div_iff₀ (by norm_num)]
      have : (1 : ℝ) ≤ Real.logb p (tcp p 2) := by
        rw [Real.le_logb_iff_rpow_le hb (by exact_mod_cast (one_le_tcp (p := p) 2))]
        simpa using (show (p : ℝ) ≤ tcp p 2 by exact_mod_cast h2)
      push_cast; linarith

/-- Kleinberg's theorem (`thm:kleinberg`, cited, not proved in Mathlib), in the form of its last
sentence: `tc_2(d) = 2^{bd - o(d)}` with `b = log_2 3 - 2/3`, i.e. `(1/d) log_2 tc_2(d) → b`. -/
def KleinbergHyp : Prop :=
  Tendsto (fun d : ℕ => Real.logb 2 (tcp 2 d) / d) atTop (𝓝 (Real.logb 2 3 - 2 / 3))

/-- `thm:main`(a). The limit `σ_p = lim (1/d) log_p m_p(d)` exists, `m_p(d) ≤ p^{σ_p d}` for `d ≥ 1`,
`σ_p ≥ 1/2`; for `p ≠ 3`, `σ_p = lim (1/d) log_p tc_p(d)`; for `p = 3`, `σ_3 = lim (1/d) log_3 r_3(d)`;
and `σ_2 = b` under Kleinberg's theorem (`KleinbergHyp`, the only admitted input, used only for the
value of `σ_2`). -/
theorem main_a :
    Tendsto (fun d : ℕ => Real.logb p (mp p d) / d) atTop (𝓝 (sigma p)) ∧
    (∀ d, 1 ≤ d → (mp p d : ℝ) ≤ (p : ℝ) ^ (sigma p * d)) ∧ 1 / 2 ≤ sigma p ∧
    (p ≠ 3 → Tendsto (fun d : ℕ => Real.logb p (tcp p d) / d) atTop (𝓝 (sigma p))) ∧
    (p = 3 → Tendsto (fun d : ℕ => Real.logb 3 (r3 d) / d) atTop (𝓝 (sigma p))) ∧
    (p = 2 → KleinbergHyp → sigma p = Real.logb 2 3 - 2 / 3) := by
  obtain ⟨ht, -, hb, hm, hhalf, -, hr⟩ := prop_sigma (p := p)
  have htc : p ≠ 3 → Tendsto (fun d : ℕ => Real.logb p (tcp p d) / d) atTop (𝓝 (sigma p)) :=
    fun h3 => ht.congr fun d => by simp [Mp, h3]
  refine ⟨hm, fun d hd => (hb d hd).1.trans (hb d hd).2, hhalf, htc, hr, ?_⟩
  intro h2 hK
  subst h2
  exact tendsto_nhds_unique (by simpa using htc (by norm_num)) hK

end CompleteInstances

#print axioms CompleteInstances.fekete_sup
#print axioms CompleteInstances.m3_r3
#print axioms CompleteInstances.tcp_le_mp
#print axioms CompleteInstances.prop_sigma
#print axioms CompleteInstances.main_a
