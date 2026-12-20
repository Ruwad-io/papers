/-
# Article F — `thm:edge` (edge-ratio bound) and `cor:edgefield`
-/
import KineticRepresentations.F_Defs

open MvPolynomial Finset
open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KineticRepresentations

variable {m n : ℕ}

/-- Derivative of a product whose factors do not vanish. -/
lemma hasDerivAt_prod_div {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) t) (hne : ∀ j ∈ s, f j t ≠ 0) :
    HasDerivAt (fun x => ∏ j ∈ s, f j x) ((∏ j ∈ s, f j t) * ∑ j ∈ s, f' j / f j t) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have hfa := hf a (mem_insert_self a s)
    have ih' := ih (fun j hj => hf j (mem_insert_of_mem hj)) (fun j hj => hne j (mem_insert_of_mem hj))
    have hna := hne a (mem_insert_self a s)
    simp only [prod_insert ha, sum_insert ha]
    convert hfa.mul ih' using 1
    field_simp

/-- A function vanishing at `0` and nonnegative on `(0,1)` has nonnegative derivative at `0`. -/
lemma deriv_nonneg_of_right {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 0)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f t) : 0 ≤ f' := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (hf.hasDerivWithinAt (s := Set.Ioi 0))
  rw [Set.diff_singleton_eq_self (by simp)] at h
  apply ge_of_tendsto h
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [slope_def_field, h0]
  exact div_nonneg (by simpa using hpos t ht) (by simpa using ht.1.le)

/-- `thm:edge` (edge-ratio bound), core form: `W` kinetic, with coefficient vectors in `V` and with
`W(g(x)) = G F(x)` on `P`; these are exactly the consequences of `def:lift` (`k = 0`) used in the proof.

Hypotheses on the vertex: `a ∈ P` is a vertex (`hvert`: the active normals span, i.e. `G_A v = 0 ⇒ v = 0`),
`k` is active, `e` is the edge direction with `G_k e = 1`, `G_i e = 0` for the other active `i`, `u` satisfies
`G_i u = 0` for the active `i ≠ k'` (`k ≠ k'`) and `a + u ∈ P`. `F(a) = c e`, `c > 0`, and `c ρ = G_k DF(a) u`.
Conclusion: `D ≥ |J₋| + ∑_{j ∈ J₋} r_j − ρ`, with `J₋ = {j : G_j e < 0}` and `r_j = G_j u / g_j(a)`. -/
theorem edge_ratio_core (D : PolyData m n) (F : Fin n → MvPolynomial (Fin n) ℝ)
    (W : Fin m → MvPolynomial (Fin m) ℝ)
    (hkin : Kinetic id W) (hcoef : ∀ α, (fun i => (W i).coeff α) ∈ D.V)
    (hpt : ∀ x ∈ D.P, evalV W (D.g x) = D.G *ᵥ evalF F x)
    (Ddeg : ℕ) (hdeg : DegLE W Ddeg)
    (a : Fin n → ℝ) (ha : a ∈ D.P)
    (hvert : ∀ v, (∀ i, D.g a i = 0 → (D.G *ᵥ v) i = 0) → v = 0)
    (k k' : Fin m) (hk : D.g a k = 0) (hkk' : k ≠ k')
    (e u : Fin n → ℝ) (he1 : (D.G *ᵥ e) k = 1)
    (he0 : ∀ i, D.g a i = 0 → i ≠ k → (D.G *ᵥ e) i = 0)
    (hu0 : ∀ i, D.g a i = 0 → i ≠ k' → (D.G *ᵥ u) i = 0) (hau : a + u ∈ D.P)
    (c ρ : ℝ) (hc : 0 < c) (hFa : evalF F a = c • e)
    (hρ : HasDerivAt (fun t : ℝ => (D.G *ᵥ evalF F (a + t • u)) k) (c * ρ) 0) :
    ((univ.filter (fun j => (D.G *ᵥ e) j < 0)).card : ℝ)
      + ∑ j ∈ univ.filter (fun j => (D.G *ᵥ e) j < 0), (D.G *ᵥ u) j / D.g a j - ρ ≤ Ddeg := by
  classical
  set Jm := univ.filter (fun j => (D.G *ᵥ e) j < 0) with hJm
  set Ge := D.G *ᵥ e with hGe
  set Gu := D.G *ᵥ u with hGu
  set ga := D.g a with hga
  set r : Fin m → ℝ := fun j => Gu j / ga j with hr
  set lt : ℝ → Fin m → ℝ := fun t j => ga j + t * Gu j with hlt
  have hga0 : ∀ j, 0 ≤ ga j := ha
  have hglt : ∀ t, D.g (a + t • u) = lt t := fun t => funext fun j => D.g_add_smul a u t j
  have hltk : ∀ t, lt t k = 0 := by
    intro t; simp only [hlt, hga] at hk ⊢; rw [hk, hu0 k hk hkk']; ring
  have hlt_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j, 0 ≤ lt t j := by
    intro t ht j
    have h1 : 0 ≤ D.g (a + u) j := hau j
    have h2 : D.g (a + u) j = ga j + Gu j := by
      have := D.g_add_smul a u 1 j; simpa using this
    have : lt t j = (1 - t) * ga j + t * D.g (a + u) j := by rw [h2]; simp only [hlt]; ring
    rw [this]
    exact add_nonneg (mul_nonneg (by linarith [ht.2]) (hga0 j)) (mul_nonneg ht.1 h1)
  have hr_ge : ∀ j, ga j ≠ 0 → -1 ≤ r j := by
    intro j hj
    have hpos : 0 < ga j := lt_of_le_of_ne (hga0 j) (Ne.symm hj)
    have h1 : 0 ≤ ga j + Gu j := by
      have := hlt_nonneg 1 ⟨zero_le_one, le_rfl⟩ j; simpa [hlt] using this
    simp only [hr]
    rw [le_div_iff₀ hpos]; linarith
  have hJm_inactive : ∀ j ∈ Jm, ga j ≠ 0 := by
    intro j hj h0
    have hlt0 : Ge j < 0 := (mem_filter.mp hj).2
    by_cases hjk : j = k
    · subst hjk; rw [he1] at hlt0; norm_num at hlt0
    · rw [he0 j h0 hjk] at hlt0; exact lt_irrefl _ hlt0
  -- the value identity at `a`
  have hWa : evalV W ga = c • Ge := by
    rw [hga, hpt a ha, hFa, Matrix.mulVec_smul]
  -- "avoid": the monomial does not vanish at `g(a)`
  let avoid : (Fin m →₀ ℕ) → Prop := fun α => ∀ i, ga i = 0 → α i = 0
  -- Claim A: for active `i ≠ k`, coefficients of avoiding monomials vanish
  have claimA : ∀ α, avoid α → ∀ i, ga i = 0 → i ≠ k → (W i).coeff α = 0 := by
    intro α hα i hi hik
    refine coeff_eq_zero_of_eval_nonpos (p := W i) (y := ga) hga0 ?_ ?_ α hα
    · intro β hβ
      by_contra hneg
      exact hkin i β (lt_of_not_ge hneg) (hβ i hi)
    · have := congrFun hWa i
      simp only [evalV, Pi.smul_apply, smul_eq_mul] at this
      rw [this, he0 i hi hik, mul_zero]
  -- Claim B: the coefficient vector of an avoiding monomial is a multiple of `G e`
  have claimB : ∀ α, avoid α → ∀ j, (W j).coeff α = (W k).coeff α * Ge j := by
    intro α hα
    obtain ⟨v, hv⟩ := (D.mem_V_iff _).mp (hcoef α)
    have hw : v - ((D.G *ᵥ v) k) • e = 0 := by
      apply hvert
      intro i hi
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hik : i = k
      · subst hik; rw [← hGe, he1]; ring
      · rw [← hGe, he0 i hi hik, hv]; simp [claimA α hα i hi hik]
    have hv' : v = ((D.G *ᵥ v) k) • e := sub_eq_zero.mp hw
    intro j
    have := congrFun hv j
    rw [hv', Matrix.mulVec_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this, hv]
  -- Claim C
  have claimC : ∀ α, avoid α → 0 < (W k).coeff α → ∀ j ∈ Jm, α j ≠ 0 := by
    intro α hα hpos j hj
    apply hkin j α
    rw [claimB α hα j]
    exact mul_neg_of_pos_of_neg hpos (mem_filter.mp hj).2
  -- The terms
  set T : (Fin m →₀ ℕ) → ℝ → ℝ := fun α t => (W k).coeff α * mon (lt t) α with hT
  have hΦ : ∀ t, eval (lt t) (W k) = ∑ α ∈ (W k).support, T α t := fun t => eval_eq_mon _ _
  have hT0 : ∀ α, T α 0 = (W k).coeff α * mon ga α := by
    intro α; simp only [hT, hlt, zero_mul, add_zero]
  have hdiff : ∀ α, DifferentiableAt ℝ (T α) 0 := by
    intro α
    simp only [hT, mon, hlt]
    fun_prop
  set κ : ℝ := (Jm.card : ℝ) + ∑ j ∈ Jm, r j - Ddeg with hκ
  -- derivative inequality for each term
  have hterm : ∀ α ∈ (W k).support, T α 0 * κ ≤ deriv (T α) 0 := by
    intro α hαS
    by_cases hα : avoid α
    · -- product formula
      have hne : ∀ j ∈ (univ : Finset (Fin m)), (fun t => lt t j ^ α j) 0 ≠ 0 := by
        intro j _
        simp only [hlt, zero_mul, add_zero]
        by_cases hαj : α j = 0
        · rw [hαj]; simp
        · exact pow_ne_zero _ (fun h => hαj (hα j h))
      have hfj : ∀ j ∈ (univ : Finset (Fin m)), HasDerivAt (fun t => lt t j ^ α j)
          ((α j : ℝ) * (lt 0 j) ^ (α j - 1) * Gu j) 0 := by
        intro j _
        have h1 : HasDerivAt (fun t => lt t j) (Gu j) 0 := by
          simp only [hlt]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Gu j)).const_add (ga j)
        exact h1.fun_pow (α j)
      have hprod := hasDerivAt_prod_div univ (fun j t => lt t j ^ α j) _ 0 hfj hne
      have hTd : HasDerivAt (T α) ((W k).coeff α * ((∏ j, lt 0 j ^ α j) *
          ∑ j, (α j : ℝ) * (lt 0 j) ^ (α j - 1) * Gu j / lt 0 j ^ α j)) 0 := by
        simp only [hT, mon]
        exact hprod.const_mul _
      rw [hTd.deriv]
      have hsum_eq : ∑ j, (α j : ℝ) * (lt 0 j) ^ (α j - 1) * Gu j / lt 0 j ^ α j
          = ∑ j, (α j : ℝ) * r j := by
        refine sum_congr rfl fun j _ => ?_
        simp only [hlt, zero_mul, add_zero, hr]
        by_cases hαj : α j = 0
        · rw [hαj]; simp
        · have hgj : ga j ≠ 0 := fun h => hαj (hα j h)
          obtain ⟨p, hp⟩ : ∃ p, α j = p + 1 := ⟨α j - 1, by omega⟩
          rw [hp, Nat.add_sub_cancel, pow_succ]
          field_simp
      rw [hsum_eq]
      have hT0' : T α 0 = (W k).coeff α * ∏ j, lt 0 j ^ α j := by simp only [hT, mon]
      rw [hT0']
      have hcnn : 0 ≤ (W k).coeff α := by
        by_contra hneg; exact hkin k α (lt_of_not_ge hneg) (hα k hk)
      have hmon : 0 ≤ ∏ j, lt 0 j ^ α j :=
        prod_nonneg fun j _ => pow_nonneg (hlt_nonneg 0 ⟨le_rfl, zero_le_one⟩ j) _
      rcases hcnn.lt_or_eq with hcpos | hczero
      · -- the main inequality `∑ α_j r_j ≥ κ`
        have hC := claimC α hα hcpos
        have hdegα : ∑ j, (α j : ℝ) ≤ Ddeg := by
          have h1 := le_totalDegree hαS
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
          exact_mod_cast h1.trans (hdeg k)
        have hineq : κ ≤ ∑ j, (α j : ℝ) * r j := by
          have hsplit : ∑ j, (α j : ℝ) * r j =
              ∑ j, ((α j : ℝ) - if j ∈ Jm then 1 else 0) * r j + ∑ j ∈ Jm, r j := by
            have hJsum : ∑ j ∈ Jm, r j = ∑ j, (if j ∈ Jm then (1 : ℝ) else 0) * r j := by
              simp [ite_mul, Finset.sum_ite_mem]
            rw [hJsum, ← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; ring
          have hcard : (Jm.card : ℝ) = ∑ j, (if j ∈ Jm then (1 : ℝ) else 0) := by
            rw [sum_boole]; simp [hJm]
          have hle : ∀ j, -((α j : ℝ) - if j ∈ Jm then 1 else 0) ≤
              ((α j : ℝ) - if j ∈ Jm then 1 else 0) * r j := by
            intro j
            by_cases hαj : α j = 0
            · have hj : j ∉ Jm := fun hj => hC j hj hαj
              simp [hαj, hj]
            · have hgj : ga j ≠ 0 := fun h => hαj (hα j h)
              have hr1 := hr_ge j hgj
              have h1 : (1 : ℝ) ≤ α j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hαj
              have hnn : 0 ≤ (α j : ℝ) - if j ∈ Jm then 1 else 0 := by split_ifs <;> linarith
              nlinarith
          have := sum_le_sum fun j (_ : j ∈ univ) => hle j
          rw [sum_neg_distrib, sum_sub_distrib, ← hcard] at this
          rw [hsplit, hκ]
          linarith
        nlinarith [mul_nonneg hcpos.le hmon, mul_le_mul_of_nonneg_left hineq (mul_nonneg hcpos.le hmon)]
      · rw [← hczero]; simp
    · -- the term vanishes at `a` and is nonnegative on the segment
      simp only [avoid, not_forall] at hα
      obtain ⟨i, hi, hαi⟩ := hα
      have hT00 : T α 0 = 0 := by
        rw [hT0, mon_eq_zero hi hαi, mul_zero]
      rw [hT00, zero_mul]
      apply deriv_nonneg_of_right (hdiff α).hasDerivAt hT00
      intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      by_cases hαk : α k = 0
      · have hcnn : 0 ≤ (W k).coeff α := by
          by_contra hneg; exact hkin k α (lt_of_not_ge hneg) hαk
        exact mul_nonneg hcnn (mon_nonneg (hlt_nonneg t htI) α)
      · simp only [hT]; rw [mon_eq_zero (hltk t) hαk, mul_zero]
  -- derivative of the sum
  have hsumd : HasDerivAt (fun t => ∑ α ∈ (W k).support, T α t)
      (∑ α ∈ (W k).support, deriv (T α) 0) 0 :=
    HasDerivAt.fun_sum fun α _ => (hdiff α).hasDerivAt
  -- identification with `c ρ`
  have hEq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (D.G *ᵥ evalF F (a + t • u)) k = ∑ α ∈ (W k).support, T α t := by
    intro t ht
    have hP : a + t • u ∈ D.P := by
      intro j; rw [hglt t]; exact hlt_nonneg t ht j
    have := congrFun (hpt _ hP) k
    rw [← this, ← hΦ t]
    simp [evalV, hglt t]
  have hcρ : c * ρ = ∑ α ∈ (W k).support, deriv (T α) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ => (D.G *ᵥ evalF F (a + t • u)) k)
        (∑ α ∈ (W k).support, deriv (T α) 0) (Set.Icc 0 1) 0 :=
      hsumd.hasDerivWithinAt.congr hEq (hEq 0 ⟨le_rfl, zero_le_one⟩)
    exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hρ.hasDerivWithinAt h1
  have hΦ0 : ∑ α ∈ (W k).support, T α 0 = c := by
    rw [← hΦ 0]
    have : lt 0 = ga := funext fun j => by simp [hlt]
    rw [this]
    have := congrFun hWa k
    simp only [evalV, Pi.smul_apply, smul_eq_mul] at this
    rw [this, he1, mul_one]
  have hfinal : c * κ ≤ c * ρ := by
    rw [hcρ, ← hΦ0, sum_mul]
    exact sum_le_sum hterm
  have : κ ≤ ρ := le_of_mul_le_mul_left hfinal hc
  rw [hκ] at this
  simp only [hr] at this
  linarith

/-- `thm:edge` (edge-ratio bound), for a conservative kinetic lift without auxiliary species of degree `≤ Ddeg`.
Paper: `D ≥ |J₋| + ∑_{j∈J₋} r_j − ρ`; each `1 + r_j ≥ 0`; if `G_j u > 0` for some `j ∈ J₋`, `D ≥ 1 + 1/τ_j − ρ`
with `τ_j = g_j(a)/G_j u`. The vertex hypotheses are as in `edge_ratio_core` (they follow from "`a` is a vertex
with exactly `n` active facets, `e`, `u` edge directions, `a + u` the other end of the `u`-edge"). -/
theorem edge_ratio (D : PolyData m n) (F : Fin n → MvPolynomial (Fin n) ℝ)
    (W : Fin m → MvPolynomial (Fin m) ℝ) (hW : IsLift0 D F W)
    (Ddeg : ℕ) (hdeg : DegLE W Ddeg)
    (a : Fin n → ℝ) (ha : a ∈ D.P)
    (hvert : ∀ v, (∀ i, D.g a i = 0 → (D.G *ᵥ v) i = 0) → v = 0)
    (k k' : Fin m) (hk : D.g a k = 0) (hkk' : k ≠ k')
    (e u : Fin n → ℝ) (he1 : (D.G *ᵥ e) k = 1)
    (he0 : ∀ i, D.g a i = 0 → i ≠ k → (D.G *ᵥ e) i = 0)
    (hu0 : ∀ i, D.g a i = 0 → i ≠ k' → (D.G *ᵥ u) i = 0) (hau : a + u ∈ D.P)
    (c ρ : ℝ) (hc : 0 < c) (hFa : evalF F a = c • e)
    (hρ : HasDerivAt (fun t : ℝ => (D.G *ᵥ evalF F (a + t • u)) k) (c * ρ) 0) :
    ((univ.filter (fun j => (D.G *ᵥ e) j < 0)).card : ℝ)
      + ∑ j ∈ univ.filter (fun j => (D.G *ᵥ e) j < 0), (D.G *ᵥ u) j / D.g a j - ρ ≤ Ddeg ∧
    (∀ j ∈ univ.filter (fun j => (D.G *ᵥ e) j < 0), 0 ≤ 1 + (D.G *ᵥ u) j / D.g a j) ∧
    (∀ j ∈ univ.filter (fun j => (D.G *ᵥ e) j < 0), 0 < (D.G *ᵥ u) j →
      1 + 1 / (D.g a j / (D.G *ᵥ u) j) - ρ ≤ Ddeg) := by
  classical
  have hmain := edge_ratio_core D F W hW.kin (coeff_mem_of_forall D.V W hW.cons) hW.pointwise Ddeg hdeg
    a ha hvert k k' hk hkk' e u he1 he0 hu0 hau c ρ hc hFa hρ
  set Jm := univ.filter (fun j => (D.G *ᵥ e) j < 0)
  have hinact : ∀ j ∈ Jm, 0 < D.g a j := by
    intro j hj
    rcases (ha j).lt_or_eq with h | h
    · exact h
    · exfalso
      have hlt0 : (D.G *ᵥ e) j < 0 := (mem_filter.mp hj).2
      by_cases hjk : j = k
      · subst hjk; rw [he1] at hlt0; norm_num at hlt0
      · rw [he0 j h.symm hjk] at hlt0; exact lt_irrefl _ hlt0
  have hnn : ∀ j ∈ Jm, 0 ≤ 1 + (D.G *ᵥ u) j / D.g a j := by
    intro j hj
    have hpos := hinact j hj
    have h1 : 0 ≤ D.g a j + (D.G *ᵥ u) j := by
      have := hau j; rw [show a + u = a + (1 : ℝ) • u by simp, D.g_add_smul] at this; simpa using this
    have : 0 ≤ (D.g a j + (D.G *ᵥ u) j) / D.g a j := div_nonneg h1 hpos.le
    rw [add_div, div_self hpos.ne'] at this
    exact this
  refine ⟨hmain, hnn, ?_⟩
  intro j hj hGu
  have hsum : (Jm.card : ℝ) + ∑ i ∈ Jm, (D.G *ᵥ u) i / D.g a i = ∑ i ∈ Jm, (1 + (D.G *ᵥ u) i / D.g a i) := by
    rw [sum_add_distrib]; simp
  have hsingle : 1 + (D.G *ᵥ u) j / D.g a j ≤ ∑ i ∈ Jm, (1 + (D.G *ᵥ u) i / D.g a i) :=
    single_le_sum hnn hj
  rw [one_div_div]
  linarith

/-- The edge field `F(x) = a' − x`. -/
noncomputable def edgeField (a' : Fin n → ℝ) : Fin n → MvPolynomial (Fin n) ℝ := fun i => C (a' i) - X i

lemma evalF_edgeField (a' x : Fin n → ℝ) : evalF (edgeField a') x = a' - x := by
  ext i; simp [evalF, edgeField]

/-- `cor:edgefield`. Let `a' = a + c e` (`c > 0`) be the other end of the `e`-edge, `a' ∈ P`. The edge field
`F(x) = a' − x` passes the local test, and every conservative kinetic lift of it without auxiliary species has
degree `≥ |J₋| + ∑_{j∈J₋} r_j`, hence `≥ 1 + 1/τ_j` for every `j ∈ J₋` with `G_j u > 0`. -/
theorem edge_field_bound (D : PolyData m n)
    (a : Fin n → ℝ) (ha : a ∈ D.P)
    (hvert : ∀ v, (∀ i, D.g a i = 0 → (D.G *ᵥ v) i = 0) → v = 0)
    (k k' : Fin m) (hk : D.g a k = 0) (hkk' : k ≠ k')
    (e u : Fin n → ℝ) (he1 : (D.G *ᵥ e) k = 1)
    (he0 : ∀ i, D.g a i = 0 → i ≠ k → (D.G *ᵥ e) i = 0)
    (hu0 : ∀ i, D.g a i = 0 → i ≠ k' → (D.G *ᵥ u) i = 0) (hau : a + u ∈ D.P)
    (c : ℝ) (hc : 0 < c) (ha' : a + c • e ∈ D.P) :
    LocalTest D (edgeField (a + c • e)) ∧
    ∀ (W : Fin m → MvPolynomial (Fin m) ℝ) (Ddeg : ℕ), IsLift0 D (edgeField (a + c • e)) W →
      DegLE W Ddeg →
      ((univ.filter (fun j => (D.G *ᵥ e) j < 0)).card : ℝ)
        + ∑ j ∈ univ.filter (fun j => (D.G *ᵥ e) j < 0), (D.G *ᵥ u) j / D.g a j ≤ Ddeg ∧
      (∀ j ∈ univ.filter (fun j => (D.G *ᵥ e) j < 0), 0 < (D.G *ᵥ u) j →
        1 + 1 / (D.g a j / (D.G *ᵥ u) j) ≤ Ddeg) := by
  classical
  set a' := a + c • e with ha'def
  constructor
  · intro i
    refine ⟨C (D.g a' i), NonnegCoeffs.C (ha' i), ?_, ?_⟩
    · intro α hα
      have : α = 0 := by
        by_contra h0
        rw [mem_support_iff, coeff_C, if_neg h0] at hα
        exact hα rfl
      simp [this]
    · intro x hx
      rw [evalF_edgeField, eval_C, Matrix.mulVec_sub, Pi.sub_apply]
      have h1 := D.g_apply a' i
      have h2 := D.g_apply x i
      linarith
  · intro W Ddeg hW hdeg
    have hFa : evalF (edgeField a') a = c • e := by
      rw [evalF_edgeField, ha'def]; simp
    have hρ : HasDerivAt (fun t : ℝ => (D.G *ᵥ evalF (edgeField a') (a + t • u)) k) (c * 0) 0 := by
      have hfun : (fun t : ℝ => (D.G *ᵥ evalF (edgeField a') (a + t • u)) k)
          = fun t => (D.G *ᵥ (c • e)) k - t * (D.G *ᵥ u) k := by
        funext t
        rw [evalF_edgeField, ha'def]
        simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfun, hu0 k hk hkk', mul_zero]
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (0 : ℝ) |>.const_sub ((D.G *ᵥ (c • e)) k)
    obtain ⟨h1, -, h3⟩ := edge_ratio D (edgeField a') W hW Ddeg hdeg a ha hvert k k' hk hkk' e u he1 he0 hu0
      hau c 0 hc hFa hρ
    refine ⟨by linarith, fun j hj hGu => by linarith [h3 j hj hGu]⟩

end KineticRepresentations

#print axioms KineticRepresentations.edge_ratio
#print axioms KineticRepresentations.edge_field_bound
