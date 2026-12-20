/-
# Article F — circuits; necessity in `thm:noaux` and `thm:auxnec`
-/
import KineticRepresentations.F_Defs

open MvPolynomial Finset
open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KineticRepresentations

variable {m n : ℕ}

/-- A circuit: a minimal linearly dependent set of rows of `G`. -/
def IsCircuit (D : PolyData m n) (L : Finset (Fin m)) : Prop :=
  ¬ LinearIndepOn ℝ (fun i => D.G i) (L : Set (Fin m)) ∧
    ∀ k ∈ L, LinearIndepOn ℝ (fun i => D.G i) ((L.erase k : Finset (Fin m)) : Set (Fin m))

/-- The affine facet arrangement is simple: at every point of `ℝⁿ` the normals of the hyperplanes through it are
linearly independent. -/
def SimpleArrangement (D : PolyData m n) : Prop :=
  ∀ x, LinearIndepOn ℝ (fun i => D.G i) {i | D.g x i = 0}

/-- `P` is simple: at every point of `P` the active normals are linearly independent. -/
def SimplePolytope (D : PolyData m n) : Prop :=
  ∀ x ∈ D.P, LinearIndepOn ℝ (fun i => D.G i) {i | D.g x i = 0}

lemma IsCircuit.mem_span {D : PolyData m n} {L : Finset (Fin m)} (h : IsCircuit D L) {k : Fin m} (hk : k ∈ L) :
    D.G k ∈ Submodule.span ℝ ((fun i => D.G i) '' ((L.erase k : Finset (Fin m)) : Set (Fin m))) := by
  by_contra hns
  apply h.1
  have hins : (L : Set (Fin m)) = insert k ((L.erase k : Finset (Fin m)) : Set (Fin m)) := by
    rw [coe_erase, Set.insert_diff_singleton, Set.insert_eq_of_mem (mem_coe.mpr hk)]
  rw [hins, linearIndepOn_insert (by simp)]
  exact ⟨h.2 k hk, hns⟩

lemma IsCircuit.nonempty {D : PolyData m n} {L : Finset (Fin m)} (h : IsCircuit D L) : L.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact h.1 (by simp)

/-- A dependent finite set of rows contains a circuit. -/
lemma exists_circuit_subset (D : PolyData m n) (S : Finset (Fin m))
    (hS : ¬ LinearIndepOn ℝ (fun i => D.G i) (S : Set (Fin m))) :
    ∃ L ⊆ S, IsCircuit D L := by
  classical
  let F : Finset (Finset (Fin m)) :=
    S.powerset.filter (fun T => ¬ LinearIndepOn ℝ (fun i => D.G i) (T : Set (Fin m)))
  have hne : F.Nonempty := ⟨S, by simp [F, hS]⟩
  obtain ⟨T, hT⟩ := Finset.exists_minimal hne
  have hTF := hT.prop
  simp only [F, mem_filter, mem_powerset] at hTF
  refine ⟨T, hTF.1, hTF.2, fun k hk => ?_⟩
  by_contra hli
  have : T.erase k ∈ F := by
    simp only [F, mem_filter, mem_powerset]
    exact ⟨(erase_subset k T).trans hTF.1, hli⟩
  have hle := hT.2 this (erase_subset k T)
  exact (notMem_erase k T) (hle hk)

/-- The two formulations of `thm:noaux`: no circuit has a common zero iff the arrangement is simple. -/
theorem simpleArrangement_iff (D : PolyData m n) :
    SimpleArrangement D ↔ ∀ L, IsCircuit D L → ¬ ∃ x, ∀ i ∈ L, D.g x i = 0 := by
  classical
  constructor
  · rintro hS L hL ⟨x, hx⟩
    exact hL.1 ((hS x).mono fun i hi => hx i hi)
  · intro h x
    by_contra hdep
    set S := univ.filter (fun i => D.g x i = 0)
    have hS : ¬ LinearIndepOn ℝ (fun i => D.G i) (S : Set (Fin m)) := by
      convert hdep using 2; ext i; simp [S]
    obtain ⟨L, hLS, hL⟩ := exists_circuit_subset D S hS
    exact h L hL ⟨x, fun i hi => (mem_filter.mp (hLS hi)).2⟩

/-- `P` not simple gives a circuit of active facets at a point of `P`. -/
theorem exists_circuit_of_not_simple (D : PolyData m n) (h : ¬ SimplePolytope D) :
    ∃ x ∈ D.P, ∃ L, IsCircuit D L ∧ ∀ i ∈ L, D.g x i = 0 := by
  classical
  simp only [SimplePolytope, not_forall] at h
  obtain ⟨x, hx, hdep⟩ := h
  set S := univ.filter (fun i => D.g x i = 0)
  have hS : ¬ LinearIndepOn ℝ (fun i => D.G i) (S : Set (Fin m)) := by
    convert hdep using 2; ext i; simp [S]
  obtain ⟨L, hLS, hL⟩ := exists_circuit_subset D S hS
  exact ⟨x, hx, L, hL, fun i hi => (mem_filter.mp (hLS hi)).2⟩

/-- If a row is in the span of others which all annihilate `v`, it annihilates `v`. -/
lemma mulVec_eq_zero_of_span (D : PolyData m n) {S : Set (Fin m)} {k : Fin m} {v : Fin n → ℝ}
    (hk : D.G k ∈ Submodule.span ℝ ((fun i => D.G i) '' S)) (hS : ∀ j ∈ S, (D.G *ᵥ v) j = 0) :
    (D.G *ᵥ v) k = 0 := by
  have key : ∀ w ∈ Submodule.span ℝ ((fun i => D.G i) '' S), w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      simpa [Matrix.mulVec] using hS j hj
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  simpa [Matrix.mulVec] using key _ hk

/-- Core of the necessity proofs: if every coefficient of `W_j` at a monomial without `y_j` vanishes (`eq:zero`),
then a monomial with a nonzero coefficient in some `W_i`, `i ∈ L`, contains two distinct factors from `L`. -/
theorem two_factors {σ : Type*} (D : PolyData m n) (f : Fin m → σ) (W : Fin m → MvPolynomial σ ℝ)
    (hcoef : ∀ α, (fun i => (W i).coeff α) ∈ D.V) {L : Finset (Fin m)} (hL : IsCircuit D L)
    (hzero : ∀ j α, α (f j) = 0 → (W j).coeff α = 0) :
    ∀ α, ∀ i ∈ L, (W i).coeff α ≠ 0 → ∃ j₁ ∈ L, ∃ j₂ ∈ L, j₁ ≠ j₂ ∧ α (f j₁) ≠ 0 ∧ α (f j₂) ≠ 0 := by
  classical
  intro α i hi hc
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨v, hv⟩ := (D.mem_V_iff _).mp (hcoef α)
  have hall : ∀ j ∈ L, (D.G *ᵥ v) j = 0 := by
    by_cases hk : ∃ k ∈ L, α (f k) ≠ 0
    · obtain ⟨k, hkL, hαk⟩ := hk
      have hothers : ∀ j ∈ L, j ≠ k → (D.G *ᵥ v) j = 0 := by
        intro j hj hjk
        have : α (f j) = 0 := by
          by_contra hαj
          exact hno j hj k hkL hjk hαj hαk
        rw [hv]; exact hzero j α this
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        apply mulVec_eq_zero_of_span D (hL.mem_span hkL)
        intro l hl
        simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hl
        exact hothers l hl.1 hl.2
      · exact hothers j hj hjk
    · simp only [not_exists, not_and, not_not] at hk
      intro j hj
      rw [hv]; exact hzero j α (hk j hj)
  exact hc (by rw [← congrFun hv i]; exact hall i hi)

/-! ## The obstruction field `F(x) = (x − x₀) Π(x)` -/

/-- The slack `g_j` as a polynomial in `x`. -/
noncomputable def gpoly (D : PolyData m n) (j : Fin m) : MvPolynomial (Fin n) ℝ :=
  C (D.b j) + ∑ l, C (D.G j l) * X l

lemma eval_gpoly (D : PolyData m n) (j : Fin m) (x : Fin n → ℝ) : eval x (gpoly D j) = D.g x j := by
  simp [gpoly, PolyData.g, Matrix.mulVec, dotProduct, map_sum]

/-- `Π(x) = ∏_{j : g_j(x₀) ≠ 0} g_j(x)` and `F(x) = (x − x₀) Π(x)`. -/
noncomputable def obsF (D : PolyData m n) (x₀ : Fin n → ℝ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun l => (X l - C (x₀ l)) * ∏ j ∈ univ.filter (fun j => D.g x₀ j ≠ 0), gpoly D j

noncomputable def obsPi (D : PolyData m n) (x₀ x : Fin n → ℝ) : ℝ :=
  ∏ j ∈ univ.filter (fun j => D.g x₀ j ≠ 0), D.g x j

lemma G_obsF (D : PolyData m n) (x₀ x : Fin n → ℝ) (i : Fin m) :
    (D.G *ᵥ evalF (obsF D x₀) x) i = (D.g x i - D.g x₀ i) * obsPi D x₀ x := by
  have : evalF (obsF D x₀) x = obsPi D x₀ x • (x - x₀) := by
    ext l
    simp [evalF, obsF, obsPi, map_prod, eval_gpoly, mul_comm]
  rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, D.g_sub, mul_comm]

/-- `F = (x − x₀) Π` passes the local test (with `p_i = 0`): every facet trace vanishes. -/
theorem obsF_localTest (D : PolyData m n) (x₀ : Fin n → ℝ) :
    LocalTest D (obsF D x₀) ∧ ∀ x i, D.g x i = 0 → (D.G *ᵥ evalF (obsF D x₀) x) i = 0 := by
  classical
  have key : ∀ x i, D.g x i = 0 → (D.G *ᵥ evalF (obsF D x₀) x) i = 0 := by
    intro x i hx
    rw [G_obsF]
    by_cases h0 : D.g x₀ i = 0
    · rw [hx, h0]; ring
    · have : obsPi D x₀ x = 0 := prod_eq_zero (mem_filter.mpr ⟨mem_univ i, h0⟩) hx
      rw [this, mul_zero]
  refine ⟨fun i => ⟨0, NonnegCoeffs.zero, by simp, fun x hx => by rw [key x i hx]; simp⟩, key⟩

/-! ## Necessity in `thm:noaux` -/

/-- `eq:zero` for lifts without auxiliary species: if every facet trace of `G F` vanishes, then
`G_i v_α = 0` whenever `α_i = 0`. Uses a relative interior point of each facet. -/
theorem eq_zero_noaux (D : PolyData m n) (hfacet : ∀ i, ∃ x, D.g x i = 0 ∧ ∀ j ≠ i, 0 < D.g x j)
    (F : Fin n → MvPolynomial (Fin n) ℝ) (W : Fin m → MvPolynomial (Fin m) ℝ) (hkin : Kinetic id W)
    (hpt : ∀ x ∈ D.P, evalV W (D.g x) = D.G *ᵥ evalF F x)
    (htrace : ∀ x i, D.g x i = 0 → (D.G *ᵥ evalF F x) i = 0) :
    ∀ j α, α j = 0 → (W j).coeff α = 0 := by
  intro j α hα
  obtain ⟨x, hxj, hxo⟩ := hfacet j
  have hy : ∀ s, 0 ≤ D.g x s := fun s => by
    by_cases h : s = j
    · rw [h, hxj]
    · exact (hxo s h).le
  refine coeff_eq_zero_of_eval_nonpos hy ?_ ?_ α ?_
  · intro β hβ
    by_contra hneg
    exact hkin j β (lt_of_not_ge hneg) (hβ j hxj)
  · have := congrFun (hpt x hy) j
    simp only [evalV] at this
    rw [this, htrace x j hxj]
  · intro s hs
    by_cases h : s = j
    · rw [h]; exact hα
    · exact absurd hs (hxo s h).ne'

lemma coeff_one_eq_zero_of_dvd {Q : Polynomial ℝ} (h : Polynomial.X * Polynomial.X ∣ Q) : Q.coeff 1 = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [← pow_two, Polynomial.coeff_X_pow_mul']; simp

/-- `thm:noaux`, necessity. Standing assumptions of §2 used: every facet has a relative interior point
(`hfacet`) and `P` has an interior point (`hint`). If a circuit `L` of rows of `G` has a common zero `x₀` of the
`g_i` (`i ∈ L`) anywhere in `ℝⁿ`, the field `F = (x − x₀) Π(x)` passes the local test but has no conservative
kinetic lift without auxiliary species. -/
theorem noaux_necessity (D : PolyData m n) (hfacet : ∀ i, ∃ x, D.g x i = 0 ∧ ∀ j ≠ i, 0 < D.g x j)
    (hint : ∃ c, ∀ j, 0 < D.g c j) {L : Finset (Fin m)} (hL : IsCircuit D L) (x₀ : Fin n → ℝ)
    (hx₀ : ∀ i ∈ L, D.g x₀ i = 0) :
    LocalTest D (obsF D x₀) ∧ ∀ W, ¬ IsLift0 D (obsF D x₀) W := by
  classical
  obtain ⟨hLT, htrace⟩ := obsF_localTest D x₀
  refine ⟨hLT, fun W hW => ?_⟩
  have hpt := hW.pointwise
  have hzero := eq_zero_noaux D hfacet _ W hW.kin hpt htrace
  have h2 := two_factors D id W (coeff_mem_of_forall D.V W hW.cons) hL hzero
  obtain ⟨i, hi⟩ := hL.nonempty
  obtain ⟨c, hc⟩ := hint
  set a : Fin m → ℝ := fun j => D.g x₀ j with ha
  set d : Fin m → ℝ := fun j => D.g c j - D.g x₀ j with hd
  set xs : ℝ → Fin n → ℝ := fun s => x₀ + s • (c - x₀) with hxs
  have hgxs : ∀ s j, D.g (xs s) j = a j + s * d j := by
    intro s j
    simp only [hxs, ha, hd]
    rw [D.g_add_smul, ← D.g_sub]
  set lin : Fin m → Polynomial ℝ := fun j => Polynomial.C (a j) + Polynomial.C (d j) * Polynomial.X with hlin
  have heval_lin : ∀ s j, (lin j).eval s = a j + s * d j := by
    intro s j
    simp only [hlin, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]; ring
  set J0 := univ.filter (fun j => D.g x₀ j ≠ 0) with hJ0
  set LHS : Polynomial ℝ := ∑ α ∈ (W i).support, Polynomial.C ((W i).coeff α) * ∏ j, (lin j) ^ (α j) with hLHS
  set RHS : Polynomial ℝ := Polynomial.X * Polynomial.C (d i) * ∏ j ∈ J0, lin j with hRHS
  have hevL : ∀ s, LHS.eval s = eval (D.g (xs s)) (W i) := by
    intro s
    rw [eval_eq_mon, hLHS, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun α _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow, mon,
      heval_lin, hgxs]
  have hevR : ∀ s, RHS.eval s = (D.G *ᵥ evalF (obsF D x₀) (xs s)) i := by
    intro s
    rw [G_obsF, hRHS, hgxs]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, heval_lin,
      obsPi, hgxs, ← hJ0, hx₀ i hi]
    simp only [ha, hx₀ i hi]; ring
  -- equality on a neighbourhood of `s = 1`
  have hev : ∀ᶠ s in nhds (1 : ℝ), ∀ j, 0 < a j + s * d j := by
    rw [Filter.eventually_all]
    intro j
    have hcont : Continuous fun s : ℝ => a j + s * d j := by fun_prop
    apply (hcont.tendsto 1).eventually_const_lt
    simp only [ha, hd, one_mul, add_sub_cancel]
    exact hc j
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hinf : {s : ℝ | LHS.eval s = RHS.eval s}.Infinite := by
    apply Set.Infinite.mono _ (Set.Ioo_infinite (show 1 - ε < 1 + ε by linarith))
    intro s hs
    have hpos := hball (show dist s 1 < ε by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    have hP : xs s ∈ D.P := fun j => by rw [hgxs]; exact (hpos j).le
    simp only [Set.mem_setOf_eq, hevL, hevR]
    exact congrFun (hpt _ hP) i
  have hEq := Polynomial.eq_of_infinite_eval_eq LHS RHS hinf
  -- compare the coefficients of `s`
  have hR1 : RHS.coeff 1 ≠ 0 := by
    rw [hRHS, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, heval_lin, zero_mul, add_zero]
    apply mul_ne_zero
    · simp only [hd, hx₀ i hi, sub_zero]; exact (hc i).ne'
    · exact prod_ne_zero_iff.mpr fun j hj => (mem_filter.mp hj).2
  have hL1 : LHS.coeff 1 = 0 := by
    rw [hLHS, Polynomial.finsetSum_coeff]
    refine sum_eq_zero fun α hα => ?_
    rw [Polynomial.coeff_C_mul]
    obtain ⟨j₁, hj₁, j₂, hj₂, hne, hα₁, hα₂⟩ := h2 α i hi (mem_support_iff.mp hα)
    have hX : ∀ j ∈ L, ∀ e, e ≠ 0 → Polynomial.X ∣ (lin j) ^ e := by
      intro j hj e he
      have : lin j = Polynomial.C (d j) * Polynomial.X := by
        simp only [hlin, ha, hx₀ j hj, map_zero, zero_add]
      rw [this]
      exact dvd_pow (dvd_mul_left _ _) he
    have hsplit : ∏ j, (lin j) ^ (α j) =
        (lin j₁) ^ (α j₁) * ((lin j₂) ^ (α j₂) * ∏ j ∈ (univ.erase j₁).erase j₂, (lin j) ^ (α j)) := by
      rw [mul_prod_erase (univ.erase j₁) (fun j => lin j ^ α j) (mem_erase.mpr ⟨Ne.symm hne, mem_univ j₂⟩),
        mul_prod_erase univ (fun j => lin j ^ α j) (mem_univ j₁)]
    rw [coeff_one_eq_zero_of_dvd, mul_zero]
    rw [hsplit]
    exact mul_dvd_mul (hX j₁ hj₁ _ hα₁) (dvd_mul_of_dvd_left (hX j₂ hj₂ _ hα₂) _)
  exact hR1 (hEq ▸ hL1)

/-! ## `thm:auxnec` -/

section MonBounds
variable {σ : Type*} [Fintype σ]

lemma mon_add (y : σ → ℝ) (α β : σ →₀ ℕ) : mon y (α + β) = mon y α * mon y β := by
  unfold mon; rw [← prod_mul_distrib]; refine prod_congr rfl fun t _ => ?_
  rw [Finsupp.add_apply, pow_add]

lemma mon_single (y : σ → ℝ) [DecidableEq σ] (a : σ) : mon y (Finsupp.single a 1) = y a := by
  unfold mon
  rw [prod_eq_single a]
  · simp
  · intro t _ hta; simp [Finsupp.single_apply, Ne.symm hta]
  · simp

lemma mon_le_pow {y : σ → ℝ} {B : ℝ} (hB : 1 ≤ B) (hy0 : ∀ t, 0 ≤ y t) (hyB : ∀ t, y t ≤ B)
    (β : σ →₀ ℕ) {d : ℕ} (hd : ∑ t, β t ≤ d) : mon y β ≤ B ^ d := by
  unfold mon
  calc ∏ t, y t ^ β t ≤ ∏ t, B ^ β t :=
        prod_le_prod₀ (fun t _ => pow_nonneg (hy0 t) _) fun t _ => pow_le_pow_left₀ (hy0 t) (hyB t) _
    _ = B ^ ∑ t, β t := prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ d := pow_le_pow_right₀ hB hd

end MonBounds

/-- `eq:zero` with auxiliary species (positive initialization). -/
theorem eq_zero_aux (D : PolyData m n) (hfacet : ∀ i, ∃ x, D.g x i = 0 ∧ ∀ j ≠ i, 0 < D.g x j)
    (F : Fin n → MvPolynomial (Fin n) ℝ) {k : ℕ} (W : Fin m → MvPolynomial (Fin m ⊕ Fin k) ℝ)
    (φ : (Fin n → ℝ) → Fin k → ℝ) (hφ : ∀ x ∈ D.P, ∀ r, 0 < φ x r) (hkin : Kinetic Sum.inl W)
    (hpt : ∀ x ∈ D.P, evalV W (Sum.elim (D.g x) (φ x)) = D.G *ᵥ evalF F x)
    (htrace : ∀ x i, D.g x i = 0 → (D.G *ᵥ evalF F x) i = 0) :
    ∀ j α, α (Sum.inl j) = 0 → (W j).coeff α = 0 := by
  intro j α hα
  obtain ⟨x, hxj, hxo⟩ := hfacet j
  have hgx : ∀ s, 0 ≤ D.g x s := fun s => by
    by_cases h : s = j
    · rw [h, hxj]
    · exact (hxo s h).le
  have hy : ∀ s, 0 ≤ Sum.elim (D.g x) (φ x) s := by
    rintro (s | r)
    · exact hgx s
    · exact (hφ x hgx r).le
  refine coeff_eq_zero_of_eval_nonpos hy ?_ ?_ α ?_
  · intro β hβ
    by_contra hneg
    exact hkin j β (lt_of_not_ge hneg) (hβ (Sum.inl j) hxj)
  · have := congrFun (hpt x hgx) j
    simp only [evalV] at this
    rw [this, htrace x j hxj]
  · rintro (s | r) hs
    · by_cases h : s = j
      · rw [h]; exact hα
      · exact absurd hs (hxo s h).ne'
    · exact absurd hs (hφ x hgx r).ne'

/-- `thm:auxnec`. Standing assumptions of §2 used: relative interior points of facets (`hfacet`) and an
interior point (`hint`). If `P` is not simple, the field `F = (x − x₀) Π(x)` (for a point `x₀ ∈ P` with dependent
active normals) passes the local test and has no conservative kinetic lift with any number of auxiliary species
and an admissible initialization. -/
theorem auxnec (D : PolyData m n) (hfacet : ∀ i, ∃ x, D.g x i = 0 ∧ ∀ j ≠ i, 0 < D.g x j)
    (hint : ∃ c, ∀ j, 0 < D.g c j) (hns : ¬ SimplePolytope D) :
    ∃ F, LocalTest D F ∧ ∀ k W U φ, IsLift D F k W U φ → ¬ Admissible D φ := by
  classical
  obtain ⟨x₀, hx₀P, L, hL, hx₀⟩ := exists_circuit_of_not_simple D hns
  obtain ⟨hLT, htrace⟩ := obsF_localTest D x₀
  refine ⟨obsF D x₀, hLT, fun k W U φ hW hadm => ?_⟩
  have hpt := hW.pointwise
  have hzero := eq_zero_aux D hfacet _ W φ hadm.1 hW.kinW hpt htrace
  have h2 := two_factors D Sum.inl W (coeff_mem_of_forall D.V W hW.cons) hL hzero
  obtain ⟨i, hi⟩ := hL.nonempty
  obtain ⟨c, hc⟩ := hint
  obtain ⟨M, δ, hδ, hM⟩ := hadm.2 x₀ hx₀P
  set a : Fin m → ℝ := fun j => D.g x₀ j with ha
  set xs : ℝ → Fin n → ℝ := fun s => x₀ + s • (c - x₀) with hxs
  have hgxs : ∀ s j, D.g (xs s) j = (1 - s) * a j + s * D.g c j := by
    intro s j
    simp only [hxs, ha]
    rw [D.g_add_smul, ← D.g_sub]; ring
  have ha0 : ∀ j, 0 ≤ a j := hx₀P
  have hxsP : ∀ s, 0 ≤ s → s ≤ 1 → xs s ∈ D.P := by
    intro s h0 h1 j
    rw [hgxs]
    exact add_nonneg (mul_nonneg (by linarith) (ha0 j)) (mul_nonneg h0 (hc j).le)
  -- bounds
  set Bg : ℝ := ∑ j, (a j + D.g c j) with hBg
  have hgle : ∀ s, 0 ≤ s → s ≤ 1 → ∀ j, D.g (xs s) j ≤ Bg := by
    intro s h0 h1 j
    rw [hgxs]
    calc (1 - s) * a j + s * D.g c j ≤ a j + D.g c j := by
          nlinarith [ha0 j, hc j]
      _ ≤ Bg := single_le_sum (f := fun j => a j + D.g c j)
            (fun j _ => add_nonneg (ha0 j) (hc j).le) (mem_univ j)
  set B : ℝ := 1 + Bg + |M| with hB
  have hBg0 : 0 ≤ Bg := sum_nonneg fun j _ => add_nonneg (ha0 j) (hc j).le
  have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg M]
  set Dg := (W i).totalDegree
  set K : ℝ := ∑ α ∈ (W i).support, |(W i).coeff α| * (B ^ Dg * (B * B)) with hK
  have hK0 : 0 ≤ K := sum_nonneg fun α _ => mul_nonneg (abs_nonneg _) (by positivity)
  set J0 := univ.filter (fun j => a j ≠ 0) with hJ0
  set P0 : ℝ := ∏ j ∈ J0, a j with hP0
  have hP0pos : 0 < P0 := prod_pos fun j hj => lt_of_le_of_ne (ha0 j) (Ne.symm (mem_filter.mp hj).2)
  set κ0 : ℝ := D.g c i * P0 * (1 / 2) ^ J0.card with hκ0
  have hκ0pos : 0 < κ0 := by have := hc i; positivity
  set ρ : ℝ := ‖c - x₀‖ with hρ
  set s1 : ℝ := min (1 / 2) (δ / (ρ + 1)) with hs1
  have hs1pos : 0 < s1 := lt_min (by norm_num) (div_pos hδ (by positivity))
  set s : ℝ := min s1 (κ0 / (2 * (K + 1))) with hsdef
  have hspos : 0 < s := lt_min hs1pos (div_pos hκ0pos (by positivity))
  have hs_le_half : s ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hs_le1 : s ≤ 1 := by linarith
  have hsK : K * s < κ0 := by
    have h1 : s ≤ κ0 / (2 * (K + 1)) := min_le_right _ _
    have h2 : K * s ≤ K * (κ0 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK0
    have h3 : K * (κ0 / (2 * (K + 1))) < κ0 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hdist : dist (xs s) x₀ < δ := by
    have : dist (xs s) x₀ = s * ρ := by
      simp only [hxs, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hspos, hρ]
    rw [this]
    have h1 : s ≤ δ / (ρ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : s * ρ ≤ δ / (ρ + 1) * ρ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : δ / (ρ + 1) * ρ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (c - x₀)]
    linarith
  set y : Fin m ⊕ Fin k → ℝ := Sum.elim (D.g (xs s)) (φ (xs s)) with hy
  have hP : xs s ∈ D.P := hxsP s hspos.le hs_le1
  have hy0 : ∀ t, 0 ≤ y t := by
    rintro (j | r)
    · exact hP j
    · exact (hadm.1 _ hP r).le
  have hyB : ∀ t, y t ≤ B := by
    rintro (j | r)
    · show D.g (xs s) j ≤ B
      linarith [hgle s hspos.le hs_le1 j, abs_nonneg M]
    · show φ (xs s) r ≤ B
      have := hM (xs s) hP hdist r
      linarith [le_abs_self (φ (xs s) r), le_abs_self M, hBg0]
  have hyL : ∀ j ∈ L, y (Sum.inl j) ≤ s * B := by
    intro j hj
    show D.g (xs s) j ≤ s * B
    rw [hgxs, show a j = 0 from hx₀ j hj, mul_zero, zero_add]
    apply mul_le_mul_of_nonneg_left _ hspos.le
    have := hgle 1 zero_le_one le_rfl j
    rw [hgxs] at this
    simp only [sub_self, zero_mul, one_mul, zero_add] at this
    linarith [abs_nonneg M]
  -- the identity at `xs s`
  have hid := congrFun (hpt _ hP) i
  simp only [evalV] at hid
  rw [G_obsF, eval_eq_mon] at hid
  -- upper bound on the left side
  have hterm : ∀ α ∈ (W i).support, |(W i).coeff α * mon y α| ≤ |(W i).coeff α| * (B ^ Dg * (B * B)) * s ^ 2 := by
    intro α hα
    obtain ⟨j₁, hj₁, j₂, hj₂, hne, hα₁, hα₂⟩ := h2 α i hi (mem_support_iff.mp hα)
    set β := α - Finsupp.single (Sum.inl j₁) 1 - Finsupp.single (Sum.inl j₂) 1 with hβ
    have hdec : α = β + Finsupp.single (Sum.inl j₁) 1 + Finsupp.single (Sum.inl j₂) 1 := by
      have hne' : (Sum.inl j₁ : Fin m ⊕ Fin k) ≠ Sum.inl j₂ := by simpa using hne
      ext t
      rw [Finsupp.add_apply, Finsupp.add_apply, hβ, Finsupp.tsub_apply, Finsupp.tsub_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h1 h2'
      · exact absurd (h1.symm.trans h2') hne'
      · subst_vars; omega
      · subst_vars; omega
      · omega
    have hβdeg : ∑ t, β t ≤ Dg := by
      have h := degree_sum_le (le_refl Dg) hα
      refine le_trans (sum_le_sum fun t _ => ?_) h
      rw [hβ, Finsupp.tsub_apply, Finsupp.tsub_apply]; omega
    have hmon : mon y α = mon y β * y (Sum.inl j₁) * y (Sum.inl j₂) := by
      rw [hdec, mon_add, mon_add, mon_single, mon_single]
    have hmb := mon_le_pow hB1 hy0 hyB β hβdeg
    have hmb0 : 0 ≤ mon y β := mon_nonneg hy0 β
    rw [abs_mul, hmon, abs_of_nonneg (mul_nonneg (mul_nonneg hmb0 (hy0 _)) (hy0 _)), mul_assoc (|_|)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have e1 := hyL j₁ hj₁; have e2 := hyL j₂ hj₂
    have p1 := hy0 (Sum.inl j₁); have p2 := hy0 (Sum.inl j₂)
    calc mon y β * y (Sum.inl j₁) * y (Sum.inl j₂) ≤ B ^ Dg * (s * B) * (s * B) := by
          apply mul_le_mul (mul_le_mul hmb e1 p1 (by positivity)) e2 p2 (by positivity)
      _ = B ^ Dg * (B * B) * s ^ 2 := by ring
  have hLHS : |∑ α ∈ (W i).support, (W i).coeff α * mon y α| ≤ K * s ^ 2 := by
    calc _ ≤ ∑ α ∈ (W i).support, |(W i).coeff α * mon y α| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ (W i).support, |(W i).coeff α| * (B ^ Dg * (B * B)) * s ^ 2 := sum_le_sum hterm
      _ = K * s ^ 2 := by rw [hK, sum_mul]
  -- lower bound on the right side
  have hRHS : s * κ0 ≤ (D.g (xs s) i - D.g x₀ i) * obsPi D x₀ (xs s) := by
    have hgi : D.g (xs s) i - D.g x₀ i = s * D.g c i := by
      rw [hgxs, show a i = 0 from hx₀ i hi]; simp [show D.g x₀ i = 0 from hx₀ i hi]
    rw [hgi]
    have hpi : P0 * (1 / 2) ^ J0.card ≤ obsPi D x₀ (xs s) := by
      unfold obsPi
      have hJ : univ.filter (fun j => D.g x₀ j ≠ 0) = J0 := rfl
      rw [hJ, hP0, ← prod_const, ← prod_mul_distrib]
      apply prod_le_prod₀
      · intro j hj; exact mul_nonneg (ha0 j) (by norm_num)
      · intro j _
        rw [hgxs]
        nlinarith [ha0 j, hc j, hs_le_half, hspos]
    have := hc i
    calc s * κ0 = s * D.g c i * (P0 * (1 / 2) ^ J0.card) := by rw [hκ0]; ring
      _ ≤ s * D.g c i * obsPi D x₀ (xs s) := by
          apply mul_le_mul_of_nonneg_left hpi; positivity
  rw [hid] at hLHS
  have h1 : s * κ0 ≤ K * s ^ 2 := le_trans hRHS ((le_abs_self _).trans hLHS)
  have h2' : κ0 ≤ K * s := by
    have : s * κ0 ≤ s * (K * s) := by nlinarith
    exact le_of_mul_le_mul_left this hspos
  linarith

end KineticRepresentations

#print axioms KineticRepresentations.simpleArrangement_iff
#print axioms KineticRepresentations.noaux_necessity
#print axioms KineticRepresentations.auxnec
