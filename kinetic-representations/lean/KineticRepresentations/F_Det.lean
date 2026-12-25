/-
# Article F — the determinantal projection: `lem:Kkin`, `lem:det`(2),(4)
-/
import KineticRepresentations.F_Calc
import KineticRepresentations.F_Nec

open MvPolynomial Finset
open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KineticRepresentations

variable {m n : ℕ}

/-! ## Kinetic coordinates -/

section KinAt
variable {σ : Type*}

/-- Coordinate-wise kinetic condition: monomials without `y_s` have nonnegative coefficients. -/
def KinAt (s : σ) (p : MvPolynomial σ ℝ) : Prop := ∀ α, α s = 0 → 0 ≤ p.coeff α

lemma kinetic_iff_kinAt {ι : Type*} (f : ι → σ) (W : ι → MvPolynomial σ ℝ) :
    Kinetic f W ↔ ∀ i, KinAt (f i) (W i) := by
  constructor
  · intro h i α hα; by_contra hneg; exact h i α (lt_of_not_ge hneg) hα
  · intro h i α hneg hα; exact absurd (h i α hα) (not_le.mpr hneg)

lemma KinAt.add {s : σ} {p q : MvPolynomial σ ℝ} (hp : KinAt s p) (hq : KinAt s q) : KinAt s (p + q) :=
  fun α hα => by rw [MvPolynomial.coeff_add]; exact add_nonneg (hp α hα) (hq α hα)

lemma KinAt.zero (s : σ) : KinAt s (0 : MvPolynomial σ ℝ) := fun α _ => by simp

lemma KinAt.sum {ι : Type*} {s : σ} (t : Finset ι) {f : ι → MvPolynomial σ ℝ} (h : ∀ i ∈ t, KinAt s (f i)) :
    KinAt s (∑ i ∈ t, f i) := fun α hα => by
  rw [coeff_sum]; exact sum_nonneg fun i hi => h i hi α hα

lemma KinAt.nonneg_mul {s : σ} {w p : MvPolynomial σ ℝ} (hw : NonnegCoeffs w) (hp : KinAt s p) :
    KinAt s (w * p) := fun α hα => by
  classical
  rw [coeff_mul]
  refine sum_nonneg fun x hx => mul_nonneg (hw _) (hp _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h2 : x.2 s ≤ α s := by rw [← this]; simp
  omega

lemma KinAt.X_mul (s : σ) (q : MvPolynomial σ ℝ) : KinAt s (X s * q) := fun α hα => by
  classical
  rw [coeff_X_mul']
  have : s ∉ α.support := by simp [hα]
  rw [if_neg this]

end KinAt

/-! ## Bases and the matrices `G_J`, `E_J`, `G G_J^{-1} E_J` -/

/-- The sets of `n` rows (bases are those with `det G_J ≠ 0`). -/
noncomputable def nsets (m n : ℕ) : Finset (Finset (Fin m)) := univ.powersetCard n

/-- `E_J : ℝ^m → ℝ^n` extracting the coordinates in `J`. -/
noncomputable def EJ (n : ℕ) (J : Finset (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  if h : J.card = n then Matrix.of fun l i => if J.orderEmbOfFin h l = i then 1 else 0 else 0

lemma EJ_apply {J : Finset (Fin m)} (h : J.card = n) (l : Fin n) (i : Fin m) :
    EJ n J l i = if J.orderEmbOfFin h l = i then 1 else 0 := by
  simp [EJ, h]

namespace PolyData
variable (D : PolyData m n)


/-- `G_J` (rows of `G` in `J`, in increasing order); `0` if `|J| ≠ n`. -/
noncomputable def GJ (J : Finset (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  if h : J.card = n then Matrix.of fun l l' => D.G (J.orderEmbOfFin h l) l' else 0

lemma GJ_apply {J : Finset (Fin m)} (h : J.card = n) (l l' : Fin n) :
    D.GJ J l l' = D.G (J.orderEmbOfFin h l) l' := by
  simp [GJ, h]

lemma EJ_mul_G {J : Finset (Fin m)} (h : J.card = n) : EJ n J * D.G = D.GJ J := by
  ext l l'
  rw [Matrix.mul_apply, GJ_apply D h]
  simp [EJ_apply h]

/-- `G G_J^{-1} E_J`. -/
noncomputable def PJ (J : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ := D.G * (D.GJ J)⁻¹ * EJ n J

/-- The value of `w_J` at `y`: `(det G_J)² ∏_{i∉J} y_i`. -/
noncomputable def wval (J : Finset (Fin m)) (y : Fin m → ℝ) : ℝ := (D.GJ J).det ^ 2 * ∏ i ∈ univ \ J, y i

/-- `χ(y) = ∑_J w_J(y)`. -/
noncomputable def chival (y : Fin m → ℝ) : ℝ := ∑ J ∈ nsets m n, D.wval J y

/-- `K(y) = ∑_J w_J(y) G G_J^{-1} E_J`. -/
noncomputable def Kmat (y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := ∑ J ∈ nsets m n, D.wval J y • D.PJ J

/-- `lem:det`(2): `K G = χ G`. -/
theorem Kmat_mul_G (y : Fin m → ℝ) : D.Kmat y * D.G = D.chival y • D.G := by
  rw [Kmat, chival, Matrix.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Matrix.smul_mul]
  have hcard : J.card = n := (mem_powersetCard.mp hJ).2
  by_cases hdet : (D.GJ J).det = 0
  · simp [wval, hdet]
  · rw [PJ, Matrix.mul_assoc, Matrix.mul_assoc, EJ_mul_G D hcard,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]

/-- `lem:det`(2): `im K ⊆ V`. -/
theorem Kmat_mulVec_mem (y u : Fin m → ℝ) : D.Kmat y *ᵥ u ∈ D.V := by
  rw [mem_V_iff]
  refine ⟨∑ J ∈ nsets m n, D.wval J y • ((D.GJ J)⁻¹ *ᵥ (EJ n J *ᵥ u)), ?_⟩
  simp only [Kmat, Matrix.sum_mulVec, Matrix.mulVec_sum, Matrix.smul_mulVec, Matrix.mulVec_smul, PJ,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Row `i ∈ J` of `G G_J^{-1} E_J` is `e_i` when `det G_J ≠ 0`. -/
lemma PJ_row {J : Finset (Fin m)} (h : J.card = n) (hdet : (D.GJ J).det ≠ 0) {i : Fin m} (hi : i ∈ J)
    (j : Fin m) : D.PJ J i j = if i = j then 1 else 0 := by
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, J.orderEmbOfFin h l₀ = i := by
    have : i ∈ Set.range (J.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact this
  have hrow : (D.G * (D.GJ J)⁻¹) i = ((D.GJ J) * (D.GJ J)⁻¹) l₀ := by
    ext l; simp only [Matrix.mul_apply, GJ_apply D h, hl₀]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)] at hrow
  have hrow' : ∀ l, (D.G * (D.GJ J)⁻¹) i l = (1 : Matrix (Fin n) (Fin n) ℝ) l₀ l := fun l => congrFun hrow l
  rw [PJ, Matrix.mul_apply]
  simp only [hrow', Matrix.one_apply]
  rw [sum_eq_single l₀]
  · simp only [EJ_apply h, if_true, one_mul, hl₀]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end PolyData

/-! ## `lem:Kkin`: the polynomial map `K(y) W̃(y, w)` -/

section Kkin
variable (D : PolyData m n) {σ : Type*} [Fintype σ] (f : Fin m → σ)

/-- `w_J` as a polynomial in the variables `f i`. -/
noncomputable def wpoly (J : Finset (Fin m)) : MvPolynomial σ ℝ :=
  C ((D.GJ J).det ^ 2) * ∏ i ∈ univ \ J, X (f i)

/-- `χ` as a polynomial. -/
noncomputable def chipoly : MvPolynomial σ ℝ := ∑ J ∈ nsets m n, wpoly D f J

/-- `(K W̃)_i = ∑_J w_J ∑_j (G G_J^{-1} E_J)_{ij} W̃_j`. -/
noncomputable def KW (Wt : Fin m → MvPolynomial σ ℝ) (i : Fin m) : MvPolynomial σ ℝ :=
  ∑ J ∈ nsets m n, wpoly D f J * ∑ j, C (D.PJ J i j) * Wt j

lemma wpoly_nonneg (J : Finset (Fin m)) : NonnegCoeffs (wpoly D f J) :=
  (NonnegCoeffs.C (sq_nonneg _)).mul (by
    classical
    induction (univ \ J) using Finset.induction_on with
    | empty => simpa using NonnegCoeffs.one
    | insert a s ha ih => rw [prod_insert ha]; exact (NonnegCoeffs.X _).mul ih)

lemma eval_wpoly (J : Finset (Fin m)) (z : σ → ℝ) : eval z (wpoly D f J) = D.wval J (z ∘ f) := by
  simp [wpoly, PolyData.wval, map_prod]

lemma eval_chipoly (z : σ → ℝ) : eval z (chipoly D f) = D.chival (z ∘ f) := by
  simp [chipoly, PolyData.chival, map_sum, eval_wpoly]

lemma eval_KW (Wt : Fin m → MvPolynomial σ ℝ) (z : σ → ℝ) :
    evalV (KW D f Wt) z = D.Kmat (z ∘ f) *ᵥ evalV Wt z := by
  ext i
  simp only [evalV, KW, map_sum, map_mul, eval_C, eval_wpoly, PolyData.Kmat, Matrix.sum_mulVec,
    Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun J _ => ?_
  simp [Matrix.mulVec, dotProduct, evalV]

/-- `lem:Kkin`: if `W̃` is kinetic in the `y`-coordinates, then `K(y) W̃(y,w)` is kinetic in the `y`-coordinates
and takes values in `V`. -/
theorem KW_kinetic (Wt : Fin m → MvPolynomial σ ℝ) (hWt : Kinetic f Wt) :
    Kinetic f (KW D f Wt) ∧ ∀ z, evalV (KW D f Wt) z ∈ D.V := by
  classical
  refine ⟨?_, fun z => by rw [eval_KW]; exact D.Kmat_mulVec_mem _ _⟩
  rw [kinetic_iff_kinAt] at hWt ⊢
  intro i
  apply KinAt.sum
  intro J hJ
  have hcard : J.card = n := (mem_powersetCard.mp hJ).2
  by_cases hiJ : i ∈ J
  · by_cases hdet : (D.GJ J).det = 0
    · simp [wpoly, hdet]; exact KinAt.zero _
    · have : ∑ j, C (D.PJ J i j) * Wt j = Wt i := by
        rw [sum_eq_single i]
        · rw [D.PJ_row hcard hdet hiJ]; simp
        · intro b _ hb; rw [D.PJ_row hcard hdet hiJ]; simp [Ne.symm hb]
        · simp
      rw [this]
      exact KinAt.nonneg_mul (wpoly_nonneg D f J) (hWt i)
  · have hmem : i ∈ univ \ J := by simp [hiJ]
    have : wpoly D f J = X (f i) * (C ((D.GJ J).det ^ 2) * ∏ j ∈ (univ \ J).erase i, X (f j)) := by
      rw [wpoly, ← mul_prod_erase _ _ hmem]; ring
    rw [this, mul_assoc]
    exact KinAt.X_mul _ _

end Kkin

/-! ## `lem:det`(4) -/

namespace PolyData
variable (D : PolyData m n)

lemma wval_nonneg (J : Finset (Fin m)) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) : 0 ≤ D.wval J y :=
  mul_nonneg (sq_nonneg _) (prod_nonneg fun i _ => hy i)

lemma rows_GJ_linearIndependent {J : Finset (Fin m)} (h : J.card = n) :
    LinearIndependent ℝ (fun l => D.GJ J l) ↔ LinearIndepOn ℝ (fun i => D.G i) (J : Set (Fin m)) := by
  rw [← Finset.range_orderEmbOfFin J h, linearIndepOn_range_iff (J.orderEmbOfFin h).injective]
  have : (fun l => D.GJ J l) = (fun i => D.G i) ∘ (J.orderEmbOfFin h) := by
    funext l; ext l'; simp [GJ_apply D h]
  rw [this]

lemma det_GJ_ne_zero_iff {J : Finset (Fin m)} (h : J.card = n) :
    (D.GJ J).det ≠ 0 ↔ LinearIndepOn ℝ (fun i => D.G i) (J : Set (Fin m)) := by
  rw [← rows_GJ_linearIndependent D h]
  constructor
  · intro hdet; exact Matrix.linearIndependent_rows_of_det_ne_zero hdet
  · intro hli
    have := Matrix.linearIndependent_rows_iff_isUnit.mp hli
    exact ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero

/-- `lem:det`(4): for `x ∈ P`, `χ(g(x)) > 0` iff the normals of the facets active at `x` are independent
(`hrank`: `rank G = n`, which the paper derives from compactness). -/
theorem chival_pos_iff (hrank : Submodule.span ℝ (Set.range fun i => D.G i) = ⊤) {x : Fin n → ℝ}
    (hx : x ∈ D.P) :
    0 < D.chival (D.g x) ↔ LinearIndepOn ℝ (fun i => D.G i) {i | D.g x i = 0} := by
  classical
  constructor
  · intro hpos
    by_contra hdep
    apply hpos.ne'
    apply sum_eq_zero
    intro J hJ
    have hcard : J.card = n := (mem_powersetCard.mp hJ).2
    by_cases hdet : (D.GJ J).det = 0
    · simp [wval, hdet]
    · have hli := (det_GJ_ne_zero_iff D hcard).mp hdet
      have : ¬ {i | D.g x i = 0} ⊆ (J : Set (Fin m)) := fun hsub => hdep (hli.mono hsub)
      rw [Set.not_subset] at this
      obtain ⟨i, hi, hiJ⟩ := this
      unfold wval
      rw [prod_eq_zero (i := i) (by simpa using hiJ) hi, mul_zero]
  · intro hA
    obtain ⟨b, -, hAb, hspan, hb⟩ := exists_linearIndepOn_extension hA (Set.subset_univ _)
    set J := b.toFinset with hJdef
    have hJb : (J : Set (Fin m)) = b := by simp [hJdef]
    have hbJ : LinearIndepOn ℝ (fun i => D.G i) (J : Set (Fin m)) := by rw [hJb]; exact hb
    have hcard : J.card = n := by
      have h1 := finrank_span_eq_card hbJ.linearIndependent
      have h2 : Submodule.span ℝ (Set.range fun i : (J : Set (Fin m)) => D.G i) = ⊤ := by
        rw [eq_top_iff, ← hrank]
        apply Submodule.span_le.mpr
        rintro w ⟨i, rfl⟩
        have : D.G i ∈ (fun i => D.G i) '' Set.univ := ⟨i, Set.mem_univ _, rfl⟩
        have h3 := hspan this
        have hr : Set.range (fun i : (J : Set (Fin m)) => D.G i) = (fun i => D.G i) '' (J : Set (Fin m)) :=
          (Set.image_eq_range _ _).symm
        rw [hr, hJb]; exact h3
      rw [h2, finrank_top, Module.finrank_fin_fun] at h1
      simpa using h1.symm
    have hdet : (D.GJ J).det ≠ 0 := (det_GJ_ne_zero_iff D hcard).mpr hbJ
    have hJmem : J ∈ nsets m n := mem_powersetCard.mpr ⟨subset_univ _, hcard⟩
    have hwpos : 0 < D.wval J (D.g x) := by
      apply mul_pos (by positivity)
      apply prod_pos
      intro i hi
      have hiJ : i ∉ b := by rw [← hJb]; simpa using hi
      have hiA : i ∉ {i | D.g x i = 0} := fun h => hiJ (hAb h)
      exact lt_of_le_of_ne (hx i) (Ne.symm hiA)
    exact lt_of_lt_of_le hwpos (single_le_sum (f := fun J => D.wval J (D.g x))
      (fun J _ => D.wval_nonneg J hx) hJmem)

/-- `lem:det`(4), second half: `χ > 0` on `g(P)` iff `P` is simple. -/
theorem chival_pos_iff_simple (hrank : Submodule.span ℝ (Set.range fun i => D.G i) = ⊤) :
    (∀ x ∈ D.P, 0 < D.chival (D.g x)) ↔ SimplePolytope D :=
  ⟨fun h x hx => (D.chival_pos_iff hrank hx).mp (h x hx),
   fun h x hx => (D.chival_pos_iff hrank hx).mpr (h x hx)⟩

end PolyData

end KineticRepresentations

#print axioms KineticRepresentations.PolyData.Kmat_mul_G
#print axioms KineticRepresentations.PolyData.Kmat_mulVec_mem
#print axioms KineticRepresentations.KW_kinetic
#print axioms KineticRepresentations.PolyData.chival_pos_iff
#print axioms KineticRepresentations.PolyData.chival_pos_iff_simple
