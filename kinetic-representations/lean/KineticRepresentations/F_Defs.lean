/-
# Article F — definitions (vague 2)

Faithful encoding of the setting of `dernier-tour/F/main.tex`, §2:

* `PolyData m n` : the data `b ∈ ℝ^m`, `G ∈ ℝ^{m×n}`; `g x = b + G x`, `P = {x : g x ≥ 0}`, `V = im G`.
* `Kinetic` : `def:kin` (every monomial with a negative coefficient in `W_i` contains `y_i`).
* `LocalTest` : `def:local`.
* `IsLift0` : `def:lift` with `k = 0`; `IsLift` : `def:lift` with `k` auxiliary species, conditions
  (K), (C), (E). In (E), "the solution of `ẏ = W, ẇ = U` from `(g(x₀), φ(x₀))` satisfies `y = g ∘ x`" is
  encoded as: there are a solution `x` of `ẋ = F(x)` with `x(0) = x₀` and a function `w` with `w(0) = φ(x₀)` such
  that `(g ∘ x, w)` solves `ẏ = W(y,w)`, `ẇ = U(y,w)` on `[0, ε)` (right derivatives). Polynomial systems have
  unique solutions, so this is the same condition.
* `Admissible` : `φ > 0` on `P` and `φ` locally bounded.
-/
import Mathlib

open MvPolynomial Finset
open scoped Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KineticRepresentations

/-- Data `b ∈ ℝ^m`, `G ∈ ℝ^{m×n}` of a polytope `P = {x : b + G x ≥ 0}`. -/
structure PolyData (m n : ℕ) where
  b : Fin m → ℝ
  G : Matrix (Fin m) (Fin n) ℝ

variable {m n : ℕ}

namespace PolyData
variable (D : PolyData m n)
/-- The slack map `g(x) = b + G x`. -/
def g (x : Fin n → ℝ) : Fin m → ℝ := D.b + D.G *ᵥ x
/-- The polytope `P = {x : g(x) ≥ 0}`. -/
def P : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ D.g x i}
/-- `V = im G`. -/
def V : Submodule ℝ (Fin m → ℝ) := LinearMap.range D.G.mulVecLin

lemma g_apply (x : Fin n → ℝ) (i : Fin m) : D.g x i = D.b i + (D.G *ᵥ x) i := rfl

lemma g_add_smul (x u : Fin n → ℝ) (t : ℝ) (i : Fin m) :
    D.g (x + t • u) i = D.g x i + t * (D.G *ᵥ u) i := by
  simp [g, Matrix.mulVec_add, Matrix.mulVec_smul]; ring

lemma g_sub (x y : Fin n → ℝ) (i : Fin m) : D.g x i - D.g y i = (D.G *ᵥ (x - y)) i := by
  simp [g, Matrix.mulVec_sub]

lemma mem_V_iff (c : Fin m → ℝ) : c ∈ D.V ↔ ∃ v, D.G *ᵥ v = c := by
  simp [V]

end PolyData

/-- Evaluation of a polynomial vector field `F` at `x`. -/
def evalF (F : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => eval x (F i)

/-- Evaluation of a polynomial map. -/
def evalV {σ ι : Type*} (W : ι → MvPolynomial σ ℝ) (y : σ → ℝ) : ι → ℝ := fun i => eval y (W i)

/-- Nonnegative coefficients (`ℝ_{≥0}[y]`). -/
def NonnegCoeffs {σ : Type*} (p : MvPolynomial σ ℝ) : Prop := ∀ α, 0 ≤ p.coeff α

/-- `def:kin`: `W_i = P_i − y_i Q_i`, i.e. every monomial with a negative coefficient in `W_i` contains the
variable `f i` (the species of coordinate `i`). -/
def Kinetic {σ ι : Type*} (f : ι → σ) (W : ι → MvPolynomial σ ℝ) : Prop :=
  ∀ i α, (W i).coeff α < 0 → α (f i) ≠ 0

/-- Degree of a polynomial map at most `d`. -/
def DegLE {σ ι : Type*} (W : ι → MvPolynomial σ ℝ) (d : ℕ) : Prop := ∀ i, (W i).totalDegree ≤ d

/-- `def:local`: for every `i` there is `p_i ∈ ℝ_{≥0}[y_j : j ≠ i]` with `G_i F(x) = p_i(g(x))` when `g_i(x) = 0`. -/
def LocalTest (D : PolyData m n) (F : Fin n → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ i, ∃ p : MvPolynomial (Fin m) ℝ, NonnegCoeffs p ∧ (∀ α ∈ p.support, α i = 0) ∧
    ∀ x, D.g x i = 0 → (D.G *ᵥ evalF F x) i = eval (D.g x) p

/-- `def:lift`, `k = 0`: a conservative kinetic lift without auxiliary species. -/
structure IsLift0 (D : PolyData m n) (F : Fin n → MvPolynomial (Fin n) ℝ)
    (W : Fin m → MvPolynomial (Fin m) ℝ) : Prop where
  kin : Kinetic id W
  cons : ∀ y, evalV W y ∈ D.V
  ext : ∀ x₀ ∈ D.P, ∃ ε : ℝ, 0 < ε ∧ ∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧ ∀ t ∈ Set.Ico 0 ε,
    HasDerivWithinAt x (evalF F (x t)) (Set.Ici t) t ∧
    HasDerivWithinAt (fun s => D.g (x s)) (evalV W (D.g (x t))) (Set.Ici t) t

/-- `def:lift`: a conservative kinetic lift with `k` auxiliary species and initialization `φ`. -/
structure IsLift (D : PolyData m n) (F : Fin n → MvPolynomial (Fin n) ℝ) (k : ℕ)
    (W : Fin m → MvPolynomial (Fin m ⊕ Fin k) ℝ) (U : Fin k → MvPolynomial (Fin m ⊕ Fin k) ℝ)
    (φ : (Fin n → ℝ) → Fin k → ℝ) : Prop where
  kinW : Kinetic Sum.inl W
  kinU : Kinetic Sum.inr U
  cons : ∀ z, evalV W z ∈ D.V
  init : ∀ x ∈ D.P, ∀ r, 0 ≤ φ x r
  ext : ∀ x₀ ∈ D.P, ∃ ε : ℝ, 0 < ε ∧ ∃ x : ℝ → Fin n → ℝ, ∃ w : ℝ → Fin k → ℝ, x 0 = x₀ ∧ w 0 = φ x₀ ∧
    ∀ t ∈ Set.Ico 0 ε,
    HasDerivWithinAt x (evalF F (x t)) (Set.Ici t) t ∧
    HasDerivWithinAt (fun s => D.g (x s)) (evalV W (Sum.elim (D.g (x t)) (w t))) (Set.Ici t) t ∧
    HasDerivWithinAt w (evalV U (Sum.elim (D.g (x t)) (w t))) (Set.Ici t) t

/-- Admissible initialization: positive and locally bounded on `P`. -/
def Admissible (D : PolyData m n) {k : ℕ} (φ : (Fin n → ℝ) → Fin k → ℝ) : Prop :=
  (∀ x ∈ D.P, ∀ r, 0 < φ x r) ∧
    ∀ x₀ ∈ D.P, ∃ M δ : ℝ, 0 < δ ∧ ∀ x ∈ D.P, dist x x₀ < δ → ∀ r, |φ x r| ≤ M

/-! ## Basic lemmas -/

lemma hasDerivWithinAt_g (D : PolyData m n) {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun s => D.g (x s)) (D.G *ᵥ x') s t := by
  have hL := (LinearMap.toContinuousLinearMap D.G.mulVecLin).hasFDerivAt (x := x t)
  have := hL.comp_hasDerivWithinAt t h
  simpa [PolyData.g, Function.comp_def] using this.const_add D.b

/-- For `k = 0`, (E) gives `W(g(x)) = G F(x)` on `P`. -/
theorem IsLift0.pointwise {D : PolyData m n} {F W} (h : IsLift0 D F W) :
    ∀ x ∈ D.P, evalV W (D.g x) = D.G *ᵥ evalF F x := by
  intro x₀ hx₀
  obtain ⟨ε, hε, x, hx0, hx⟩ := h.ext x₀ hx₀
  obtain ⟨h1, h2⟩ := hx 0 ⟨le_rfl, hε⟩
  have h3 := hasDerivWithinAt_g D h1
  rw [hx0] at h2 h3
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h2 h3

/-- With auxiliary species, (E) gives `W(g(x), φ(x)) = G F(x)` on `P`. -/
theorem IsLift.pointwise {D : PolyData m n} {F k W U φ} (h : IsLift D F k W U φ) :
    ∀ x ∈ D.P, evalV W (Sum.elim (D.g x) (φ x)) = D.G *ᵥ evalF F x := by
  intro x₀ hx₀
  obtain ⟨ε, hε, x, w, hx0, hw0, hx⟩ := h.ext x₀ hx₀
  obtain ⟨h1, h2, -⟩ := hx 0 ⟨le_rfl, hε⟩
  have h3 := hasDerivWithinAt_g D h1
  rw [hx0, hw0] at h2
  rw [hx0] at h3
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h2 h3

/-- (C) for all values implies that every coefficient vector lies in `V`. -/
theorem coeff_mem_of_forall {σ ι : Type*} [Fintype ι] [DecidableEq ι] (S : Submodule ℝ (ι → ℝ))
    (W : ι → MvPolynomial σ ℝ) (h : ∀ y, evalV W y ∈ S) (α : σ →₀ ℕ) :
    (fun i => (W i).coeff α) ∈ S := by
  by_contra hc
  obtain ⟨f, hf, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  have hz : ∀ y, f (evalV W y) = 0 := by
    intro y
    have : f (evalV W y) ∈ S.map f := Submodule.mem_map_of_mem (h y)
    rw [hfS] at this
    simpa using this
  set Q : MvPolynomial σ ℝ := ∑ i, C (f (Pi.single i 1)) * W i with hQ
  have hQeval : ∀ y, eval y Q = f (evalV W y) := by
    intro y
    have : evalV W y = ∑ i, (evalV W y i) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]
    simp [hQ, map_sum, evalV, mul_comm]
  have hQ0 : Q = 0 := by
    apply MvPolynomial.funext
    intro y; rw [hQeval, hz]; simp
  have hc' : (fun i => (W i).coeff α) = ∑ i, ((W i).coeff α) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  apply hf
  rw [hc', map_sum]
  have : Q.coeff α = 0 := by rw [hQ0]; simp
  rw [hQ] at this
  simp only [coeff_sum, coeff_C_mul] at this
  simpa [mul_comm] using this

/-! ## Nonnegative coefficients -/

section Nonneg
variable {σ : Type*}

lemma NonnegCoeffs.add {p q : MvPolynomial σ ℝ} (hp : NonnegCoeffs p) (hq : NonnegCoeffs q) :
    NonnegCoeffs (p + q) := fun α => by simp only [MvPolynomial.coeff_add]; exact add_nonneg (hp α) (hq α)

lemma NonnegCoeffs.mul {p q : MvPolynomial σ ℝ} (hp : NonnegCoeffs p) (hq : NonnegCoeffs q) :
    NonnegCoeffs (p * q) := fun α => by
  classical
  rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma NonnegCoeffs.C {a : ℝ} (ha : 0 ≤ a) : NonnegCoeffs (C a : MvPolynomial σ ℝ) := fun α => by
  classical
  rw [coeff_C]; split_ifs <;> simp [ha]

lemma NonnegCoeffs.X (s : σ) : NonnegCoeffs (X s : MvPolynomial σ ℝ) := fun α => by
  classical
  rw [MvPolynomial.X, coeff_monomial]; split_ifs <;> simp

lemma NonnegCoeffs.zero : NonnegCoeffs (0 : MvPolynomial σ ℝ) := fun α => by simp

lemma NonnegCoeffs.one : NonnegCoeffs (1 : MvPolynomial σ ℝ) := by
  simpa using NonnegCoeffs.C (σ := σ) zero_le_one

lemma NonnegCoeffs.pow {p : MvPolynomial σ ℝ} (hp : NonnegCoeffs p) (k : ℕ) : NonnegCoeffs (p ^ k) := by
  induction k with
  | zero => simpa using NonnegCoeffs.one
  | succ k ih => rw [pow_succ]; exact ih.mul hp

lemma NonnegCoeffs.sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℝ} (hf : ∀ i ∈ s, NonnegCoeffs (f i)) :
    NonnegCoeffs (∑ i ∈ s, f i) := fun α => by
  rw [coeff_sum]; exact sum_nonneg fun i hi => hf i hi α

/-- The basic kinetic form: `P − y_s Q` with `P, Q ≥ 0`. -/
lemma kinetic_of_sub {p q : MvPolynomial σ ℝ} (hp : NonnegCoeffs p) (s : σ) (α : σ →₀ ℕ)
    (h : (p - X s * q).coeff α < 0) : α s ≠ 0 := by
  classical
  intro hs
  rw [MvPolynomial.coeff_sub, coeff_X_mul'] at h
  have : s ∉ α.support := by simp [hs]
  rw [if_neg this] at h
  linarith [hp α]

end Nonneg

/-! ## Monomials and evaluation -/

section Mon
variable {σ : Type*} [Fintype σ]

/-- The value `y^α` of a monomial. -/
def mon (y : σ → ℝ) (α : σ →₀ ℕ) : ℝ := ∏ s, y s ^ α s

lemma eval_eq_mon (y : σ → ℝ) (p : MvPolynomial σ ℝ) :
    eval y p = ∑ α ∈ p.support, p.coeff α * mon y α := by
  rw [eval_eq']; rfl

lemma mon_nonneg {y : σ → ℝ} (hy : ∀ s, 0 ≤ y s) (α : σ →₀ ℕ) : 0 ≤ mon y α :=
  prod_nonneg fun s _ => pow_nonneg (hy s) _

lemma mon_pos {y : σ → ℝ} (hy : ∀ s, 0 ≤ y s) {α : σ →₀ ℕ} (hα : ∀ s, y s = 0 → α s = 0) :
    0 < mon y α := by
  apply prod_pos
  intro s _
  rcases (hy s).lt_or_eq with h | h
  · exact pow_pos h _
  · rw [← h, hα s h.symm]; simp

lemma mon_eq_zero {y : σ → ℝ} {α : σ →₀ ℕ} {s : σ} (hs : y s = 0) (hα : α s ≠ 0) : mon y α = 0 := by
  apply prod_eq_zero (mem_univ s)
  rw [hs]; exact zero_pow hα

/-- The key positivity argument (used at relative interior points of facets and at vertices): if `y ≥ 0`, all
coefficients of monomials avoiding the zeros of `y` are `≥ 0`, and `p(y) ≤ 0`, then these coefficients vanish. -/
theorem coeff_eq_zero_of_eval_nonpos {p : MvPolynomial σ ℝ} {y : σ → ℝ} (hy : ∀ s, 0 ≤ y s)
    (hsign : ∀ α, (∀ s, y s = 0 → α s = 0) → 0 ≤ p.coeff α) (hval : eval y p ≤ 0) :
    ∀ α, (∀ s, y s = 0 → α s = 0) → p.coeff α = 0 := by
  classical
  have hterm : ∀ α, 0 ≤ p.coeff α * mon y α := by
    intro α
    by_cases hα : ∀ s, y s = 0 → α s = 0
    · exact mul_nonneg (hsign α hα) (mon_nonneg hy α)
    · simp only [not_forall] at hα
      obtain ⟨s, hs, hαs⟩ := hα
      rw [mon_eq_zero hs hαs, mul_zero]
  rw [eval_eq_mon] at hval
  have hsum : ∑ α ∈ p.support, p.coeff α * mon y α = 0 :=
    le_antisymm hval (sum_nonneg fun α _ => hterm α)
  intro α hα
  by_cases hmem : α ∈ p.support
  · have := (sum_eq_zero_iff_of_nonneg (fun α _ => hterm α)).mp hsum α hmem
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (mon_pos hy hα).ne'
  · exact notMem_support_iff.mp hmem

/-- Same with the opposite signs. -/
theorem coeff_eq_zero_of_eval_nonneg {p : MvPolynomial σ ℝ} {y : σ → ℝ} (hy : ∀ s, 0 ≤ y s)
    (hsign : ∀ α, (∀ s, y s = 0 → α s = 0) → p.coeff α ≤ 0) (hval : 0 ≤ eval y p) :
    ∀ α, (∀ s, y s = 0 → α s = 0) → p.coeff α = 0 := by
  intro α hα
  have := coeff_eq_zero_of_eval_nonpos (p := -p) hy (fun β hβ => by simpa using hsign β hβ)
    (by simpa using hval) α hα
  simpa using this

lemma eval_nonneg_of_nonneg {p : MvPolynomial σ ℝ} (hp : NonnegCoeffs p) {y : σ → ℝ} (hy : ∀ s, 0 ≤ y s) :
    0 ≤ eval y p := by
  rw [eval_eq_mon]; exact sum_nonneg fun α _ => mul_nonneg (hp α) (mon_nonneg hy α)

end Mon

/-! ## Sufficient conditions for (E) -/

/-- If `W(g(ξ)) = G F(ξ)` for every `ξ` and `ẋ = F(x)` has forward solutions from every point of `P`, then (E)
holds; with (K) and (C) this gives a lift without auxiliary species. -/
theorem isLift0_of_global {D : PolyData m n} {F : Fin n → MvPolynomial (Fin n) ℝ}
    {W : Fin m → MvPolynomial (Fin m) ℝ} (hkin : Kinetic id W) (hcons : ∀ y, evalV W y ∈ D.V)
    (hpt : ∀ ξ, evalV W (D.g ξ) = D.G *ᵥ evalF F ξ)
    (hsol : ∀ x₀ ∈ D.P, ∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (evalF F (x t)) t) :
    IsLift0 D F W := by
  refine ⟨hkin, hcons, fun x₀ hx₀ => ?_⟩
  obtain ⟨x, hx0, hx⟩ := hsol x₀ hx₀
  refine ⟨1, one_pos, x, hx0, fun t ht => ?_⟩
  have h1 := (hx t ht.1).hasDerivWithinAt (s := Set.Ici t)
  refine ⟨h1, ?_⟩
  rw [hpt]
  exact hasDerivWithinAt_g D h1

/-- Same with auxiliary species. -/
theorem isLift_of_global {D : PolyData m n} {F : Fin n → MvPolynomial (Fin n) ℝ} {k : ℕ}
    {W : Fin m → MvPolynomial (Fin m ⊕ Fin k) ℝ} {U : Fin k → MvPolynomial (Fin m ⊕ Fin k) ℝ}
    {φ : (Fin n → ℝ) → Fin k → ℝ}
    (hkinW : Kinetic Sum.inl W) (hkinU : Kinetic Sum.inr U) (hcons : ∀ z, evalV W z ∈ D.V)
    (hinit : ∀ x ∈ D.P, ∀ r, 0 ≤ φ x r)
    (hsol : ∀ x₀ ∈ D.P, ∃ x : ℝ → Fin n → ℝ, ∃ w : ℝ → Fin k → ℝ, x 0 = x₀ ∧ w 0 = φ x₀ ∧
      ∀ t, 0 ≤ t → HasDerivAt x (evalF F (x t)) t ∧
        HasDerivAt w (evalV U (Sum.elim (D.g (x t)) (w t))) t ∧
        evalV W (Sum.elim (D.g (x t)) (w t)) = D.G *ᵥ evalF F (x t)) :
    IsLift D F k W U φ := by
  refine ⟨hkinW, hkinU, hcons, hinit, fun x₀ hx₀ => ?_⟩
  obtain ⟨x, w, hx0, hw0, h⟩ := hsol x₀ hx₀
  refine ⟨1, one_pos, x, w, hx0, hw0, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h t ht.1
  refine ⟨h1.hasDerivWithinAt, ?_, h2.hasDerivWithinAt⟩
  rw [h3]
  exact hasDerivWithinAt_g D h1.hasDerivWithinAt

/-! ## Degrees -/

lemma totalDegree_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d :=
  (totalDegree_finsetSum s f).trans (Finset.sup_le h)

lemma totalDegree_mul_le {σ : Type*} {p q : MvPolynomial σ ℝ} {a b : ℕ} (hp : p.totalDegree ≤ a)
    (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

lemma totalDegree_add_le {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ} (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (totalDegree_add p q).trans (max_le hp hq)

lemma totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} {d : ℕ} (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d :=
  (totalDegree_sub p q).trans (max_le hp hq)

lemma totalDegree_C_le {σ : Type*} (a : ℝ) (d : ℕ) : (C a : MvPolynomial σ ℝ).totalDegree ≤ d := by
  rw [totalDegree_C]; exact Nat.zero_le _

lemma totalDegree_X_le {σ : Type*} (s : σ) : (X s : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
  rw [totalDegree_X]

lemma totalDegree_X_pow_le {σ : Type*} (s : σ) (e : ℕ) : ((X s : MvPolynomial σ ℝ) ^ e).totalDegree ≤ e := by
  rw [totalDegree_X_pow]

lemma totalDegree_le_of_le {σ : Type*} {p : MvPolynomial σ ℝ} {a b : ℕ} (h : p.totalDegree ≤ a) (hab : a ≤ b) :
    p.totalDegree ≤ b := h.trans hab

/-! ## Monomials of degree two -/

lemma finsupp_eq_pair {σ : Type*} [Fintype σ] [DecidableEq σ] {α : σ →₀ ℕ} {a b : σ} (hab : a ≠ b)
    (ha : α a ≠ 0) (hb : α b ≠ 0) (hdeg : ∑ s, α s ≤ 2) :
    α = Finsupp.single a 1 + Finsupp.single b 1 := by
  have hab2 : α a + α b ≤ 2 := by
    have := Finset.sum_le_sum_of_subset (f := fun s => α s) (Finset.subset_univ {a, b})
    rw [Finset.sum_pair hab] at this; omega
  ext s
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases hsa : s = a
  · subst hsa; rw [if_pos rfl, if_neg hab]; omega
  · by_cases hsb : s = b
    · subst hsb; rw [if_neg (Ne.symm hab), if_pos rfl]; omega
    · rw [if_neg hsa, if_neg hsb]
      have hsub : ({a, b, s} : Finset σ) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun s => α s) hsub
      rw [Finset.sum_insert (by simp [hab, Ne.symm hsa]), Finset.sum_pair (Ne.symm hsb)] at this
      omega

lemma mon_pair {σ : Type*} [Fintype σ] [DecidableEq σ] (y : σ → ℝ) {a b : σ} (hab : a ≠ b) :
    mon y (Finsupp.single a 1 + Finsupp.single b 1) = y a * y b := by
  unfold mon
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
  rw [Finset.prod_eq_one]
  · simp [Finsupp.single_apply, hab, Ne.symm hab]
  · intro s hs
    simp only [Finset.mem_erase] at hs
    simp [Finsupp.single_apply, Ne.symm hs.1, Ne.symm hs.2.1]

lemma degree_sum_le {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ} {d : ℕ} (hp : p.totalDegree ≤ d)
    {α : σ →₀ ℕ} (hα : α ∈ p.support) : ∑ s, α s ≤ d := by
  have h1 := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  exact h1.trans hp

end KineticRepresentations

#print axioms KineticRepresentations.isLift0_of_global
#print axioms KineticRepresentations.isLift_of_global
