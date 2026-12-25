import Mathlib
import IsingMinusTwo.I_Lattice

/-!
# Article I — thresholds of gadgets (`def:gadget`), `prop:two` (second sentence)

* `rT T = (T - √(T²-4))/2` and its properties (`rT_pos`, `rT_lt_one`, `rT_quad`, `rT_anti`).
* `gPos A p T` : `g_B(T) > 0`, i.e. `TI + A_B - r(T) D_P` is positive definite (we use the
  quadratic form; `g_B(T) = λ_min(A_B - r D_P) + T > 0` is equivalent by Rayleigh–Ritz).
  `thresh A p = inf {T > 2 : g_B(T) > 0}` (`def:gadget`).
* `gPos_mono` : `g_B(T) > 0`, `T < T'` ⇒ `g_B(T') > 0` (`g_B` increasing).
* `prop_two_threshold` : **`prop:two`, second sentence**: every rigid gadget has `T_B > 2`.
-/

namespace IsingMinusTwo.Threshold

open IsingMinusTwo.Lattice Finset

/-- `r(T) = (T - √(T² - 4))/2`. -/
noncomputable def rT (T : ℝ) : ℝ := (T - Real.sqrt (T ^ 2 - 4)) / 2

lemma sqrt_lt_self {T : ℝ} (hT : 2 ≤ T) : Real.sqrt (T ^ 2 - 4) < T := by
  rw [Real.sqrt_lt' (by linarith)]; linarith

lemma rT_eq {T : ℝ} (hT : 2 ≤ T) : rT T = 2 / (T + Real.sqrt (T ^ 2 - 4)) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ T ^ 2 - 4 by nlinarith)
  have hpos : 0 < T + Real.sqrt (T ^ 2 - 4) := by positivity
  unfold rT; field_simp; nlinarith

lemma rT_pos {T : ℝ} (hT : 2 ≤ T) : 0 < rT T := by
  unfold rT; have := sqrt_lt_self hT; linarith

lemma rT_le_one {T : ℝ} (hT : 2 ≤ T) : rT T ≤ 1 := by
  rw [rT_eq hT, div_le_one (by positivity)]
  have : T - 2 ≤ Real.sqrt (T ^ 2 - 4) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

lemma rT_lt_one {T : ℝ} (hT : 2 < T) : rT T < 1 := by
  rw [rT_eq hT.le, div_lt_one (by positivity)]
  have : 0 < Real.sqrt (T ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

/-- `r² - T r + 1 = 0`, i.e. `T = r + 1/r`. -/
lemma rT_quad {T : ℝ} (hT : 2 ≤ T) : rT T ^ 2 - T * rT T + 1 = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ T ^ 2 - 4 by nlinarith)
  unfold rT; nlinarith

lemma rT_anti {T T' : ℝ} (hT : 2 ≤ T) (h : T < T') : rT T' < rT T := by
  rw [rT_eq hT, rT_eq (by linarith)]
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  have : Real.sqrt (T ^ 2 - 4) ≤ Real.sqrt (T' ^ 2 - 4) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

lemma rT_two : rT 2 = 1 := by unfold rT; norm_num

lemma continuous_rT : Continuous rT := by
  unfold rT; fun_prop

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quadratic form `xᵀ M x`. -/
def qf (M : V → V → ℝ) (x : V → ℝ) : ℝ := ∑ i, ∑ j, x i * M i j * x j

/-- `TI + A_B - r(T) D_P`. -/
noncomputable def gMat (A : V → V → ℤ) (p : Fin 3 → V) (T : ℝ) (i j : V) : ℝ :=
  (A i j : ℝ) + if i = j then T - (if i ∈ Set.range p then rT T else 0) else 0

/-- `g_B(T) > 0`: `TI + A_B - r(T) D_P` is positive definite. -/
def gPos (A : V → V → ℤ) (p : Fin 3 → V) (T : ℝ) : Prop :=
  ∀ x : V → ℝ, x ≠ 0 → 0 < qf (gMat A p T) x

/-- `T_B = inf {T > 2 : g_B(T) > 0}`. -/
noncomputable def thresh (A : V → V → ℤ) (p : Fin 3 → V) : ℝ :=
  sInf {T | 2 < T ∧ gPos A p T}

lemma qf_gMat (A : V → V → ℤ) (p : Fin 3 → V) (T : ℝ) (x : V → ℝ) :
    qf (gMat A p T) x = qf (fun i j => (A i j : ℝ)) x + T * ∑ i, x i ^ 2 -
      rT T * ∑ i, (if i ∈ Set.range p then x i ^ 2 else 0) := by
  unfold qf gMat
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [add_sub_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma gPos_mono (A : V → V → ℤ) (p : Fin 3 → V) {T T' : ℝ} (hT : 2 < T) (hTT : T < T')
    (h : gPos A p T) : gPos A p T' := by
  intro x hx
  have h1 := h x hx
  rw [qf_gMat] at h1 ⊢
  have hr := rT_anti hT.le hTT
  have hsub : ∑ i, (if i ∈ Set.range p then x i ^ 2 else 0) ≤ ∑ i, x i ^ 2 :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have h0 : 0 ≤ ∑ i, (if i ∈ Set.range p then x i ^ 2 else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hr' := rT_pos (show 2 ≤ T' by linarith)
  nlinarith

lemma qf_adj_lower (A : V → V → ℤ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)
    (x : V → ℝ) : -(Fintype.card V : ℝ) * ∑ i, x i ^ 2 ≤ qf (fun i j => (A i j : ℝ)) x := by
  unfold qf
  have hpt : ∀ i j, -(x i ^ 2 + x j ^ 2) / 2 ≤ x i * (A i j : ℝ) * x j := by
    intro i j
    rcases hA i j with h | h | h <;> simp [h] <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
  have e : ∑ i, ∑ j, (-(x i ^ 2 + x j ^ 2) / 2) = -(Fintype.card V : ℝ) * ∑ i, x i ^ 2 := by
    simp only [neg_div, Finset.sum_neg_distrib, add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [← e]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j

lemma gPos_large (A : V → V → ℤ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)
    (p : Fin 3 → V) {T : ℝ} (hT : Fintype.card V + 2 < T) : gPos A p T := by
  intro x hx
  rw [qf_gMat]
  have hl := qf_adj_lower A hA x
  have hpos : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hi' : x i ≠ 0 := by simpa using hi
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => x i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hsub : ∑ i, (if i ∈ Set.range p then x i ^ 2 else 0) ≤ ∑ i, x i ^ 2 :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have h0 : 0 ≤ ∑ i, (if i ∈ Set.range p then x i ^ 2 else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hc : (0 : ℝ) ≤ Fintype.card V := by positivity
  have hr1 := rT_le_one (show (2 : ℝ) ≤ T by linarith)
  have hr0 := rT_pos (show (2 : ℝ) ≤ T by linarith)
  nlinarith

/-- `xᵀ(A_B + 2I - D_P)x ≥ 0` for all `x` gives the matrix statement `A_B + 2I - D_P ⪰ 0`. -/
lemma psd_of_qf2 (A : V → V → ℤ) (hsymm : ∀ i j, A i j = A j i) (p : Fin 3 → V)
    (hq : ∀ x : V → ℝ, 0 ≤ qf (gMat A p 2) x) :
    (Matrix.of fun i j => (gadgetG A p i j : ℝ)).PosSemidef := by
  have hG2 : ∀ i j, gMat A p 2 i j = (gadgetG A p i j : ℝ) := by
    intro i j
    unfold gMat gadgetG
    split_ifs <;> simp [rT_two] <;> norm_num
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, gadgetG]
    rw [hsymm]; push_cast
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  · have := hq x
    simp only [qf, hG2] at this
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using this

/-- If `g_B(T) > 0` for every `T > 2`, then `A_B + 2I - D_P ⪰ 0` (closedness at `T = 2`). -/
lemma psd_of_gPos_all (A : V → V → ℤ) (hsymm : ∀ i j, A i j = A j i) (p : Fin 3 → V)
    (h : ∀ T, 2 < T → gPos A p T) :
    (Matrix.of fun i j => (gadgetG A p i j : ℝ)).PosSemidef := by
  apply psd_of_qf2 A hsymm p
  intro x
  by_cases hx : x = 0
  · subst hx; simp [qf]
  have hf : Continuous fun T => qf (gMat A p T) x := by
    simp only [qf_gMat]
    exact (continuous_const.add (continuous_id.mul continuous_const)).sub
      (continuous_rT.mul continuous_const)
  have hlim := (hf.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (2 : ℝ)))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact (h T hT x hx).le

/-- **`prop:two`, second sentence.** Every rigid gadget has `T_B > 2`. -/
theorem prop_two_threshold (A : V → V → ℤ) (hsymm : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) (p : Fin 3 → V) (hp : Function.Injective p)
    (hconn : (SimpleGraph.fromRel fun i j => A i j ≠ 0).Connected) (hrig : IsRigid A p) :
    2 < thresh A p := by
  set S := {T | 2 < T ∧ gPos A p T} with hS
  have hne : S.Nonempty := ⟨Fintype.card V + 3, by
    refine ⟨by have : (0 : ℝ) ≤ Fintype.card V := by positivity
               linarith, gPos_large A hA p (by linarith)⟩⟩
  have hbdd : BddBelow S := ⟨2, fun T hT => hT.1.le⟩
  have hge : 2 ≤ thresh A p := le_csInf hne fun T hT => hT.1.le
  rcases hge.lt_or_eq with h | h
  · exact h
  exfalso
  apply prop_two A hsymm hA0 hA p hp hconn _ hrig
  apply psd_of_gPos_all A hsymm p
  intro T hT
  have : sInf S < T := by rw [h] at hT; exact hT
  obtain ⟨T', hT'S, hT'T⟩ := exists_lt_of_csInf_lt hne this
  exact gPos_mono A p hT'S.1 hT'T hT'S.2

end IsingMinusTwo.Threshold

#print axioms IsingMinusTwo.Threshold.prop_two_threshold
