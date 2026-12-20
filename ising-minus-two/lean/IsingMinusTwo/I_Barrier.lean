import Mathlib
import IsingMinusTwo.I_Gap

/-!
# Article I — `thm:barrier`, signed part, and the hanging-path facts (i), (ii)

* `pathQ T m x y` : the quadratic form `T Σ y_j² + 2 Σ y_j y_{j+1} + 2 x y_0` of a path of `m`
  vertices hanging at a vertex with value `x`; `cseq T m` the end entry `d_{m-1}/d_m` of
  `(TI + A_{P_m})^{-1}` (`c_0 = 0`, `c_{m+1} = 1/(T - c_m)`); `pathQ_lower`
  (`pathQ ≥ -c_m x²`), `pathQ_ystar` (attained), `cseq_le_rT` (`c_m ≤ r(T)`),
  `cseq_two` (`c_m(2) = m/(m+1)`), `pathQ_coercive`.
* `Bl A p ℓ` : the signed graph `B_ℓ` (a path of `ℓ` new vertices hanging at each port).
* `fact_i` : (i) if `g_B(T) > 0` (`T > 2`) then `λ_min(B_ℓ) > -T` for every `ℓ`.
* `fact_ii` : (ii) if `λ_min(B_ℓ) ≥ -2` for infinitely many `ℓ`, then `A_B + 2I - D_P ⪰ 0`
  (hence, by `prop_two`, `B` is not rigid).
* `thm_barrier_signed` : **`thm:barrier`, first sentence** (under Vijayakumar's theorem, through
  `prop:gap`): every rigid gadget has `T_B ≥ τ₀`.
-/

namespace IsingMinusTwo.Barrier

open IsingMinusTwo.Threshold IsingMinusTwo.Lattice IsingMinusTwo.Gap Finset

/-! ### Hanging paths -/

/-- `T Σ_{j<m} y_j² + 2 Σ_{j<m-1} y_j y_{j+1} + 2 x y_0 [m > 0]`. -/
noncomputable def pathQ (T : ℝ) (m : ℕ) (x : ℝ) (y : ℕ → ℝ) : ℝ :=
  T * ∑ j ∈ range m, y j ^ 2 + 2 * ∑ j ∈ range (m - 1), y j * y (j + 1) +
    (if 0 < m then 2 * x * y 0 else 0)

lemma pathQ_succ (T : ℝ) (m : ℕ) (x : ℝ) (y : ℕ → ℝ) :
    pathQ T (m + 1) x y = T * y 0 ^ 2 + 2 * x * y 0 + pathQ T m (y 0) (fun j => y (j + 1)) := by
  unfold pathQ
  rw [Finset.sum_range_succ']
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Finset.sum_range_succ' (fun j => y j * y (j + 1)),
      show 0 < m + 1 + 1 from by omega, show 0 < m + 1 from by omega, if_true]
    ring

/-- `c_0 = 0`, `c_{m+1} = 1/(T - c_m)`: the end entry of `(TI + A_{P_m})^{-1}`. -/
noncomputable def cseq (T : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => 1 / (T - cseq T m)

lemma cseq_bounds {T : ℝ} (hT : 2 ≤ T) : ∀ m, 0 ≤ cseq T m ∧ cseq T m < 1
  | 0 => by simp [cseq]
  | m + 1 => by
    obtain ⟨h0, h1⟩ := cseq_bounds hT m
    have hd : 1 < T - cseq T m := by linarith
    simp only [cseq]
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hd⟩

lemma cseq_le_rT {T : ℝ} (hT : 2 < T) : ∀ m, cseq T m ≤ rT T
  | 0 => by simp [cseq]; exact (rT_pos hT.le).le
  | m + 1 => by
    have ih := cseq_le_rT hT m
    have hq := rT_quad hT.le
    have hr1 := rT_lt_one hT
    have hd : 0 < T - rT T := by linarith
    have hfix : 1 / (T - rT T) = rT T := by
      field_simp; nlinarith
    simp only [cseq]
    rw [← hfix]
    exact one_div_le_one_div_of_le hd (by linarith)

lemma cseq_two : ∀ m : ℕ, cseq 2 m = m / (m + 1)
  | 0 => by simp [cseq]
  | m + 1 => by
    simp only [cseq, cseq_two m]
    push_cast
    rw [show (2 : ℝ) - m / (m + 1) = (m + 2) / (m + 1) by field_simp; ring]
    field_simp
    ring

lemma pathQ_lower {T : ℝ} (hT : 2 ≤ T) : ∀ m x y, -cseq T m * x ^ 2 ≤ pathQ T m x y
  | 0, x, y => by simp [pathQ, cseq]
  | m + 1, x, y => by
    rw [pathQ_succ]
    have ih := pathQ_lower hT m (y 0) (fun j => y (j + 1))
    obtain ⟨h0, h1⟩ := cseq_bounds hT m
    set c := cseq T m
    set d := T - c with hd
    have hdpos : 0 < d := by linarith
    have key : 0 ≤ (d * y 0 ^ 2 + 2 * x * y 0) + x ^ 2 / d := by
      have : (d * y 0 ^ 2 + 2 * x * y 0) + x ^ 2 / d = (d * y 0 + x) ^ 2 / d := by
        field_simp; ring
      rw [this]; positivity
    simp only [cseq]
    have : -(1 / d) * x ^ 2 = -(x ^ 2 / d) := by ring
    rw [← hd, this]
    nlinarith

lemma pathQ_coercive {T : ℝ} (hT : 2 ≤ T) :
    ∀ m x y, (T - 2) * ∑ j ∈ range m, y j ^ 2 ≤ pathQ T m x y + x ^ 2
  | 0, x, y => by simp [pathQ]; positivity
  | m + 1, x, y => by
    rw [pathQ_succ, Finset.sum_range_succ']
    have ih := pathQ_coercive hT m (y 0) (fun j => y (j + 1))
    nlinarith [sq_nonneg (x + y 0)]

/-- The minimiser of `pathQ T m x ·`. -/
noncomputable def ystar (T : ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, _ => fun _ => 0
  | m + 1, x => fun j => match j with
    | 0 => -x / (T - cseq T m)
    | j + 1 => ystar T m (-x / (T - cseq T m)) j

lemma pathQ_ystar {T : ℝ} (hT : 2 ≤ T) : ∀ m x, pathQ T m x (ystar T m x) = -cseq T m * x ^ 2
  | 0, x => by simp [pathQ, cseq]
  | m + 1, x => by
    rw [pathQ_succ]
    have hshift : (fun j => ystar T (m + 1) x (j + 1)) = ystar T m (-x / (T - cseq T m)) := rfl
    rw [hshift]
    have h0 : ystar T (m + 1) x 0 = -x / (T - cseq T m) := rfl
    rw [h0, pathQ_ystar hT m]
    obtain ⟨_, h1⟩ := cseq_bounds hT m
    have hd : T - cseq T m ≠ 0 := by linarith
    simp only [cseq]
    field_simp
    ring

lemma pathQ_congr (T : ℝ) (m : ℕ) (x : ℝ) {y y' : ℕ → ℝ} (h : ∀ j < m, y j = y' j) :
    pathQ T m x y = pathQ T m x y' := by
  have h1 : ∑ j ∈ range m, y j ^ 2 = ∑ j ∈ range m, y' j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  have h2 : ∑ j ∈ range (m - 1), y j * y (j + 1) = ∑ j ∈ range (m - 1), y' j * y' (j + 1) :=
    Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.mp hj
      rw [h j (by omega), h (j + 1) (by omega)]
  unfold pathQ
  rw [h1, h2]
  split_ifs with hm
  · rw [h 0 hm]
  · rfl

/-! ### The graph `B_ℓ` -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `B_ℓ`: the gadget `B` with a path of `ℓ` new vertices hanging at each port; the path at
port `k` is `p_k – (k,0) – (k,1) – ⋯ – (k,ℓ-1)`, all edges positive. -/
def Bl (A : V → V → ℤ) (p : Fin 3 → V) (ℓ : ℕ) :
    V ⊕ (Fin 3 × Fin ℓ) → V ⊕ (Fin 3 × Fin ℓ) → ℤ
  | .inl a, .inl b => A a b
  | .inl a, .inr kj => if a = p kj.1 ∧ kj.2.val = 0 then 1 else 0
  | .inr kj, .inl a => if a = p kj.1 ∧ kj.2.val = 0 then 1 else 0
  | .inr kj, .inr kj' => if kj.1 = kj'.1 ∧ (kj.2.val + 1 = kj'.2.val ∨ kj'.2.val + 1 = kj.2.val)
      then 1 else 0

lemma Bl_signed (A : V → V → ℤ) (hA : IsSigned A) (p : Fin 3 → V) (ℓ : ℕ) :
    IsSigned (Bl A p ℓ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | ⟨k, j⟩) (b | ⟨k', j'⟩) <;> simp only [Bl]
    · exact hA.1 a b
    · split_ifs <;> simp_all <;> omega
  · rintro (a | ⟨k, j⟩) <;> simp [Bl, hA.2.1]
  · rintro (a | ⟨k, j⟩) (b | ⟨k', j'⟩) <;> simp only [Bl]
    · exact hA.2.2 a b
    all_goals split_ifs <;> simp

/-- Restriction of `z` to the path at port `k`, as a sequence. -/
noncomputable def pathVals {ℓ : ℕ} (z : V ⊕ (Fin 3 × Fin ℓ) → ℝ) (k : Fin 3) : ℕ → ℝ :=
  fun j => if h : j < ℓ then z (.inr (k, ⟨j, h⟩)) else 0

lemma sum_range_pred (ℓ : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range ℓ, (if j + 1 < ℓ then f j else 0) = ∑ j ∈ range (ℓ - 1), f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp; omega

lemma qf_Bl (A : V → V → ℤ) (p : Fin 3 → V) (ℓ : ℕ) (T : ℝ) (z : V ⊕ (Fin 3 × Fin ℓ) → ℝ) :
    qf (fun a b => (Bl A p ℓ a b : ℝ)) z + T * ∑ a, z a ^ 2 =
      (qf (fun a b => (A a b : ℝ)) (fun a => z (.inl a)) + T * ∑ a, z (.inl a) ^ 2) +
        ∑ k, pathQ T ℓ (z (.inl (p k))) (pathVals z k) := by
  have hz : ∀ k (i : Fin ℓ), z (.inr (k, i)) = pathVals z k i := by
    intro k i; simp [pathVals, i.isLt]
  -- the four blocks
  have hB2 : ∑ a : V, ∑ kj : Fin 3 × Fin ℓ, z (.inl a) *
      ((if a = p kj.1 ∧ kj.2.val = 0 then 1 else 0 : ℤ) : ℝ) * z (.inr kj) =
      ∑ k, (if 0 < ℓ then z (.inl (p k)) * pathVals z k 0 else 0) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∀ i : Fin ℓ, ∑ a : V, z (.inl a) *
        ((if a = p k ∧ i.val = 0 then 1 else 0 : ℤ) : ℝ) * z (.inr (k, i)) =
        if i.val = 0 then z (.inl (p k)) * pathVals z k i.val else 0 := by
      intro i
      rw [hz]
      by_cases hi : i.val = 0
      · simp [hi]
      · simp [hi]
    simp only [this]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = 0 then z (.inl (p k)) * pathVals z k j else 0),
      Finset.sum_ite_eq']
    simp
  have hB3 : ∑ kj : Fin 3 × Fin ℓ, ∑ a : V, z (.inr kj) *
      ((if a = p kj.1 ∧ kj.2.val = 0 then 1 else 0 : ℤ) : ℝ) * z (.inl a) =
      ∑ k, (if 0 < ℓ then z (.inl (p k)) * pathVals z k 0 else 0) := by
    rw [← hB2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun kj _ => by ring
  have hB4 : ∑ kj : Fin 3 × Fin ℓ, ∑ kj' : Fin 3 × Fin ℓ, z (.inr kj) *
      ((if kj.1 = kj'.1 ∧ (kj.2.val + 1 = kj'.2.val ∨ kj'.2.val + 1 = kj.2.val) then 1 else 0 : ℤ)
        : ℝ) * z (.inr kj') =
      ∑ k, 2 * ∑ j ∈ range (ℓ - 1), pathVals z k j * pathVals z k (j + 1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner : ∀ i : Fin ℓ, ∑ kj' : Fin 3 × Fin ℓ, z (.inr (k, i)) *
        ((if k = kj'.1 ∧ (i.val + 1 = kj'.2.val ∨ kj'.2.val + 1 = i.val) then 1 else 0 : ℤ) : ℝ) *
          z (.inr kj') =
        ∑ j' ∈ range ℓ, pathVals z k i * ((if j' = i.val + 1 then 1 else 0) +
          (if i.val = j' + 1 then 1 else 0)) * pathVals z k j' := by
      intro i
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
      · rw [← Fin.sum_univ_eq_sum_range (fun j' => pathVals z k i * ((if j' = i.val + 1 then 1 else 0) +
          (if i.val = j' + 1 then 1 else 0)) * pathVals z k j')]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [hz, hz]
        simp only [true_and]
        split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun i' _ => ?_
        simp [Ne.symm hk']
      · simp
    simp only [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun j => ∑ j' ∈ range ℓ, pathVals z k j *
      ((if j' = j + 1 then 1 else 0) + (if j = j' + 1 then 1 else 0)) * pathVals z k j')]
    simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul]
    rw [Finset.sum_comm (f := fun j j' => if j = j' + 1 then pathVals z k j * pathVals z k j' else 0)]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_range]
    rw [sum_range_pred ℓ (fun j => pathVals z k j * pathVals z k (j + 1)),
      sum_range_pred ℓ (fun j => pathVals z k (j + 1) * pathVals z k j)]
    rw [two_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hS : ∑ kj : Fin 3 × Fin ℓ, z (.inr kj) ^ 2 = ∑ k, ∑ j ∈ range ℓ, pathVals z k j ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hz]
    exact Fin.sum_univ_eq_sum_range (fun j => pathVals z k j ^ 2) ℓ
  unfold qf
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Bl, Finset.sum_add_distrib]
  rw [hB2, hB3, hB4, hS]
  unfold pathQ
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have e : ∀ k, (if 0 < ℓ then 2 * z (.inl (p k)) * pathVals z k 0 else 0) =
      (if 0 < ℓ then z (.inl (p k)) * pathVals z k 0 else 0) +
      (if 0 < ℓ then z (.inl (p k)) * pathVals z k 0 else 0) := by
    intro k; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  ring


lemma sum_range_p (p : Fin 3 → V) (hp : Function.Injective p) (x : V → ℝ) :
    ∑ i, (if i ∈ Set.range p then x i ^ 2 else 0) = ∑ k, x (p k) ^ 2 := by
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun i => i ∈ Set.range p) = Finset.univ.image p := by
    ext i; simp
  rw [this, Finset.sum_image (fun a _ b _ h => hp h)]

/-- **Fact (i)** of the proof of `thm:barrier`: if `T > 2` and `g_B(T) > 0` then
`λ_min(B_ℓ) > -T` for every `ℓ`. -/
theorem fact_i (A : V → V → ℤ) (p : Fin 3 → V) (hp : Function.Injective p) {T : ℝ} (hT : 2 < T)
    (hg : gPos A p T) (ℓ : ℕ) : -T < lminZ (Bl A p ℓ) := by
  have : Nonempty (V ⊕ (Fin 3 × Fin ℓ)) := ⟨.inl (p 0)⟩
  unfold lminZ
  rw [lt_lmin_iff]
  intro z hz
  rw [qf_Bl]
  set x : V → ℝ := fun a => z (.inl a) with hx
  have hpath : ∀ k, -rT T * x (p k) ^ 2 ≤ pathQ T ℓ (x (p k)) (pathVals z k) := by
    intro k
    have h1 := pathQ_lower hT.le ℓ (x (p k)) (pathVals z k)
    have h2 := cseq_le_rT hT ℓ
    nlinarith [sq_nonneg (x (p k))]
  have hsum : -rT T * ∑ k, x (p k) ^ 2 ≤ ∑ k, pathQ T ℓ (x (p k)) (pathVals z k) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hpath k
  by_cases hx0 : x = 0
  · -- all the weight is on the paths
    have hQx : qf (fun a b => (A a b : ℝ)) x + T * ∑ a, x a ^ 2 = 0 := by
      rw [hx0]; simp [qf]
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hz
    rcases w with a | ⟨k, i⟩
    · exfalso; apply hw; have := congrFun hx0 a; simpa [hx] using this
    · have hyi : pathVals z k i ≠ 0 := by simpa [pathVals, i.isLt] using hw
      have hcoer : ∀ k', (T - 2) * ∑ j ∈ range ℓ, pathVals z k' j ^ 2 ≤
          pathQ T ℓ (x (p k')) (pathVals z k') := by
        intro k'
        have := pathQ_coercive hT.le ℓ (x (p k')) (pathVals z k')
        rw [hx0] at this ⊢; simpa using this
      have hpos : 0 < ∑ j ∈ range ℓ, pathVals z k j ^ 2 :=
        lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => pathVals z k j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr i.isLt))
      have hk : (T - 2) * ∑ j ∈ range ℓ, pathVals z k j ^ 2 ≤
          ∑ k', pathQ T ℓ (x (p k')) (pathVals z k') := by
        calc (T - 2) * ∑ j ∈ range ℓ, pathVals z k j ^ 2
            ≤ ∑ k', (T - 2) * ∑ j ∈ range ℓ, pathVals z k' j ^ 2 :=
              Finset.single_le_sum (f := fun k' => (T - 2) * ∑ j ∈ range ℓ, pathVals z k' j ^ 2)
                (fun k' _ => mul_nonneg (by linarith)
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Finset.mem_univ k)
          _ ≤ _ := Finset.sum_le_sum fun k' _ => hcoer k'
      rw [hQx]
      nlinarith
  · have hg' := hg x hx0
    rw [qf_gMat, sum_range_p p hp] at hg'
    linarith

/-- **Fact (ii)** of the proof of `thm:barrier`: if `λ_min(B_ℓ) ≥ -2` for infinitely many `ℓ`,
then `A_B + 2I - D_P ⪰ 0`. -/
theorem fact_ii (A : V → V → ℤ) (hsymm : ∀ i j, A i j = A j i) (p : Fin 3 → V)
    (hp : Function.Injective p) (h : ∀ N : ℕ, ∃ ℓ ≥ N, -2 ≤ lminZ (Bl A p ℓ)) :
    (Matrix.of fun i j => (gadgetG A p i j : ℝ)).PosSemidef := by
  apply psd_of_qf2 A hsymm p
  intro x
  rw [qf_gMat, sum_range_p p hp, rT_two]
  set Q := qf (fun i j => (A i j : ℝ)) x + 2 * ∑ i, x i ^ 2 with hQ
  set SP := ∑ k, x (p k) ^ 2 with hSP
  have hSP0 : 0 ≤ SP := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- for each good `ℓ`: `Q - ℓ/(ℓ+1) SP ≥ 0`
  have hgood : ∀ ℓ : ℕ, -2 ≤ lminZ (Bl A p ℓ) → 0 ≤ Q - (ℓ / (ℓ + 1)) * SP := by
    intro ℓ hℓ
    have : Nonempty (V ⊕ (Fin 3 × Fin ℓ)) := ⟨.inl (p 0)⟩
    have hpsd : ∀ z, 0 ≤ qf (fun a b => (Bl A p ℓ a b : ℝ)) z + 2 * ∑ a, z a ^ 2 := by
      intro z
      by_contra hneg; push Not at hneg
      have := (lmin_lt_iff (fun a b => (Bl A p ℓ a b : ℝ)) 2).mpr ⟨z, hneg⟩
      unfold lminZ at hℓ; linarith
    let z : V ⊕ (Fin 3 × Fin ℓ) → ℝ := Sum.elim x (fun kj => ystar 2 ℓ (x (p kj.1)) kj.2)
    have hpk : ∀ k, pathQ 2 ℓ (z (.inl (p k))) (pathVals z k) = -(ℓ / (ℓ + 1)) * x (p k) ^ 2 := by
      intro k
      rw [pathQ_congr 2 ℓ _ (y' := ystar 2 ℓ (x (p k)))]
      · simp only [z, Sum.elim_inl]
        rw [pathQ_ystar (le_refl 2), cseq_two]
      · intro j hj; simp [pathVals, hj, z]
    have e2 : ∑ k, pathQ 2 ℓ (z (.inl (p k))) (pathVals z k) = -((ℓ : ℝ) / (ℓ + 1)) * SP := by
      rw [Finset.sum_congr rfl (fun k _ => hpk k), hSP, Finset.mul_sum]
    have := hpsd z
    rw [qf_Bl, e2] at this
    simp only [z, Sum.elim_inl] at this
    linarith
  by_contra hneg; push Not at hneg
  set δ := SP - Q with hδ
  have hδpos : 0 < δ := by linarith
  obtain ⟨ℓ, hℓN, hℓ⟩ := h (⌈SP / δ⌉₊)
  have hl := hgood ℓ hℓ
  have hℓ' : SP / δ ≤ ℓ := le_trans (Nat.le_ceil _) (by exact_mod_cast hℓN)
  have hℓpos : (0 : ℝ) < ℓ + 1 := by positivity
  have h1 : SP < δ * (ℓ + 1) := by
    rw [div_le_iff₀ hδpos] at hℓ'; nlinarith
  have h2 : (ℓ / (ℓ + 1) : ℝ) * SP = SP - SP / (ℓ + 1) := by field_simp; ring
  have h3 : SP / (ℓ + 1) < δ := by rw [div_lt_iff₀ hℓpos]; linarith
  rw [h2] at hl
  linarith

/-- **`thm:barrier`, first sentence** (signed gadgets), under Vijayakumar's theorem: every rigid
gadget `B` has `T_B ≥ τ₀`, where `τ₀ = tau0 ∈ (2, 2.0066)` is the constant of `prop:gap`. -/
theorem thm_barrier_signed (hV : VijHyp) (V : Type) [Fintype V] [DecidableEq V]
    (A : V → V → ℤ) (hA : IsSigned A) (p : Fin 3 → V) (hp : Function.Injective p)
    (hconn : (SimpleGraph.fromRel fun i j => A i j ≠ 0).Connected) (hrig : IsRigid A p) :
    tau0 ≤ thresh A p := by
  by_contra hlt; push Not at hlt
  have hne : {T | 2 < T ∧ gPos A p T}.Nonempty := ⟨Fintype.card V + 3, by
    refine ⟨by have : (0 : ℝ) ≤ Fintype.card V := by positivity
               linarith, gPos_large A hA.2.2 p (by linarith)⟩⟩
  obtain ⟨T, ⟨hT2, hgT⟩, hTlt⟩ := exists_lt_of_csInf_lt hne hlt
  have hgap := (tau0_spec hV).2.1
  have hall : ∀ ℓ : ℕ, -2 ≤ lminZ (Bl A p ℓ) := by
    intro ℓ
    have h1 := fact_i A p hp hT2 hgT ℓ
    exact hgap _ (Bl A p ℓ) (Bl_signed A hA p ℓ) (by linarith)
  have hpsd := fact_ii A hA.1 p hp fun N => ⟨N, le_refl N, hall N⟩
  exact prop_two A hA.1 hA.2.1 hA.2.2 p hp hconn hpsd hrig

/-- Theorem E, signed part: there is `τ₀ ∈ (2, 2.0066)` (the constant of `prop:gap`) such that
every rigid signed gadget has `T_B ≥ τ₀`. -/
theorem thmE_signed (hV : VijHyp) : ∃ τ₀ : ℝ, 2 < τ₀ ∧ τ₀ < 20066 / 10000 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → V → ℤ), IsSigned A →
      ∀ p : Fin 3 → V, Function.Injective p →
      (SimpleGraph.fromRel fun i j => A i j ≠ 0).Connected → IsRigid A p → τ₀ ≤ thresh A p :=
  ⟨tau0, (tau0_spec hV).1, (tau0_spec hV).2.2,
    fun V _ _ A hA p hp hconn hrig => thm_barrier_signed hV V A hA p hp hconn hrig⟩

end IsingMinusTwo.Barrier

#print axioms IsingMinusTwo.Barrier.fact_i
#print axioms IsingMinusTwo.Barrier.fact_ii
#print axioms IsingMinusTwo.Barrier.thm_barrier_signed
#print axioms IsingMinusTwo.Barrier.thmE_signed
