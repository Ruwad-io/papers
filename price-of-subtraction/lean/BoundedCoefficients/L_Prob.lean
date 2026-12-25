/-
# Part I — the product measure of the negative tests (`app:gap`)

`x : V → Bool`, each coordinate independently `true` with probability `1 - q`.
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Weight of a point. -/
noncomputable def wt (q : ℝ) (x : V → Bool) : ℝ := ∏ v, (if x v then 1 - q else q)

/-- Expectation. -/
noncomputable def Ex (q : ℝ) (f : (V → Bool) → ℝ) : ℝ := ∑ x, wt q x * f x

/-- Probability of an event. -/
noncomputable def Pr (q : ℝ) (P : (V → Bool) → Prop) [DecidablePred P] : ℝ :=
  Ex q (fun x => if P x then 1 else 0)

theorem wt_nonneg {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (x : V → Bool) : 0 ≤ wt q x :=
  prod_nonneg fun v _ => by split_ifs <;> linarith

theorem Ex_prod (q : ℝ) (g : V → Bool → ℝ) :
    Ex q (fun x => ∏ v, g v (x v)) = ∏ v, ((1 - q) * g v true + q * g v false) := by
  unfold Ex wt
  have := Fintype.prod_sum (fun (v : V) (b : Bool) => (if b then 1 - q else q) * g v b)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this
  rw [this]
  exact sum_congr rfl fun x _ => by rw [← prod_mul_distrib]

theorem Ex_add (q : ℝ) (f g : (V → Bool) → ℝ) : Ex q (fun x => f x + g x) = Ex q f + Ex q g := by
  simp [Ex, mul_add, sum_add_distrib]

theorem Ex_smul (q c : ℝ) (f : (V → Bool) → ℝ) : Ex q (fun x => c * f x) = c * Ex q f := by
  simp [Ex, mul_sum]; exact sum_congr rfl fun x _ => by ring

theorem Ex_sum {ι : Type*} (q : ℝ) (s : Finset ι) (f : ι → (V → Bool) → ℝ) :
    Ex q (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, Ex q (f i) := by
  simp only [Ex, mul_sum]; exact sum_comm

theorem Ex_mono {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {f g : (V → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    Ex q f ≤ Ex q g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (wt_nonneg hq hq1 x)

theorem Ex_one (q : ℝ) : Ex q (fun _ : V → Bool => (1 : ℝ)) = 1 := by
  have := Ex_prod (V := V) q (fun _ _ => 1)
  simp only [prod_const_one, mul_one] at this
  rw [this]; simp

theorem Pr_mono {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {P Q : (V → Bool) → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x → Q x) :
    Pr q P ≤ Pr q Q := by
  unfold Pr
  refine Ex_mono hq hq1 fun x => ?_
  by_cases hP : P x
  · simp [hP, h x hP]
  · simp only [hP, if_false]; split_ifs <;> norm_num

theorem Pr_nonneg {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (P : (V → Bool) → Prop) [DecidablePred P] : 0 ≤ Pr q P := by
  unfold Pr Ex
  exact sum_nonneg fun x _ => mul_nonneg (wt_nonneg hq hq1 x) (by dsimp only; split_ifs <;> norm_num)

theorem Pr_le_one {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (P : (V → Bool) → Prop) [DecidablePred P] : Pr q P ≤ 1 := by
  rw [← Ex_one (V := V) q]; unfold Pr
  exact Ex_mono hq hq1 fun x => by split_ifs <;> norm_num

/-- Union bound. -/
theorem Pr_biUnion_le {ι : Type*} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : Finset ι)
    (P : ι → (V → Bool) → Prop) [∀ i, DecidablePred (P i)] [DecidablePred (fun x => ∃ i ∈ s, P i x)] :
    Pr q (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, Pr q (P i) := by
  unfold Pr
  rw [← Ex_sum]
  refine Ex_mono hq hq1 fun x => ?_
  split_ifs with h
  · obtain ⟨i, hi, hPi⟩ := h
    calc (1 : ℝ) = if P i x then 1 else 0 := by simp [hPi]
      _ ≤ ∑ j ∈ s, if P j x then 1 else 0 :=
        single_le_sum (f := fun j => if P j x then (1 : ℝ) else 0) (fun j _ => by split_ifs <;> norm_num) hi
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- The complement rule. -/
theorem Pr_not (q : ℝ) (P : (V → Bool) → Prop) [DecidablePred P] : Pr q (fun x => ¬ P x) = 1 - Pr q P := by
  rw [← Ex_one (V := V) q]
  unfold Pr
  have : ∀ x, (if ¬ P x then (1 : ℝ) else 0) = 1 + (-1) * (if P x then 1 else 0) := by
    intro x; by_cases h : P x <;> simp [h]
  simp_rw [this]
  rw [Ex_add, Ex_smul]; ring

/-- Indicator of "`x` vanishes on `P`". -/
theorem Pr_allFalse (q : ℝ) (P : Finset V) : Pr q (fun x => ∀ v ∈ P, x v = false) = q ^ P.card := by
  have h1 : ∀ x : V → Bool, (if (∀ v ∈ P, x v = false) then (1 : ℝ) else 0) =
      ∏ v, (if v ∈ P then (if x v then 0 else 1) else 1) := by
    intro x
    by_cases h : ∀ v ∈ P, x v = false
    · rw [if_pos h]; symm
      refine prod_eq_one fun v _ => ?_
      by_cases hv : v ∈ P
      · rw [if_pos hv, h v hv]; rfl
      · rw [if_neg hv]
    · rw [if_neg h]; symm
      push Not at h
      obtain ⟨v, hv, hxv⟩ := h
      exact prod_eq_zero (mem_univ v) (by simp [hv, hxv])
  unfold Pr
  simp_rw [h1]
  refine (Ex_prod q (fun v (b : Bool) => if v ∈ P then (if b = true then (0:ℝ) else 1) else 1)).trans ?_
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ P)]
  have e1 : ∏ v ∈ univ.filter (· ∈ P), ((1 - q) * (if v ∈ P then (if true = true then (0 : ℝ) else 1) else 1) +
      q * (if v ∈ P then (if false = true then 0 else 1) else 1)) = ∏ v ∈ univ.filter (· ∈ P), q :=
    prod_congr rfl fun v hv => by simp [(mem_filter.1 hv).2]
  have e2 : ∏ v ∈ univ.filter (· ∉ P), ((1 - q) * (if v ∈ P then (if true = true then (0 : ℝ) else 1) else 1) +
      q * (if v ∈ P then (if false = true then 0 else 1) else 1)) = ∏ v ∈ univ.filter (· ∉ P), 1 :=
    prod_congr rfl fun v hv => by simp [(mem_filter.1 hv).2]
  rw [e1, e2, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

/-- Independence of disjoint blocks: `Pr(∀ i ∈ s, x ≢ 0 on P_i) = ∏_{i∈s} (1 - q^{|P_i|})`. -/
theorem Pr_allBlocksHit {ι : Type*} [DecidableEq ι] (q : ℝ) (s : Finset ι) (P : ι → Finset V)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j)) :
    Pr q (fun x => ∀ i ∈ s, ∃ v ∈ P i, x v = true) = ∏ i ∈ s, (1 - q ^ (P i).card) := by
  -- `Y_i(x) = [x ≡ 0 on P_i]`
  let Y : ι → (V → Bool) → ℝ := fun i x => if (∀ v ∈ P i, x v = false) then 1 else 0
  have hY : ∀ x, (if (∀ i ∈ s, ∃ v ∈ P i, x v = true) then (1 : ℝ) else 0) = ∏ i ∈ s, (1 - Y i x) := by
    intro x
    by_cases h : ∀ i ∈ s, ∃ v ∈ P i, x v = true
    · rw [if_pos h]; symm
      refine prod_eq_one fun i hi => ?_
      obtain ⟨v, hv, hxv⟩ := h i hi
      have : ¬ ∀ v ∈ P i, x v = false := fun h' => by simp [h' v hv] at hxv
      show 1 - (if (∀ v ∈ P i, x v = false) then (1:ℝ) else 0) = 1
      rw [if_neg this]; ring
    · rw [if_neg h]; symm
      push Not at h
      obtain ⟨i, hi, h'⟩ := h
      refine prod_eq_zero hi ?_
      have : ∀ v ∈ P i, x v = false := fun v hv => by simpa using h' v hv
      show 1 - (if (∀ v ∈ P i, x v = false) then (1:ℝ) else 0) = 0
      rw [if_pos this]; ring
  -- product of `Y_i` over a subfamily
  have hprodY : ∀ t ⊆ s, ∀ x, ∏ i ∈ t, Y i x = if (∀ v ∈ t.biUnion P, x v = false) then 1 else 0 := by
    intro t _ x
    by_cases h : ∀ v ∈ t.biUnion P, x v = false
    · rw [if_pos h]
      exact prod_eq_one fun i hi => by
        show (if (∀ v ∈ P i, x v = false) then (1:ℝ) else 0) = 1
        rw [if_pos fun v hv => h v (mem_biUnion.2 ⟨i, hi, hv⟩)]
    · rw [if_neg h]
      push Not at h
      obtain ⟨v, hv, hxv⟩ := h
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
      refine prod_eq_zero hi ?_
      show (if (∀ v ∈ P i, x v = false) then (1:ℝ) else 0) = 0
      rw [if_neg]; push Not; exact ⟨v, hvi, hxv⟩
  have hcardU : ∀ t ⊆ s, (t.biUnion P).card = ∑ i ∈ t, (P i).card := by
    intro t ht
    exact card_biUnion fun i hi j hj hij => hdisj i (ht hi) j (ht hj) hij
  unfold Pr
  simp_rw [hY]
  have hexp : ∀ x, ∏ i ∈ s, (1 - Y i x) = ∑ t ∈ s.powerset, (-1) ^ t.card * ∏ i ∈ t, Y i x := by
    intro x
    have := prod_add (fun i => -Y i x) (fun _ => (1 : ℝ)) s
    simp only [prod_const_one, mul_one] at this
    rw [show ∏ i ∈ s, (1 - Y i x) = ∏ i ∈ s, (-Y i x + 1) from prod_congr rfl fun i _ => by ring, this]
    refine sum_congr rfl fun t _ => ?_
    rw [show ∏ i ∈ t, -Y i x = ∏ i ∈ t, ((-1) * Y i x) from prod_congr rfl fun i _ => by ring,
      prod_mul_distrib, prod_const]
  simp_rw [hexp]
  rw [Ex_sum]
  have hterm : ∀ t ∈ s.powerset, Ex q (fun x => (-1) ^ t.card * ∏ i ∈ t, Y i x) = ∏ i ∈ t, (-q ^ (P i).card) := by
    intro t ht
    rw [mem_powerset] at ht
    rw [Ex_smul]
    have : Ex q (fun x => ∏ i ∈ t, Y i x) = q ^ ∑ i ∈ t, (P i).card := by
      have h2 := Pr_allFalse (V := V) q (t.biUnion P)
      unfold Pr at h2
      rw [hcardU t ht] at h2
      rw [← h2]
      congr 1; funext x; rw [hprodY t ht x]
    rw [this, prod_neg, prod_pow_eq_pow_sum]
  rw [sum_congr rfl hterm]
  have := prod_add (fun i => -q ^ (P i).card) (fun _ => (1 : ℝ)) s
  simp only [prod_const_one, mul_one] at this
  rw [← this]
  exact prod_congr rfl fun i _ => by ring

/-- Exponential Markov bound: `Pr(K ≤ #{v : x v = false}) · 2^K ≤ (1 + q)^{|V|}`. -/
theorem Pr_manyFalse {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (K : ℕ) :
    Pr q (fun x : V → Bool => K ≤ (univ.filter (fun v => x v = false)).card) * 2 ^ K ≤ (1 + q) ^ Fintype.card V := by
  have hE : Ex q (fun x : V → Bool => ∏ v : V, (if x v then (1 : ℝ) else 2)) = (1 + q) ^ Fintype.card V := by
    refine (Ex_prod q (fun _ (b : Bool) => if b = true then (1:ℝ) else 2)).trans ?_
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [prod_const, card_univ]; congr 1; ring
  rw [← hE]
  unfold Pr
  rw [mul_comm, ← Ex_smul]
  refine Ex_mono hq hq1 fun x => ?_
  have hp : ∏ v, (if x v then (1 : ℝ) else 2) = 2 ^ (univ.filter (fun v => x v = false)).card := by
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 2
  rw [hp]
  split_ifs with h
  · rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) h
  · rw [mul_zero]; positivity

end BoundedCoefficients

#print axioms BoundedCoefficients.Pr_manyFalse
