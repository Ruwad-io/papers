import ThreeStateMaxPlus.TropicalRadius
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
The same instances read in ordinary arithmetic. Scores become powers of
sixteen and maxima become averages. For a finite family of nonnegative
matrices of size three, the lower spectral radius is 2^(-1/(L+1)) when a
valid word exists, with L the shortest length, and one otherwise.
-/

open Relation Encodable
open Nat.Partrec Nat.Partrec.Code
open scoped Classical
noncomputable section

namespace GMachine.Ordinary
open GMachine.Tropical

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Row := Fin 3 → ℝ

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {A : Type} {W : A → Mat} {α β : Row} {L : ℕ}

def prod (W : A → Mat) (w : List A) : Mat := (w.map W).prod

@[simp] theorem prod_nil : prod W [] = 1 := rfl
theorem prod_append (u v : List A) : prod W (u++v) = prod W u * prod W v := by simp [prod]
theorem prod_single (a : A) : prod W [a] = W a := by simp [prod]

def score (W : A → Mat) (α β : Row) (w : List A) : ℝ := Matrix.vecMul α (prod W w) ⬝ᵥ β

def jump (α β : Row) : Mat := (1/2:ℝ) • Matrix.vecMulVec β α

/-- Ordinary letters, the identity and the rank-one matrix. -/
def full (W : A → Mat) (α β : Row) : Option (Option A) → Mat
  | some (some a) => W a
  | some Option.none => 1
  | Option.none => jump α β

theorem jump_act (x : Row) : Matrix.vecMul x (jump α β) = ((x ⬝ᵥ β)/2) • α := by
  ext j
  simp [jump,Matrix.vecMul,dotProduct,Matrix.vecMulVec_apply,Fin.sum_univ_three]
  ring

structure Good (W : A → Mat) (α β : Row) (ok : List A → Prop) : Prop where
  mat : ∀ a i j, 0 ≤ W a i j
  row : ∀ i, 0 ≤ α i
  col : ∀ i, 0 ≤ β i
  yes : ∀ w, ok w → score W α β w = 1
  no : ∀ w, ¬ok w → 2 ≤ score W α β w

variable {ok : List A → Prop}

theorem Good.one_le (h : Good W α β ok) (w : List A) : 1 ≤ score W α β w := by
  by_cases hw : ok w
  · exact (h.yes w hw).ge
  · linarith [h.no w hw]

theorem dot_mono {x y : Row} (hβ : ∀ i, 0 ≤ β i) (h : ∀ i, x i ≤ y i) : x ⬝ᵥ β ≤ y ⬝ᵥ β :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hβ i)

theorem act_mono {x y : Row} {P : Mat} (hP : ∀ i j, 0 ≤ P i j) (h : ∀ i, x i ≤ y i) (j) :
    Matrix.vecMul x P j ≤ Matrix.vecMul y P j := by
  unfold Matrix.vecMul dotProduct
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hP i j)

theorem orbit_bound (h : Good W α β ok) (hL : ∀ w, ok w → L ≤ w.length)
    (v : List (Option (Option A))) : ∃ (u : List A) (k : ℕ),
      (L+1)*k + u.length ≤ v.length ∧
      ∀ i, (1/2:ℝ)^k * Matrix.vecMul α (prod W u) i ≤ Matrix.vecMul α (prod (full W α β) v) i := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨[],0,by simp,by simp⟩
  | append_singleton v a ih =>
    obtain ⟨u,k,hk,hu⟩ := ih
    rw [prod_append,prod_single,← Matrix.vecMul_vecMul]
    rcases a with _|_|a
    · have hd : (1/2:ℝ)^k * score W α β u ≤ Matrix.vecMul α (prod (full W α β) v) ⬝ᵥ β := by
        have := dot_mono h.col hu
        refine le_trans (le_of_eq ?_) this
        unfold score dotProduct
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      change ∃ (u : List A) (k : ℕ), _ ∧ ∀ i, _ ≤ Matrix.vecMul _ (jump α β) i
      by_cases hw : ok u
      · refine ⟨[],k+1,?_,fun i => ?_⟩
        · have := hL u hw
          simp only [List.length_nil,List.length_append,List.length_singleton]
          rw [Nat.mul_succ]
          omega
        · rw [jump_act]
          rw [h.yes u hw] at hd
          simp only [prod_nil,Matrix.vecMul_one,Pi.smul_apply,smul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (h.row i)
          rw [pow_succ]
          linarith
      · refine ⟨[],k,by simp; omega,fun i => ?_⟩
        rw [jump_act]
        have hh := mul_le_mul_of_nonneg_left (h.no u hw) (show (0:ℝ) ≤ (1/2)^k by positivity)
        simp only [prod_nil,Matrix.vecMul_one,Pi.smul_apply,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (h.row i)
    · refine ⟨u,k,by simp; omega,fun i => ?_⟩
      change _ ≤ Matrix.vecMul _ (1:Mat) i
      rw [Matrix.vecMul_one]
      exact hu i
    · refine ⟨u++[a],k,by simp; omega,fun i => ?_⟩
      rw [prod_append,prod_single,← Matrix.vecMul_vecMul]
      have := act_mono (h.mat a) hu i
      refine le_trans (le_of_eq ?_) this
      simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_three]
      ring

theorem rep_prod (w : List A) (n : ℕ) : prod W (rep w n) = prod W w ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,prod_append,ih,pow_succ]

theorem entry_norm (P : Mat) (i j) : |P i j| ≤ ‖P‖ := by
  have h := Matrix.linfty_opNNNorm_def P
  have h1 : ‖P i j‖₊ ≤ ∑ j, ‖P i j‖₊ :=
    Finset.single_le_sum (f := fun j => ‖P i j‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
  have h2 : ∑ j, ‖P i j‖₊ ≤ ‖P‖₊ := by
    rw [h]
    exact Finset.le_sup (f := fun i => ∑ j, ‖P i j‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

theorem score_norm (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (P : Mat) :
    Matrix.vecMul α P ⬝ᵥ β ≤ ((∑ i, α i) * (∑ j, β j)) * ‖P‖ := by
  have h (j) : Matrix.vecMul α P j ≤ (∑ i, α i) * ‖P‖ := by
    unfold Matrix.vecMul dotProduct
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (entry_norm P i j)) (hα i)
  calc _ ≤ ∑ j, ((∑ i, α i) * ‖P‖) * β j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (hβ j)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Powers remove a constant factor. -/
theorem absorb {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : ∀ n : ℕ, a^n ≤ c * b^n) : a ≤ b := by
  by_contra hn
  push Not at hn
  have hr : b/a < 1 := (div_lt_one ha).mpr hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul c
  rw [mul_zero] at ht
  have hh : ∀ n : ℕ, 1 ≤ c * (b/a)^n := fun n => by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact h n
  linarith [ge_of_tendsto' ht hh]

def rate (L : ℕ) : ℝ := (2:ℝ)^(-1/((L:ℝ)+1))

theorem rate_pos (L : ℕ) : 0 < rate L := by unfold rate; positivity
theorem rate_le (L : ℕ) : rate L ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
theorem rate_pow (L : ℕ) : rate L ^ (L+1) = 1/2 := by
  unfold rate
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
  have : (-1/((L:ℝ)+1)) * ((L+1:ℕ):ℝ) = -1 := by push_cast; field_simp
  rw [this,Real.rpow_neg_one]; norm_num

theorem norm_lower (h : Good W α β ok) (hL : ∀ w, ok w → L ≤ w.length)
    (w : List (Option (Option A))) : rate L ^ w.length ≤ ‖prod (full W α β) w‖ := by
  apply absorb (c := (∑ i, α i) * (∑ j, β j)) (pow_pos (rate_pos L) _) (norm_nonneg _)
  intro n
  obtain ⟨u,k,hk,hu⟩ := orbit_bound h hL (rep w n)
  rw [rep_length] at hk
  have hd := dot_mono h.col hu
  have he : (fun i => (1/2:ℝ)^k * Matrix.vecMul α (prod W u) i) ⬝ᵥ β =
      (1/2:ℝ)^k * score W α β u := by
    unfold score dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : (1/2:ℝ)^k ≤ (1/2:ℝ)^k * score W α β u :=
    le_mul_of_one_le_right (by positivity) (h.one_le u)
  have h2 : (rate L ^ w.length)^n ≤ (1/2:ℝ)^k := by
    rw [← rate_pow L,← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one (rate_pos L).le (rate_le L) (by
      rw [Nat.mul_comm w.length n]; omega)
  have h3 := score_norm h.row h.col (prod (full W α β) (rep w n))
  rw [rep_prod] at h3 hd
  have h4 : ‖prod (full W α β) w ^ n‖ ≤ ‖prod (full W α β) w‖^n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    · exact norm_pow_le' _ hn
  have hc : 0 ≤ (∑ i, α i) * (∑ j, β j) :=
    mul_nonneg (Finset.sum_nonneg fun i _ => h.row i) (Finset.sum_nonneg fun i _ => h.col i)
  calc _ ≤ (1/2:ℝ)^k * score W α β u := h2.trans h1
    _ ≤ _ := he ▸ hd
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hc

/-- Lower spectral radius, as the infimum of the normalized norms. -/
def LowerRadius {B : Type} (P : B → Mat) (r : ℝ) : Prop :=
  IsGLB {x : ℝ | ∃ w : List B, w ≠ [] ∧ x = ‖prod P w‖ ^ ((1:ℝ)/w.length)} r

theorem root_le {a b : ℝ} {n : ℕ} (hn : n ≠ 0) (ha : 0 ≤ a) (h : a^n ≤ b) :
    a ≤ b^((1:ℝ)/n) := by
  have := Real.rpow_le_rpow (by positivity) h (show 0 ≤ (1:ℝ)/n by positivity)
  rwa [one_div,Real.pow_rpow_inv_natCast ha hn,← one_div] at this

theorem extended_plain (w : List A) :
    prod (full W α β) (w.map (some ∘ some)) = prod W w := by
  unfold prod
  rw [List.map_map]
  rfl

theorem loop_power (h : Good W α β ok) {v : List A} (hv : ok v) (n : ℕ) :
    prod (full W α β) (rep (Option.none :: v.map (some ∘ some)) (n+1)) =
      (1/2:ℝ)^n • (jump α β * prod W v) := by
  have hq : prod (full W α β) (Option.none :: v.map (some ∘ some)) = jump α β * prod W v := by
    rw [show Option.none :: v.map (some ∘ some) = [Option.none] ++ v.map (some ∘ some) from rfl,
      prod_append,prod_single,extended_plain]
    rfl
  rw [rep_prod,hq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih]
    have hs : (jump α β * prod W v) * (jump α β * prod W v) =
        (1/2:ℝ) • (jump α β * prod W v) := by
      have hy := h.yes v hv
      have hm : Matrix.vecMul (Matrix.vecMul α (prod W v)) (jump α β) = (1/2:ℝ) • α := by
        rw [jump_act]
        unfold score at hy
        rw [hy]
      have hj : jump α β * prod W v * jump α β = (1/2:ℝ) • jump α β := by
        unfold jump at hm ⊢
        rw [Matrix.smul_mul,Matrix.vecMulVec_mul,Matrix.smul_mul,Matrix.vecMulVec_mul,hm,
          Matrix.vecMulVec_smul]
      rw [← Matrix.mul_assoc,hj,Matrix.smul_mul]
    rw [Matrix.smul_mul,hs,smul_smul,pow_succ]

theorem lower_valid (h : Good W α β ok)
    (hL : IsLeast {l | ∃ w, ok w ∧ w.length = l} L) :
    LowerRadius (full W α β) (rate L) := by
  constructor
  · rintro x ⟨w,hw,rfl⟩
    exact root_le (by simpa using hw) (rate_pos L).le
      (norm_lower h (fun u hu => hL.2 ⟨u,hu,rfl⟩) w)
  · intro b hb
    obtain ⟨v,hv,hl⟩ := hL.1
    let q := ‖jump α β * prod W v‖
    let c : ℝ := 2*q+1
    have hc : 0 < c := by unfold c; positivity
    have hh (n : ℕ) : b ≤ (c^((1:ℝ)/((n:ℝ)+1)))^((1:ℝ)/(L+1)) * rate L := by
      have hx := hb ⟨rep (Option.none :: v.map (some ∘ some)) (n+1),rep_ne (by simp) n,rfl⟩
      refine hx.trans ?_
      rw [loop_power h hv,norm_smul,rep_length]
      have hlen : (((n+1) * (Option.none :: v.map (some ∘ some)).length : ℕ):ℝ) =
          ((n:ℝ)+1)*(L+1) := by simp [hl]
      rw [hlen]
      have hn : ‖(1/2:ℝ)^n‖ * q ≤ c * (1/2)^(n+1) := by
        rw [Real.norm_of_nonneg (by positivity),pow_succ]
        unfold c
        have : (0:ℝ) < (1/2)^n := by positivity
        nlinarith
      refine (Real.rpow_le_rpow (by positivity) hn (by positivity)).trans (le_of_eq ?_)
      rw [Real.mul_rpow hc.le (by positivity),← Real.rpow_mul hc.le]
      congr 1
      · congr 1; field_simp
      · unfold rate
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),one_div (2:ℝ),
          Real.inv_rpow (by norm_num),← Real.rpow_neg (by norm_num)]
        congr 1
        push_cast
        field_simp
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := (((Real.continuous_const_rpow hc.ne').tendsto 0).comp h1)
    rw [Real.rpow_zero] at h2
    have h3 := h2.rpow_const (p := (1:ℝ)/(L+1)) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h3
    have h4 := h3.mul_const (rate L)
    rw [one_mul] at h4
    exact ge_of_tendsto' h4 hh

theorem lower_none (h : Good W α β ok) (hn : ∀ w, ¬ok w) :
    LowerRadius (full W α β) 1 := by
  constructor
  · rintro x ⟨w,hw,rfl⟩
    have hl : w.length ≠ 0 := by simpa using hw
    refine root_le hl zero_le_one ?_
    rw [one_pow]
    -- a bound for every exponent, applied to all possible lengths
    have hall : ∀ L : ℕ, rate L ^ w.length ≤ ‖prod (full W α β) w‖ :=
      fun L => norm_lower h (fun u hu => (hn u hu).elim) w
    have ht : Filter.Tendsto (fun L : ℕ => rate L ^ w.length) Filter.atTop (nhds 1) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      rw [neg_zero] at h1
      have h2 := ((Real.continuous_const_rpow (two_ne_zero (α := ℝ))).tendsto 0).comp h1
      rw [Real.rpow_zero] at h2
      have h3 := h2.pow w.length
      rw [one_pow] at h3
      refine h3.congr fun L => ?_
      unfold rate
      simp only [Function.comp_apply]
      rw [neg_div]
    exact le_of_tendsto' ht hall
  · intro b hb
    refine hb ⟨[some Option.none],by simp,?_⟩
    rw [prod_single]
    change (1:ℝ) = ‖(1:Mat)‖ ^ _
    simp

#print axioms lower_valid
#print axioms lower_none

end GMachine.Ordinary
end
