import ThreeStateMaxPlus.OrdinaryRadius
import Mathlib.Data.Fin.VecNotation

/-!
The mass of a word is one if it is valid and at least two otherwise. The
halting problem then controls the lower spectral radius of nonnegative
dyadic matrices of size three.
-/

open Relation Encodable
open Nat.Partrec Nat.Partrec.Code
open scoped Classical
noncomputable section

namespace GMachine.Ordinary
open GMachine.Tropical

def pw (z : ℤ) : ℝ := (16:ℝ)^z
theorem pw_pos (z : ℤ) : 0 < pw z := by unfold pw; positivity
theorem pw_add (x y : ℤ) : pw (x+y) = pw x * pw y := zpow_add₀ (by norm_num) _ _
theorem pw_zero : pw 0 = 1 := by simp [pw]

def p3 (x : Row) : ℝ := x 0 * x 1 * x 2

theorem p3_split (x : Row) (a : I) : p3 x = x a * (x (L a) * x (R a)) := by
  fin_cases a <;> simp [p3,L,R] <;> ring

theorem p3_pw (s : Scores) : p3 (fun j => pw (s j)) = pw (mass s) := by
  simp [p3,mass,pw_add]

theorem p3_mul (x y : Row) : p3 (fun j => x j * y j) = p3 x * p3 y := by
  unfold p3; ring

def shift (d : Shape) (p q : ℤ) : Scores := fun j => tone (C d) q j - tone (B d) p j

theorem mass_shift (d : Shape) (p q : ℤ) : mass (shift d p q) = 0 := by
  have h := mass_tone (C d) q
  have h' := mass_tone (B d) p
  unfold mass shift at *
  omega

def unaryMat (D : ℤ) : Mat := fun i j => if i = j then pw (D*slope j) else 0
def gateMat (a : I) (d : Shape) (p q : ℤ) : Mat := fun i j =>
  (if j = B d then (if i = a then 1 else 0) else (if i = a then 0 else 1/2)) * pw (shift d p q j)

theorem unary_act (D : ℤ) (x : Row) (j) :
    Matrix.vecMul x (unaryMat D) j = x j * pw (D*slope j) := by
  simp [Matrix.vecMul,dotProduct,unaryMat]

def mix (a : I) (d : Shape) (x : Row) : Row := fun j =>
  if j = B d then x a else (x (L a) + x (R a))/2

theorem gate_act (a : I) (d : Shape) (p q : ℤ) (x : Row) (j) :
    Matrix.vecMul x (gateMat a d p q) j = mix a d x j * pw (shift d p q j) := by
  unfold Matrix.vecMul dotProduct gateMat mix
  rw [Fin.sum_univ_three]
  by_cases h : j = B d
  · fin_cases a <;> simp [h]
  · fin_cases a <;> simp [h,L,R] <;> ring

theorem p3_mix (a : I) (d : Shape) (x : Row) :
    p3 (mix a d x) = x a * ((x (L a) + x (R a))/2)^2 := by
  rw [p3_split _ (B d)]
  simp only [mix,ite_true,ite_eq_right (l_ne _),ite_eq_right (r_ne _)]
  ring

theorem p3_gate (a : I) (d : Shape) (p q : ℤ) (x : Row) :
    p3 (Matrix.vecMul x (gateMat a d p q)) = x a * ((x (L a) + x (R a))/2)^2 := by
  have : Matrix.vecMul x (gateMat a d p q) = fun j => mix a d x j * pw (shift d p q j) :=
    funext (gate_act a d p q x)
  rw [this,p3_mul,p3_pw,mass_shift,pw_zero,mul_one,p3_mix]

theorem pair_mod (d : Shape) (k y : ℤ) (i j : I) : (3:ℤ) ∣ Tropical.pair d k y i - Tropical.pair d k y j := by
  unfold Tropical.pair tone
  split_ifs <;> omega

/-- Unequal scores differ by at least three, so averaging gains 1024. -/
theorem gap {m n : ℤ} (h3 : (3:ℤ) ∣ m-n) (hn : m ≠ n) :
    1024 * (pw m * pw n) ≤ ((pw m + pw n)/2)^2 := by
  have key {m n : ℤ} (h : n+3 ≤ m) : 1024 * (pw m * pw n) ≤ ((pw m + pw n)/2)^2 := by
    have h1 : pw (n+3) ≤ pw m := zpow_le_zpow_right₀ (by norm_num) h
    rw [pw_add,show pw 3 = 4096 by norm_num [pw]] at h1
    have := pw_pos m
    have := pw_pos n
    nlinarith
  rcases lt_or_gt_of_ne hn with h|h
  · have := key (m := n) (n := m) (by omega)
    rw [mul_comm (pw m),add_comm (pw m)]
    exact this
  · exact key (by omega)

variable {V : Type} [Fintype V]

def letter (E : Edges V) : Alphabet E → Mat
  | Option.none => unaryMat (D V)
  | some (e,a) => gateMat a e.val.2.1.d (code e.val.1 e.val.2.1.a) (code e.val.2.2 e.val.2.1.b)

def left (ι : Scores) : Row := fun j => pw (ι j)
def theta : Row := fun j => if j = 0 then 1/2 else 1/4
def right (τ : Scores) : Row := fun j => theta j * pw (τ j)

theorem mass_tie (a : I) (d : Shape) (p q : ℤ) (x : Scores) (h : tie a x) :
    mass (gate a d p q x) = mass x := by
  have h1 := mass_tone (C d) q
  have h2 := mass_tone (B d) p
  rw [mass_split _ (B d)] at h1 h2
  rw [mass_split x a, mass_split _ (B d)]
  unfold tie at h
  simp only [gate,ite_true,ite_eq_right (l_ne _),ite_eq_right (r_ne _),h,max_self]
  omega

theorem masses (E : Edges V) (o : V × ℤ) (w : List (Alphabet E)) :
    let x := Matrix.vecMul (left (originScores o)) (prod (letter E) w)
    let y := run (act E) w (originScores o)
    (∀ i, 0 < x i) ∧ ((mass y = 0 ∧ x = fun j => pw (y j)) ∨ (0 < mass y ∧ 1024 ≤ p3 x)) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [prod_nil,Matrix.vecMul_one,run_nil]
    exact ⟨fun _ => pw_pos _,.inl ⟨mass_tone _ _,rfl⟩⟩
  | append_singleton w z ih =>
    have inv := invariant E o w
    dsimp only at ih inv ⊢
    rw [prod_append,prod_single,← Matrix.vecMul_vecMul,run_append,
      show run (act E) [z] = act E z from rfl]
    generalize Matrix.vecMul (left (originScores o)) (prod (letter E) w) = x at ih ⊢
    generalize run (act E) w (originScores o) = y at ih inv ⊢
    obtain ⟨hx,hc⟩ := ih
    rcases z with _|⟨e,a⟩
    · change (∀ i, 0 < Matrix.vecMul x (unaryMat (D V)) i) ∧
        ((mass (unary (D V) y) = 0 ∧ Matrix.vecMul x (unaryMat (D V)) = _) ∨
          (0 < mass (unary (D V) y) ∧ 1024 ≤ p3 (Matrix.vecMul x (unaryMat (D V)))))
      have he : Matrix.vecMul x (unaryMat (D V)) = fun j => x j * pw (D V*slope j) :=
        funext (unary_act _ x)
      rw [unary_mass,he]
      refine ⟨fun i => mul_pos (hx i) (pw_pos _),?_⟩
      rcases hc with ⟨hm,rfl⟩|⟨hm,hp⟩
      · exact .inl ⟨hm,funext fun j => (pw_add _ _).symm⟩
      · refine .inr ⟨hm,?_⟩
        rw [p3_mul,p3_pw,show mass (fun j => D V*slope j) = 0 by simp [mass,slope]; ring,
          pw_zero,mul_one]
        exact hp
    · let d := e.val.2.1.d
      let p := code e.val.1 e.val.2.1.a
      let q := code e.val.2.2 e.val.2.1.b
      change (∀ i, 0 < Matrix.vecMul x (gateMat a d p q) i) ∧
        ((mass (gate a d p q y) = 0 ∧ Matrix.vecMul x (gateMat a d p q) = _) ∨
          (0 < mass (gate a d p q y) ∧ 1024 ≤ p3 (Matrix.vecMul x (gateMat a d p q))))
      obtain ⟨hmono,htie⟩ := gate_mass a d p q y
      refine ⟨fun i => ?_,?_⟩
      · rw [gate_act]
        refine mul_pos ?_ (pw_pos _)
        unfold mix
        split
        · exact hx a
        · have := hx (L a)
          have := hx (R a)
          positivity
      · rcases hc with ⟨hm,rfl⟩|⟨hm,hp⟩
        · by_cases ht : tie a y
          · refine .inl ⟨(mass_tie a d p q y ht).trans hm,funext fun j => ?_⟩
            rw [gate_act]
            change mix a d (fun j => pw (y j)) j * pw (shift d p q j) = pw (gate a d p q y j)
            unfold tie at ht
            unfold mix gate
            simp only [ht,max_self]
            rw [pw_add]
            split
            · rfl
            · unfold shift; ring
          · refine .inr ⟨?_,?_⟩
            · by_contra hn
              exact ht (htie (by omega))
            · rw [p3_gate]
              obtain ⟨f,_,hf⟩ := inv.2 hm
              have h3 : (3:ℤ) ∣ y (L a) - y (R a) := by rw [hf]; exact pair_mod _ _ _ _ _
              have hg := gap h3 ht
              have hh : p3 (fun j => pw (y j)) = 1 := by rw [p3_pw,hm,pw_zero]
              rw [p3_split _ a] at hh
              have := mul_le_mul_of_nonneg_left hg (pw_pos (y a)).le
              nlinarith
        · refine .inr ⟨hm.trans_le hmono,?_⟩
          rw [p3_gate]
          refine hp.trans ?_
          rw [p3_split x a]
          refine mul_le_mul_of_nonneg_left ?_ (hx a).le
          nlinarith [sq_nonneg (x (L a) - x (R a))]

theorem big_sum {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : 1024 ≤ a*b*c) :
    8 ≤ a+b+c := by
  by_contra hn
  push Not at hn
  have h1 : a*b ≤ 8*8 := mul_le_mul (by linarith) (by linarith) hb.le (by norm_num)
  have h2 : a*b*c ≤ 8*8*8 := mul_le_mul h1 (by linarith) hc.le (by norm_num)
  norm_num at h2
  linarith

theorem theta_pos (j : I) : 0 < theta j := by unfold theta; split <;> norm_num

theorem good (E : Edges V) (o t : V × ℤ) :
    Good (letter E) (left (originScores o)) (right (finalWeight t))
      (Valid (act E) (originScores o) (finalWeight t)) := by
  have hf : mass (finalWeight t) = 0 := by
    have := mass_tone 2 (code t.1 t.2)
    unfold mass finalWeight originScores at *
    omega
  refine ⟨?_,fun _ => (pw_pos _).le,fun j => (mul_pos (theta_pos j) (pw_pos _)).le,?_,?_⟩
  · intro z i j
    rcases z with _|⟨e,a⟩
    · change 0 ≤ unaryMat _ i j
      unfold unaryMat
      split
      · exact (pw_pos _).le
      · exact le_rfl
    · change 0 ≤ gateMat _ _ _ _ i j
      unfold gateMat
      refine mul_nonneg ?_ (pw_pos _).le
      split_ifs <;> norm_num
  · intro w hw
    obtain ⟨_,hc⟩ := masses E o w
    unfold score
    generalize Matrix.vecMul (left (originScores o)) (prod (letter E) w) = x at hc ⊢
    unfold Valid at hw
    generalize run (act E) w (originScores o) = y at hc hw
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    rcases hc with ⟨hm,rfl⟩|⟨hm,_⟩
    · unfold mass at hm hf
      have e0 : pw (y 0) * pw (finalWeight t 0) = 1 := by
        rw [← pw_add,show y 0 + finalWeight t 0 = 0 by omega,pw_zero]
      have e1 : pw (y 1) * pw (finalWeight t 1) = 1 := by
        rw [← pw_add,show y 1 + finalWeight t 1 = 0 by omega,pw_zero]
      have e2 : pw (y 2) * pw (finalWeight t 2) = 1 := by
        rw [← pw_add,show y 2 + finalWeight t 2 = 0 by omega,pw_zero]
      simp only [dotProduct,Fin.sum_univ_three,right,theta]
      norm_num
      linarith
    · unfold mass at hm hf
      omega
  · intro w hw
    obtain ⟨hx,hc⟩ := masses E o w
    unfold score
    generalize Matrix.vecMul (left (originScores o)) (prod (letter E) w) = x at hx hc ⊢
    unfold Valid at hw
    generalize run (act E) w (originScores o) = y at hc hw
    have p0 := mul_pos (hx 0) (pw_pos (finalWeight t 0))
    have p1 := mul_pos (hx 1) (pw_pos (finalWeight t 1))
    have p2 := mul_pos (hx 2) (pw_pos (finalWeight t 2))
    have hs : (x 0 * pw (finalWeight t 0) + x 1 * pw (finalWeight t 1) +
        x 2 * pw (finalWeight t 2))/4 ≤ x ⬝ᵥ right (finalWeight t) := by
      simp only [dotProduct,Fin.sum_univ_three,right,theta]
      norm_num
      linarith
    refine le_trans ?_ hs
    have h8 : 8 ≤ x 0 * pw (finalWeight t 0) + x 1 * pw (finalWeight t 1) +
        x 2 * pw (finalWeight t 2) := by
      rcases hc with ⟨hm,rfl⟩|⟨hm,hp⟩
      · push Not at hw
        obtain ⟨j,hj⟩ := hw
        have hj' : 16 ≤ pw (y j) * pw (finalWeight t j) := by
          rw [← pw_add]
          have : pw 1 ≤ pw (y j + finalWeight t j) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          simpa [pw] using this
        have hcase : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
        rcases hcase with rfl|rfl|rfl <;> linarith
      · refine big_sum p0 p1 p2 ?_
        have := p3_mul x (fun j => pw (finalWeight t j))
        rw [p3_pw,hf,pw_zero,mul_one] at this
        unfold p3 at this hp
        linarith
    linarith

def Dyadic (x : ℝ) : Prop := ∃ n k : ℕ, x = n / 2^k

theorem Dyadic.mul {x y : ℝ} (hx : Dyadic x) (hy : Dyadic y) : Dyadic (x*y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a*c,b+d,by push_cast; rw [pow_add]; field_simp⟩

theorem dyadic_pw (z : ℤ) : Dyadic (pw z) := by
  rcases Int.eq_nat_or_neg z with ⟨n,rfl|rfl⟩
  · exact ⟨16^n,0,by simp [pw]⟩
  · refine ⟨1,4*n,?_⟩
    rw [pow_mul]
    simp [pw]
    norm_num

theorem dyadic_half : Dyadic (1/2) := ⟨1,1,by norm_num⟩
theorem dyadic_zero : Dyadic 0 := ⟨0,0,by simp⟩
theorem dyadic_one : Dyadic 1 := ⟨1,0,by simp⟩

theorem dyadic_full (E : Edges V) (ι τ : Scores) (z) (i j) :
    Dyadic (full (letter E) (left ι) (right τ) z i j) := by
  rcases z with _|_|_|⟨e,a⟩
  · change Dyadic ((1/2:ℝ) * (right τ i * left ι j))
    refine dyadic_half.mul (.mul (.mul ?_ (dyadic_pw _)) (dyadic_pw _))
    unfold theta
    split
    · exact dyadic_half
    · exact ⟨1,2,by norm_num⟩
  · change Dyadic ((1:Mat) i j)
    rw [Matrix.one_apply]
    split
    · exact dyadic_one
    · exact dyadic_zero
  · change Dyadic (unaryMat _ i j)
    unfold unaryMat
    split
    · exact dyadic_pw _
    · exact dyadic_zero
  · change Dyadic (gateMat _ _ _ _ i j)
    unfold gateMat
    refine .mul ?_ (dyadic_pw _)
    split_ifs
    · exact dyadic_one
    · exact dyadic_zero
    · exact dyadic_zero
    · exact dyadic_half

/-- Only the matrix with index none depends on the input. -/
theorem lower_family :
    ∃ (A : Type) (_ : Fintype A) (W : A → Mat) (β : Row) (h : ℕ → ℕ),
      Primrec h ∧
      (∀ n z i j, Dyadic (full W (left (tone 2 (h n))) β z i j)) ∧
      ∀ c : Code,
        (¬(eval c 0).Dom → LowerRadius (full W (left (tone 2 (h (encode c)))) β) 1) ∧
        ((eval c 0).Dom → ∃ L : ℕ,
          LowerRadius (full W (left (tone 2 (h (encode c)))) β) (2^(-1/((L:ℝ)+1)))) := by
  obtain ⟨r,hr,hd⟩ := one_universal
  obtain ⟨V,hV,E,s,t,_,hg,h⟩ := targetGraph hr
  let _ : Fintype V := hV
  refine ⟨Alphabet E,inferInstance,letter E,right (finalWeight (t,2)),fun n => number s (seed n),
    number_prim s,fun n z i j => dyadic_full E _ _ z i j,fun c => ?_⟩
  rw [number_code]
  have hv := (graph_valid E (s,seed (encode c)) (t,2) hg).trans ((hd c).trans (h _)).symm
  have hgood := good E (s,seed (encode c)) (t,2)
  constructor
  · intro hc
    exact lower_none hgood fun w hw => hc (hv.mp ⟨w,hw⟩)
  · intro hc
    obtain ⟨w,hw⟩ := hv.mpr hc
    have hne : ∃ l, ∃ w, Valid (act E) (originScores (s,(seed (encode c):ℤ)))
      (finalWeight (t,2)) w ∧ w.length = l := ⟨_,w,hw,rfl⟩
    exact ⟨Nat.find hne,lower_valid hgood
      ⟨Nat.find_spec hne,fun _ hb => Nat.find_min' hne hb⟩⟩

theorem lower_not_re :
    ∃ (A : Type) (_ : Fintype A) (W : A → Mat) (β : Row) (h : ℕ → ℕ),
      Primrec h ∧ (∀ n z i j, Dyadic (full W (left (tone 2 (h n))) β z i j)) ∧
      ¬ REPred (fun n => ∃ r : ℝ, 1 ≤ r ∧ LowerRadius (full W (left (tone 2 (h n))) β) r) := by
  obtain ⟨A,hA,W,β,h,ph,hdy,H⟩ := lower_family
  refine ⟨A,hA,W,β,h,ph,hdy,fun he => ?_⟩
  have ha := Partrec.comp he (Primrec.encode (α := Code)).to_comp
  refine ComputablePred.halting_problem_not_re 0 (REPred.of_eq ha fun c => ?_)
  constructor
  · rintro ⟨r,hr,hR⟩ hc
    obtain ⟨L,hL⟩ := (H c).2 hc
    have := hR.unique hL
    have hn : (2:ℝ)^(-1/((L:ℝ)+1)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    linarith
  · intro hc
    exact ⟨1,le_rfl,(H c).1 hc⟩

#print axioms masses
#print axioms good
#print axioms lower_family
#print axioms lower_not_re

end GMachine.Ordinary
end
