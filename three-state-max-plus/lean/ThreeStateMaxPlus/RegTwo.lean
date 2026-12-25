import ThreeStateMaxPlus.Register
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
Register i is the exponent of the i-th prime number in the first counter. The second counter
serves as temporary memory and returns to zero at each exit. The generated relations describe
all finite executions, including those that block.
-/

noncomputable section

namespace GMachine

open Relation

private def primeR (i : ℕ) := Nat.nth Nat.Prime i

private theorem primeR_prime (i : ℕ) : (primeR i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem primeR_inj : Function.Injective primeR :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

def baseR : ℕ := primeR 0

theorem baseR_eq_two : baseR = 2 := Nat.nth_prime_zero_eq_two

private def codeR (s : Store) := s.prod fun i n => primeR i ^ n

def encodeR (s : Store) : ℕ × ℕ := (codeR s, 0)

theorem encodeR_start (n : ℕ) : encodeR (start n) = (baseR ^ n, 0) := by
  unfold encodeR codeR start baseR
  rw [Finsupp.prod_single_index (h := fun a k => primeR a ^ k) (pow_zero _)]

private theorem codeR_inc (s : Store) (i : ℕ) :
    codeR (s + unitR i) = primeR i * codeR s := by
  unfold codeR unitR
  rw [Finsupp.prod_add_index' (fun a => pow_zero (primeR a)) (fun a b c => pow_add (primeR a) b c),
    Finsupp.prod_single_index (h := fun a k => primeR a ^ k) (pow_zero _),
    pow_one, Nat.mul_comm]

private theorem split_reg {s : Store} {i : ℕ} (h : s i ≠ 0) : ∃ t, s = t + unitR i := by
  have hle : unitR i ≤ s := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
  exact ⟨s - unitR i, (tsub_add_cancel_of_le hle).symm⟩

private theorem codeR_dvd (s : Store) (i : ℕ) : primeR i ∣ codeR s ↔ s i ≠ 0 := by
  constructor
  · intro h
    change primeR i ∣ ∏ j ∈ s.support, primeR j ^ s j at h
    obtain ⟨j,hj,hd⟩ := (primeR_prime i).prime.exists_mem_finset_dvd h
    have hij := primeR_inj ((Nat.prime_dvd_prime_iff_eq (primeR_prime i) (primeR_prime j)).mp
      ((primeR_prime i).dvd_of_dvd_pow hd))
    exact Finsupp.mem_support_iff.mp (hij.symm ▸ hj)
  · intro h
    obtain ⟨t,rfl⟩ := split_reg h
    exact ⟨codeR t, codeR_inc t i⟩

namespace Transfers

private abbrev C := ℕ × ℕ

private theorem equiv_gen {r t : Rel C} (h : Gen Two t)
    (e : ∀ x y, t x y ↔ r x y) : Gen Two r := by
  rwa [show r = t by funext x y; exact propext (e x y).symm]

private theorem reverse_gen {r : Rel C} (h : Gen Two r) : Gen Two (fun x y => r y x) := by
  induction h with
  | atom a =>
    cases a with
    | inc₁ => exact .atom .dec₁
    | dec₁ => exact .atom .inc₁
    | inc₂ => exact .atom .dec₂
    | dec₂ => exact .atom .inc₂
    | zero₁ =>
      apply equiv_gen (.atom .zero₁)
      intro x y
      simp [eq_comm]
      grind
    | zero₂ =>
      apply equiv_gen (.atom .zero₂)
      intro x y
      simp [eq_comm]
      grind
  | skip => exact equiv_gen .skip (fun _ _ => eq_comm)
  | zero => exact .zero
  | plus _ _ hr hs => exact .plus hr hs
  | seq _ _ hr hs =>
    apply equiv_gen (.seq hs hr)
    intro x y
    simp only [and_comm]
  | star _ hr => exact equiv_gen (.star hr) (fun _ _ => reflTransGen_swap)


private def drop (d : ℕ) : Rel C := fun x y => x = (y.1+d,y.2)

private theorem drop_gen (d : ℕ) : Gen Two (drop d) := by
  induction d with
  | zero =>
    apply equiv_gen .skip
    intro x y
    simp [drop]
  | succ d ih =>
    apply equiv_gen (.seq (.atom .dec₁) ih)
    intro x y
    simp [drop, Nat.add_assoc]

private def step (a : ℕ) : Rel C := fun x y => x.1 = y.1 + a ∧ y.2 = x.2 + 1

private theorem step_gen (a : ℕ) : Gen Two (step a) := by
  apply equiv_gen (.seq (drop_gen a) (.atom .inc₂))
  rintro ⟨i,j⟩ ⟨u,v⟩
  simp only [drop, step, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k,l⟩,⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨h₃.symm ▸ h₁, h₂.symm ▸ h₄⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨(u,j),⟨rfl,rfl⟩,rfl,rfl⟩

private def steps (a : ℕ) : Rel C :=
  fun x y => ∃ k, x.1 = y.1 + a*k ∧ y.2 = x.2 + k

private theorem steps_gen (a : ℕ) : Gen Two (steps a) := by
  apply equiv_gen (.star (step_gen a))
  intro x y
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,by simp,by simp⟩
    | tail _ hl ih =>
      obtain ⟨k,hk,hk'⟩ := ih
      obtain ⟨hl,hl'⟩ := hl
      refine ⟨k+1,?_,?_⟩
      · rw [Nat.mul_succ]
        omega
      · omega
  · rintro ⟨k,hk,hk'⟩
    induction k generalizing y with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hk hk'
      rw [Prod.ext hk hk'.symm]
    | succ k ih =>
      rw [Nat.mul_succ] at hk
      apply ReflTransGen.tail (b := (y.1 + a, x.2 + k))
      · apply ih
        · simp only
          omega
        · rfl
      · exact ⟨rfl,hk'⟩

/-- Remove d units and then packets of size a until exact exhaustion. The second counter receives
the number of packets. -/
private def pack (a d : ℕ) : Rel C :=
  fun x z => x = (d + a*z.2,0) ∧ z.1 = 0

private theorem pack_gen (a d : ℕ) : Gen Two (pack a d) := by
  apply equiv_gen (.seq (.atom .zero₂) (.seq (drop_gen d) (.seq (steps_gen a) (.atom .zero₁))))
  rintro ⟨i,j⟩ ⟨u,v⟩
  constructor
  · rintro ⟨_,⟨rfl,hj⟩,⟨l,m⟩,he,_,⟨k,hk,hk'⟩,rfl,hu⟩
    simp only [drop, Prod.mk.injEq] at he
    obtain ⟨hi,hm⟩ := he
    simp only at hj hk hk' hu
    subst j m u
    simp only [Nat.zero_add] at hk hk'
    subst v l
    exact ⟨Prod.ext (hi.trans (Nat.add_comm _ _)) rfl,rfl⟩
  · simp only [pack, Prod.mk.injEq]
    rintro ⟨⟨rfl,rfl⟩,rfl⟩
    exact ⟨_,⟨rfl,rfl⟩,(a*v,0),Prod.ext (Nat.add_comm _ _) rfl,(0,v),
      ⟨v,(Nat.zero_add _).symm,(Nat.zero_add _).symm⟩,rfl,rfl⟩

/-- One direct pass and then a return with another packet weight. -/
def span (a b d : ℕ) : Rel C :=
  fun x y => ∃ k, x = (d + a*k,0) ∧ y = (d + b*k,0)

theorem span_gen (a b d : ℕ) : Gen Two (span a b d) := by
  apply equiv_gen (.seq (pack_gen a d) (reverse_gen (pack_gen b d)))
  intro x y
  constructor
  · rintro ⟨z,⟨hx,_⟩,hy,_⟩
    exact ⟨z.2,hx,hy⟩
  · rintro ⟨k,hx,hy⟩
    exact ⟨(0,k),⟨hx,rfl⟩,hy,rfl⟩


private theorem choices (r : ℕ → Rel C) (h : ∀ i, Gen Two (r i)) (n : ℕ) :
    Gen Two (fun x y => ∃ i < n, r i x y) := by
  induction n with
  | zero =>
    apply equiv_gen .zero
    simp
  | succ n ih =>
    apply equiv_gen (.plus ih (h n))
    intro x y
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n, by omega, e⟩
    · rintro ⟨i,hi,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact Or.inl ⟨i,hi,e⟩
      · exact Or.inr e

/-- The union over positive remainders tests nondivisibility and preserves the input exactly. -/
theorem not_dvd_gen (a : ℕ) (ha : 0 < a) :
    Gen Two (fun x y => y = x ∧ x.2 = 0 ∧ ¬ a ∣ x.1) := by
  apply equiv_gen (choices (fun i => span a a (i+1)) (fun _ => span_gen _ _ _) (a-1))
  rintro ⟨u,v⟩ y
  constructor
  · rintro ⟨i,hi,k,hx,hy⟩
    refine ⟨hy.trans hx.symm,(Prod.mk.inj hx).2,?_⟩
    change ¬ a ∣ u
    rw [(Prod.mk.inj hx).1, Nat.dvd_iff_mod_eq_zero, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨rfl,hv,hd⟩
    change v = 0 at hv
    change ¬ a ∣ u at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hu := Nat.mod_lt u ha
    have he : u = u % a - 1 + 1 + a * (u / a) := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_add_div]
    exact ⟨u % a - 1,by omega,u/a,Prod.ext he hv,Prod.ext he hv⟩

end Transfers

theorem erase_two : Gen Two (fun _ y => y = (0,0)) := by
  apply Transfers.equiv_gen (.seq (Transfers.steps_gen 1)
    (.seq (Transfers.reverse_gen (Transfers.steps_gen 0))
      (.seq (.atom .zero₁) (.atom .zero₂))))
  rintro ⟨u,v⟩ y
  constructor
  · rintro ⟨_,_,_,_,_,⟨rfl,h₁⟩,rfl,h₂⟩
    exact Prod.ext h₁ h₂
  · rintro rfl
    exact ⟨(0,v+u),⟨u,by simp,rfl⟩,(0,0),⟨v+u,by simp,by simp⟩,
      (0,0),⟨rfl,rfl⟩,rfl,rfl⟩

private theorem reg_two_step (r : Rel Store) (hr : Reg r) :
    ∃ t, Gen Two t ∧ Sim encodeR r t := by
  cases hr with
  | inc i =>
    refine ⟨_,Transfers.span_gen 1 (primeR i) 0,?_⟩
    intro x z
    constructor
    · rintro ⟨k,hx,hz⟩
      have hk : codeR x = k := by simpa [encodeR] using hx
      exact ⟨_,rfl,by simpa [encodeR,codeR_inc,hk] using hz⟩
    · rintro ⟨_,rfl,rfl⟩
      exact ⟨codeR x,by simp [encodeR],by simp [encodeR,codeR_inc]⟩
  | dec i =>
    refine ⟨_,Transfers.span_gen (primeR i) 1 0,?_⟩
    intro x z
    constructor
    · rintro ⟨k,hx,hz⟩
      have hk : codeR x = primeR i * k := by simpa [encodeR] using hx
      obtain ⟨t,rfl⟩ := split_reg ((codeR_dvd x i).mp ⟨k,hk⟩)
      rw [codeR_inc] at hk
      have htk := Nat.eq_of_mul_eq_mul_left (primeR_prime i).pos hk
      exact ⟨t,rfl,by simpa [encodeR,htk] using hz⟩
    · rintro ⟨t,rfl,rfl⟩
      exact ⟨codeR t,by simp [encodeR,codeR_inc],by simp [encodeR]⟩
  | check i =>
    refine ⟨_,Transfers.not_dvd_gen (primeR i) (primeR_prime i).pos,?_⟩
    intro x z
    simp [encodeR,codeR_dvd,and_comm]

theorem reg_two {r} (h : Gen Reg r) : ∃ t, Gen Two t ∧ Sim encodeR r t :=
  liftGen encodeR reg_two_step h

#print axioms GMachine.encodeR_start
#print axioms GMachine.erase_two
#print axioms GMachine.reg_two

end GMachine
end
