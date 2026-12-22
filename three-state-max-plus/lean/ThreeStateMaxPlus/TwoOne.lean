import ThreeStateMaxPlus.Machine
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Two counters on a single integer and the six slopes of the max-plus machine. The simulation
concerns the exact relation between coded inputs and all their outputs, including composition,
choice and star.
-/

namespace GMachine

def encode₂ (x : ℕ × ℕ) : ℤ := 2 ^ x.1 * 9 ^ x.2

theorem encode₂_pos (x : ℕ × ℕ) : 0 < encode₂ x := by
  unfold encode₂
  positivity

theorem encode₂_inc₁ (a b : ℕ) : encode₂ (a+1,b) = 2 * encode₂ (a,b) := by
  simp only [encode₂, pow_succ]
  ring

theorem encode₂_inc₂ (a b : ℕ) : encode₂ (a,b+1) = 9 * encode₂ (a,b) := by
  simp only [encode₂, pow_succ]
  ring

theorem encode₂_zero₁ (a b : ℕ) : ¬ (2 : ℤ) ∣ encode₂ (a,b) ↔ a = 0 := by
  cases a with
  | zero =>
    simp only [encode₂, pow_zero, one_mul, iff_true]
    intro h
    norm_cast at h
    have := Nat.prime_two.dvd_of_dvd_pow h
    omega
  | succ a =>
    rw [encode₂_inc₁]
    simp

theorem encode₂_zero₂ (a b : ℕ) : ¬ (9 : ℤ) ∣ encode₂ (a,b) ↔ b = 0 := by
  cases b with
  | zero =>
    simp only [encode₂, pow_zero, mul_one, iff_true]
    intro h
    norm_cast at h
    have h' : (3 : ℕ) ∣ 2 ^ a := dvd_trans (by decide : (3 : ℕ) ∣ 9) h
    have := Nat.prime_three.dvd_of_dvd_pow h'
    omega
  | succ b =>
    rw [encode₂_inc₂]
    simp

theorem encode₂_injective : Function.Injective encode₂ := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  induction a generalizing c with
  | zero =>
    have hc : c = 0 := (encode₂_zero₁ c d).mp (h ▸ (encode₂_zero₁ 0 b).mpr rfl)
    subst c
    induction b generalizing d with
    | zero =>
      have hd : d = 0 := (encode₂_zero₂ 0 d).mp (h ▸ (encode₂_zero₂ 0 0).mpr rfl)
      subst d
      rfl
    | succ b ih =>
      cases d with
      | zero =>
        have hb := (encode₂_zero₂ 0 (b+1)).mp (h.symm ▸ (encode₂_zero₂ 0 0).mpr rfl)
        omega
      | succ d =>
        rw [encode₂_inc₂, encode₂_inc₂] at h
        have h' := ih (d := d) (by omega)
        exact congrArg (fun p : ℕ × ℕ => (p.1, p.2+1)) h'
  | succ a ih =>
    cases c with
    | zero =>
      have ha := (encode₂_zero₁ (a+1) b).mp (h.symm ▸ (encode₂_zero₁ 0 d).mpr rfl)
      omega
    | succ c =>
      rw [encode₂_inc₁, encode₂_inc₁] at h
      have h' := ih (c := c) (by omega)
      exact congrArg (fun p : ℕ × ℕ => (p.1+1, p.2)) h'

@[simp] theorem encode₂_one (x : ℕ × ℕ) : encode₂ x = 1 ↔ x = (0,0) := by
  rw [← encode₂_injective.eq_iff (a := x) (b := (0,0))]
  simp [encode₂]

namespace Slopes

private theorem eq_gen {r t : Rel ℤ} (h : Gen One t)
    (e : ∀ x y, t x y ↔ r x y) : Gen One r := by
  rwa [show r = t by funext x y; exact propext (e x y).symm]

/-- Multiplication by two, exactly on the positive integers. -/
theorem twice : Gen One (fun x y => 0 < x ∧ y = 2*x) := by
  refine eq_gen (.atom (.basic .aa 1 2)) ?_
  intro x y
  simp only [line, Shape.p, Shape.q]
  constructor
  · rintro ⟨n,hx,hy⟩
    omega
  · intro h
    exact ⟨(x-1).toNat, by omega⟩

/-- Division by two is guarded by divisibility and positivity. -/
theorem half : Gen One (fun x y => 0 < y ∧ x = 2*y) := by
  refine eq_gen (.seq (.atom (.basic .ab 2 (-3))) (.atom (.basic .ca (-3) 1))) ?_
  intro x y
  simp only [line, Shape.p, Shape.q]
  constructor
  · rintro ⟨u,⟨m,hx,hu⟩,⟨n,hu',hy⟩⟩
    omega
  · intro h
    exact ⟨-3*y, ⟨(y-1).toNat, by omega⟩, ⟨(y-1).toNat, by omega⟩⟩

/-- Multiplication by nine, with slopes 2, −3/2, −3. -/
theorem nine : Gen One (fun x y => 0 < x ∧ y = 9*x) := by
  refine eq_gen (.seq twice (.seq (.atom (.basic .ab 2 (-3)))
    (.atom (.basic .ac (-1) 3)))) ?_
  intro x y
  simp only [line, Shape.p, Shape.q]
  constructor
  · rintro ⟨u,hu,v,⟨m,hu',hv⟩,⟨n,hv',hy⟩⟩
    omega
  · intro h
    exact ⟨2*x, ⟨h.1,rfl⟩, -3*x, ⟨(x-1).toNat, by omega⟩,
      ⟨(3*x-1).toNat, by omega⟩⟩

/-- Exact division by nine, with slopes −2/3, −1/3 and then division by two. -/
theorem ninth : Gen One (fun x y => 0 < y ∧ x = 9*y) := by
  refine eq_gen (.seq (.atom (.basic .ba 3 (-2)))
    (.seq (.atom (.basic .ca (-3) 1)) half)) ?_
  intro x y
  simp only [line, Shape.p, Shape.q]
  constructor
  · rintro ⟨u,⟨m,hx,hu⟩,v,⟨n,hu',hv⟩,hv'⟩
    omega
  · intro h
    exact ⟨-6*y, ⟨(3*y-1).toNat, by omega⟩, 2*y,
      ⟨(2*y-1).toNat, by omega⟩, h.1, rfl⟩


/-- A remainder test restores its input exactly. -/
private def residue (k r : ℤ) : Rel ℤ :=
  fun x y => y = x ∧ ∃ n : ℕ, x = r + k*n

private theorem residueTwo (r : ℤ) : Gen One (residue 2 r) := by
  refine eq_gen (.seq (.atom (.basic .ab r (-3)))
    (.seq (.atom (.basic .ca (-3) 1)) (.atom (.basic .aa 1 r)))) ?_
  intro x y
  simp only [line, Shape.p, Shape.q, residue]
  constructor
  · rintro ⟨u,⟨i,hx,hu⟩,v,⟨j,hu',hv⟩,⟨k,hv',hy⟩⟩
    exact ⟨by omega, i, hx⟩
  · rintro ⟨rfl,n,hn⟩
    exact ⟨-3-3*n, ⟨n, by omega⟩, 1+n, ⟨n, by omega⟩, ⟨n, by omega⟩⟩

/-- For x = r + 9 n the three intermediate values are −6−6n, 2+2n and −3−3n. Integrality forces the
converse. -/
private theorem residueNine (r : ℤ) : Gen One (residue 9 r) := by
  refine eq_gen (.seq (.atom (.basic .ba r (-6)))
    (.seq (.atom (.basic .ca (-3) 1))
      (.seq (.atom (.basic .ab 2 (-3))) (.atom (.basic .ac (-3) r))))) ?_
  intro x y
  simp only [line, Shape.p, Shape.q, residue]
  constructor
  · rintro ⟨u,⟨i,hx,hu⟩,v,⟨j,hu',hv⟩,w,⟨k,hv',hw⟩,⟨l,hw',hy⟩⟩
    exact ⟨by omega, k, by omega⟩
  · rintro ⟨rfl,n,hn⟩
    exact ⟨-6-6*n, ⟨3*n, by omega⟩, 2+2*n, ⟨1+2*n, by omega⟩, -3-3*n,
      ⟨n, by omega⟩, ⟨3*n, by omega⟩⟩

private theorem residues (k : ℤ) (h : ∀ r, Gen One (residue k r)) (m : ℕ) :
    Gen One (fun x y => ∃ r : ℕ, 1 ≤ r ∧ r ≤ m ∧ residue k r x y) := by
  induction m with
  | zero =>
    exact eq_gen .zero (fun x y => by
      constructor
      · exact False.elim
      · rintro ⟨r,h1,h2,_⟩
        omega)
  | succ m ih =>
    refine eq_gen (.plus ih (h (m+1 : ℕ))) ?_
    intro x y
    constructor
    · rintro (⟨r,h1,h2,h3⟩|h3)
      · exact ⟨r,h1,by omega,h3⟩
      · exact ⟨m+1,by omega,le_rfl,h3⟩
    · rintro ⟨r,h1,h2,h3⟩
      rcases Nat.eq_or_lt_of_le h2 with rfl|hlt
      · exact Or.inr h3
      · exact Or.inl ⟨r,h1,by omega,h3⟩

theorem notTwo : Gen One (fun x y => y = x ∧ 0 < x ∧ ¬ (2 : ℤ) ∣ x) := by
  refine eq_gen (residues 2 residueTwo 1) ?_
  intro x y
  simp only [residue, Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨r,h1,h2,rfl,n,hn⟩
    omega
  · rintro ⟨he,hx,h⟩
    exact ⟨1,by omega,le_rfl,he,(x/2).toNat,by omega⟩

theorem notNine : Gen One (fun x y => y = x ∧ 0 < x ∧ ¬ (9 : ℤ) ∣ x) := by
  refine eq_gen (residues 9 residueNine 8) ?_
  intro x y
  simp only [residue, Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨r,h1,h2,rfl,n,hn⟩
    omega
  · rintro ⟨he,hx,h⟩
    exact ⟨(x%9).toNat,by omega,by omega,he,(x/9).toNat,by omega⟩

end Slopes

/-- Each instruction is simulated exactly, without any added restriction on the word. -/
theorem two_one_step (r : Rel (ℕ × ℕ)) (hr : Two r) :
    ∃ t, Gen One t ∧ Sim encode₂ r t := by
  cases hr with
  | inc₁ =>
    refine ⟨_, Slopes.twice, ?_⟩
    rintro ⟨a,b⟩ z
    simp [encode₂_pos, encode₂_inc₁]
  | inc₂ =>
    refine ⟨_, Slopes.nine, ?_⟩
    rintro ⟨a,b⟩ z
    simp [encode₂_pos, encode₂_inc₂]
  | dec₁ =>
    refine ⟨_, Slopes.half, ?_⟩
    rintro ⟨a,b⟩ z
    constructor
    · rintro ⟨_,hz⟩
      cases a with
      | zero => exact False.elim ((encode₂_zero₁ 0 b).mpr rfl ⟨z,hz⟩)
      | succ a =>
        rw [encode₂_inc₁] at hz
        exact ⟨(a,b),rfl,by omega⟩
    · rintro ⟨⟨c,d⟩,h,rfl⟩
      exact ⟨encode₂_pos _, h.symm ▸ encode₂_inc₁ c d⟩
  | dec₂ =>
    refine ⟨_, Slopes.ninth, ?_⟩
    rintro ⟨a,b⟩ z
    constructor
    · rintro ⟨_,hz⟩
      cases b with
      | zero => exact False.elim ((encode₂_zero₂ a 0).mpr rfl ⟨z,hz⟩)
      | succ b =>
        rw [encode₂_inc₂] at hz
        exact ⟨(a,b),rfl,by omega⟩
    · rintro ⟨⟨c,d⟩,h,rfl⟩
      exact ⟨encode₂_pos _, h.symm ▸ encode₂_inc₂ c d⟩
  | zero₁ =>
    refine ⟨_, Slopes.notTwo, ?_⟩
    rintro ⟨a,b⟩ z
    simp only [encode₂_zero₁]
    simp [encode₂_pos, and_comm]
  | zero₂ =>
    refine ⟨_, Slopes.notNine, ?_⟩
    rintro ⟨a,b⟩ z
    simp only [encode₂_zero₂]
    simp [encode₂_pos, and_comm]

theorem two_one {r} (h : Gen Two r) : ∃ t, Gen One t ∧ Sim encode₂ r t :=
  liftGen encode₂ two_one_step h

#print axioms GMachine.encode₂_injective
#print axioms GMachine.encode₂_one
#print axioms GMachine.two_one

end GMachine
