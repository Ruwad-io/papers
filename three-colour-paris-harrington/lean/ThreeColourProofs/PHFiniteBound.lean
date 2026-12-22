import ThreeColourProofs.PHFinite

/-! Explicit bounds on the low finite levels used for Ramsey numbers. -/
namespace DescentPH

theorem ff_zero_iter (i x : ℕ) : (ff 0)^[i] x = x+i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, ff_zero, Nat.add_assoc]

theorem ff_one (x : ℕ) : ff 1 x = x + (x+1) := ff_zero_iter (x+1) x

theorem ff_double (i x : ℕ) : (x+1) * 2^i ≤ (ff 1)^[i] x + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ff_one, Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem ff_two (x : ℕ) : (x+1)*2^x ≤ ff 2 x := by
  have h := ff_double (x+1) x
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h
  change _ ≤ (ff 1)^[x+1] x
  have hp : 0 < (x+1)*2^x := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  omega

theorem ff_two_pow (x : ℕ) : 2^x ≤ ff 2 x :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos x)).trans (ff_two x)

theorem ff_two_lin (x : ℕ) : x+(x+1) ≤ ff 2 x := by
  rw [← ff_one]
  exact ff_level (by decide) x

theorem ff_two_iter (x k : ℕ) : x ≤ (ff 2)^[k] x :=
  ff_count 2 x (Nat.zero_le k)

theorem ff_two_exp {t q a d : ℕ} (ht : 1 ≤ t) (ha : a ≤ t) (hq : q ≤ t) (hd : d ≤ t) :
    (a+1)*q^(a^d) ≤ (ff 2)^[4] t := by
  let u := ff 2 t
  let v := ff 2 u
  let w := ff 2 v
  have ht2 : t ≤ 2^t := Nat.lt_two_pow_self.le
  have ht1 : t+1 ≤ 2^(t+1) := Nat.lt_two_pow_self.le
  have hp : t*(t+1) ≤ 2^u := calc
    _ ≤ 2^t*2^(t+1) := Nat.mul_le_mul ht2 ht1
    _ = 2^(t+(t+1)) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (ff_two_lin t)
  have he : t*(a^d) ≤ w := calc
    _ ≤ t*(t^t) := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left ha d).trans (Nat.pow_le_pow_right ht hd))
    _ = t^(t+1) := Nat.pow_succ'.symm
    _ ≤ (2^t)^(t+1) := Nat.pow_le_pow_left ht2 _
    _ = 2^(t*(t+1)) := (Nat.pow_mul ..).symm
    _ ≤ 2^v := Nat.pow_le_pow_right (by decide) (hp.trans (ff_two_pow u))
    _ ≤ _ := ff_two_pow v
  have htw : t ≤ w := ff_two_iter t 3
  have hab : q^(a^d) ≤ 2^w := calc
    _ ≤ (2^t)^(a^d) := Nat.pow_le_pow_left (hq.trans ht2) _
    _ = 2^(t*(a^d)) := (Nat.pow_mul ..).symm
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) he
  exact (Nat.mul_le_mul (Nat.succ_le_succ (ha.trans htw)) hab).trans (ff_two w)

theorem ff_three_margin {x y : ℕ} (hx : 4 ≤ x) (h : y ≤ 2*x+1) :
    10*y ≤ ff 3 x := by
  have h1 := ff_two_lin x
  have h2 := ff_two_lin (ff 2 x)
  have h3 := ff_two_lin (ff 2 (ff 2 x))
  have h4 := ff_two_lin (ff 2 (ff 2 (ff 2 x)))
  have h5 := ff_two_lin (ff 2 (ff 2 (ff 2 (ff 2 x))))
  apply le_trans _ (ff_count 2 x (show 5 ≤ x+1 by omega))
  change 10*y ≤ ff 2 (ff 2 (ff 2 (ff 2 (ff 2 x))))
  omega

theorem ff_four_cap {y x : ℕ} (hx : 4 ≤ x) (h : y ≤ 2*x+1) :
    ff 3 (10*y) ≤ ff 4 x := by
  have hmargin := ff_three_margin hx h
  exact ((ff_mono 3) hmargin).trans (ff_count 3 x (show 2 ≤ x+1 by omega))

end DescentPH
#print axioms DescentPH.ff_two_exp
#print axioms DescentPH.ff_four_cap
