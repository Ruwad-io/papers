import ThreeColourProofs.RamseyUpperLength
import ThreeColourProofs.RamseyUpperDescent

/-!
Numerical control of the cost of the descent. Four iterates of F₂
pay for one arity lift. Two more pay for the number of terms in a label.
-/
namespace GPalette.Upper
open DescentPH GCut
noncomputable section

variable {d q x t u : ℕ}

theorem pairs_le (hq : q+1 ≤ t) (hx : x ≤ t) : pairCost q x ≤ (ff 2)^[4] t := by
  have ht : 1 ≤ t := by omega
  have ht' : 2 ≤ t ∨ t = 1 := by omega
  rcases ht' with ht'|rfl
  · have hpow : (q+1)^(q*x) ≤ (q+1)^(t^2) := by
      rw [Nat.pow_two]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) hx)
    have hpos : 1 ≤ (q+1)^(t^2) := Nat.pow_pos (by omega)
    have h := Nat.le_mul_of_pos_right t hpos
    apply le_trans _ (ff_two_exp (a := t) ht le_rfl hq ht')
    rw [Nat.succ_mul]
    unfold pairCost
    omega
  · have hz : q = 0 := by omega
    subst q
    have := ff_two_lin 1
    apply le_trans _ (ff_count 2 1 (show 1 ≤ 4 by decide))
    simpa [pairCost] using (show 2 ≤ ff 2 1 by omega)

theorem one_lift {R : ℕ → ℕ} (hq : 1 ≤ q) (hq' : q ≤ u)
    (hx : x+1 ≤ u) (hd : d+1 ≤ u) (hR : R x ≤ u+1) :
    allowance R q d 0 x ≤ (ff 2)^[4] u := by
  unfold allowance width
  rw [Nat.sub_zero,← Nat.pow_mul,Nat.mul_comm]
  apply le_trans _ (ff_two_exp (a := u) (by omega) le_rfl hq' hd)
  apply Nat.mul_le_mul hR
  apply Nat.pow_le_pow_right hq
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hx

theorem control_le (hq : 1 ≤ q) (hq' : q+1 ≤ t) (hx : x ≤ t) (hd : d+1 ≤ t) :
    control q d x ≤ (ff 2)^[4*d+8] t := by
  have growth (n : ℕ) (hn : 1 ≤ n) : t+1 ≤ (ff 2)^[n] t :=
    (ff_grow 2 t).trans_le (ff_count 2 t hn)
  induction d with
  | zero =>
    rw [control,show 4*0+8 = 4+4 by decide,Function.iterate_add_apply]
    have h := growth 4 (by decide)
    exact one_lift hq (by omega) (by omega) (by omega) ((pairs_le hq' hx).trans (Nat.le_succ _))
  | succ d ih =>
    rw [control,show 4*(d+1)+8 = 4+(4*d+8) by omega,Function.iterate_add_apply]
    have h := growth (4*d+8) (by omega)
    exact one_lift hq (by omega) (by omega) (by omega) (Nat.succ_le_succ (ih (by omega)))

theorem space_le {g : ℕ → ℕ} (hg : g x ≤ t) (hu : u ≤ t) (hx : x ≤ t) :
    space g u x ≤ (ff 2)^[2] t := by
  have ht := Nat.mul_le_mul_left (t+1) (show t+1 ≤ 2^t from Nat.lt_two_pow_self)
  have he := ht.trans (ff_two t)
  rw [Nat.succ_mul,Nat.mul_succ] at he
  have hm := Nat.mul_self_le_mul_self hg
  have hf := ff_two_lin (ff 2 t)
  change space g u x ≤ ff 2 (ff 2 t)
  unfold space
  omega

def threshold (q d : ℕ) := max (q+4) (4*d+9)

theorem space_ff (hq : 1 ≤ q) (hu : threshold q d ≤ t) (hx : x ≤ t) :
    space (control q d) (threshold q d) x ≤ ff 3 t := by
  have ht : q+1 ≤ t ∧ d+1 ≤ t ∧ 4*d+10 ≤ t+1 := by unfold threshold at hu; omega
  have base := ff_two_iter t (4*d+8)
  apply le_trans _ (ff_count 2 t ht.2.2)
  rw [show 4*d+10 = 2+(4*d+8) by omega,Function.iterate_add_apply]
  exact space_le (control_le hq ht.1 hx ht.2.1) (hu.trans base) (hx.trans base)

def explicitClock (hq : 1 ≤ q) (d : ℕ) : Clock (control q d) q where
  shift := 3
  time := space (control q d) (threshold q d)
  pr := Primrec.nat_iff.mp (space_pr (control_pr q d) _ _ (Primrec.const _) Primrec.id)
  ahead _ := by unfold space; omega
  initial _ := by unfold space threshold; omega
  norm _ := by unfold space threshold; omega
  terms _ := by unfold space; omega
  tick _ := space_ff hq (by unfold space; omega) (by unfold space; omega)

end
#print axioms control_le
#print axioms space_ff
#print axioms explicitClock
end GPalette.Upper
