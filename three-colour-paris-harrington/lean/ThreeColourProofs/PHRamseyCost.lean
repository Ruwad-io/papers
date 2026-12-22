import ThreeColourProofs.PaletteBound
import ThreeColourProofs.PHFiniteBound

/-! All numerical cutoffs for the arity reductions are explicit. -/
namespace GPalette
open DescentPH

theorem ramsey_ff {n q t : ℕ} (ht : 1 ≤ t) (hn : n ≤ t) (hq : q ≤ t) (hqpos : 0 < q)
    (d : ℕ) (hd : d ≤ t) : ramsey d n q ≤ (ff 2)^[4*d] t := by
  induction d with
  | zero => exact hn
  | succ d ih =>
    cases d with
    | zero =>
      have h : q*(n-1)+1 ≤ (t+1)*q^(t^1) := by
        have h1 : q ≤ q^(t^1) := by
          rw [Nat.pow_one]
          exact Nat.le_self_pow (by omega) _
        have h2 := Nat.mul_le_mul (show n-1 ≤ t by omega) h1
        rw [Nat.mul_comm q, Nat.succ_mul]
        omega
      exact h.trans (ff_two_exp ht le_rfl hq ht)
    | succ d =>
      have h0 := ff_two_iter t (4*(d+1))
      have h1 := ih (by omega)
      rw [ramsey, show 4*(d+1+1) = 4+4*(d+1) by omega, Function.iterate_add_apply]
      exact ff_two_exp (ht.trans h0) h1 (hq.trans h0) (hd.trans h0)

theorem B_le_three {n y : ℕ} (hn : n ≤ y) (hy : 0 < y) : B n y ≤ ff 3 (10*y) := by
  have h := ramsey_ff (t := 10*y) (n := n) (q := y+2+3*(n-2-1))
    (by omega) (by omega) (by omega) (by omega) (n-1) (by omega)
  let d := 4*(n-1)
  have ht := ff_two_iter (10*y) d
  have hff := ff_two_lin ((ff 2)^[d] (10*y))
  apply le_trans _ (ff_count 2 (10*y) (show d+1 ≤ 10*y+1 by omega))
  rw [Function.iterate_succ_apply']
  unfold B
  unfold d at *
  omega

theorem B_le_four {n y x : ℕ} (hn : n ≤ y) (hy : 0 < y) (hx : 4 ≤ x) (h : y ≤ 2*x+1) :
    B n y ≤ ff 4 x := by
  exact (B_le_three hn hy).trans (ff_four_cap hx h)

theorem B_le_omega {n y x : ℕ} (hn : n ≤ y) (hy : 0 < y) (hx : 4 ≤ x) (h : y ≤ 2*x+1) :
    B n y ≤ ff (x+1) x :=
  (B_le_four hn hy hx h).trans (ff_level (by omega) x)

end GPalette
#print axioms GPalette.ramsey_ff
#print axioms GPalette.B_le_four
#print axioms GPalette.B_le_omega
