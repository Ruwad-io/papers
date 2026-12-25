import ThreeColourProofs.RamseyPairDescent

/-! Primitive-recursive control and a uniform bound on the new
coefficient by twelve iterates of F₂. -/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q k l m n d s p x : ℕ} {S T U : Nodes} {f : Paint 2} {c : Fin 2}
variable {t : ℕ}

theorem expense_pr (q : ℕ) : Primrec (expense q) := by
  have pow := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have add := @Primrec.nat_add
  have mul := @Primrec.nat_mul
  have hr : Primrec (fun x => ramsey 2 x 2) := by
    have H := add.comp (mul.comp (Primrec.const 2)
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))) (Primrec.const 1)
    exact mul.comp (add.comp H (Primrec.const 1))
      (pow.comp (Primrec.const 2) (pow.comp H (Primrec.const 2)))
  have hb : Primrec (budget q) := mul.comp (Primrec.const q) hr
  have hs := add.comp (add.comp Primrec.id (Primrec.const 1)) hb
  exact add.comp (Primrec.const (q+1))
    (pow.comp (add.comp (pow.comp (Primrec.const 2) hs) (Primrec.const 1)) hb)

theorem cost_pr (q d : ℕ) : Primrec (cost q d) := by
  induction d with
  | zero => exact allowance_pr (expense_pr q) _ _
  | succ d ih =>
    rw [cost]
    exact allowance_pr (Primrec.nat_add.comp ih (Primrec.const 1)) _ _

theorem ramsey_le (ht : 2 ≤ t) (hx : x ≤ t) : ramsey 2 x 2 ≤ (ff 2)^[5] t := by
  have hi := ff_two_lin t
  exact ff_two_exp (t := ff 2 t) (a := 2*(x-1)+1) (q := 2) (d := 2)
    (by omega) (by omega) (by omega) (by omega)

theorem budget_le (ht : 2 ≤ t) (hx : x ≤ t) (hq : q ≤ t) :
    budget q x ≤ (ff 2)^[6] t := by
  let u := (ff 2)^[5] t
  have hu : t ≤ u := ff_two_iter _ _
  have hp : u ≤ 2^u := Nat.lt_two_pow_self.le
  exact (Nat.mul_le_mul (show q ≤ u+1 by omega) ((ramsey_le ht hx).trans hp)).trans (ff_two u)

theorem base_le (ht : 2 ≤ t) (hx : x ≤ t) (hq : q ≤ t) :
    2^(x+1+budget q x)+1 ≤ (ff 2)^[8] t := by
  let u := (ff 2)^[6] t
  let v := ff 2 u
  have hu : t ≤ u := ff_two_iter _ _
  have hb : budget q x ≤ u := budget_le ht hx hq
  have hv : u+(u+1) ≤ v := ff_two_lin u
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show x+1+budget q x ≤ v by omega)
  have he' : 1 ≤ 2^v := Nat.pow_pos (by decide)
  have hm := Nat.le_mul_of_pos_left (2^v) (by omega : 0 < v)
  apply le_trans _ (ff_two v)
  rw [Nat.succ_mul]
  omega

theorem expense_le (ht : 2 ≤ t) (hx : x ≤ t) (hq : q+1 ≤ t) :
    expense q x ≤ (ff 2)^[12] t := by
  let u := (ff 2)^[8] t
  have hu : t ≤ u := ff_two_iter _ _
  let b := 2^(x+1+budget q x)+1
  have hb : b ≤ u := base_le ht hx (by omega)
  have he : budget q x ≤ u := (budget_le ht hx (by omega : q ≤ t)).trans
    (ff_count 2 t (by decide : 6 ≤ 8))
  have hi : pay (budget q x) (x+1) ≤ b^(u^1) := by
    rw [pow_one]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) he
  have hm := Nat.le_mul_of_pos_right u (Nat.pow_pos (Nat.succ_pos _) : 0 < b^(u^1))
  apply le_trans _ (ff_two_exp (a := u) (d := 1) (by omega) le_rfl hb (by omega))
  rw [Nat.succ_mul]
  unfold expense
  omega

end
#print axioms cost_pr
#print axioms expense_le
end GPalette.Pair
