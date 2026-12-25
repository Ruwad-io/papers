import ThreeColourProofs.UniformRiseInverse

/-!
A code describes a function of the current exponent, not the whole prefix. The two instructions
correspond to the transport at a limit and to the addition of copies in the rule at a successor.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

variable {k i j : ℕ} {a b : family 1 k}

def backCode (i : ℕ) := Nat.pair i 0 + 1
def addCode (i j : ℕ) := Nat.pair i (j+1) + 1

def decode (a : family 1 k) : ℕ → family 2 k
  | 0 => nilCNF 2 k
  | n+1 =>
    let i := (Nat.unpair n).1
    let j := (Nat.unpair n).2
    if j = 0 then decode (parent a) i
    else appendTerm (decode (plus a 1) i) a (j-1)
termination_by n => n
decreasing_by all_goals exact Nat.lt_succ_of_le (Nat.unpair_left_le _)

@[simp] theorem decode_zero (a : family 1 k) : decode a 0 = nilCNF 2 k := by rw [decode]

theorem decode_back (h : step a j = some (b,false)) (i : ℕ) :
    decode b (backCode i) = decode a i := by
  rw [backCode,decode]
  simp [parent_of h]

theorem decode_add (a : family 1 k) (i j : ℕ) :
    decode a (addCode i j) = appendTerm (decode (plus a 1) i) a j := by
  rw [addCode,decode]
  simp

theorem decode_high (a : family 1 k) (i : ℕ) : high (decode a i) a := by
  induction i using Nat.strong_induction_on generalizing a with
  | ind i ih =>
    cases i with
    | zero => rw [decode_zero]; exact high_nil _
    | succ i =>
      have hi := Nat.lt_succ_of_le (Nat.unpair_left_le i)
      rw [decode]
      dsimp only
      split
      · intro t ht
        exact ih _ hi _ t (ht.trans_le (parent_ge a))
      · exact ((ih _ hi _).lower (drop_last _ _)).append _

theorem decode_norm (a : family 1 k) (i : ℕ) :
    norm (decode a i) ≤ i * (norm a + 2*i+2) := by
  induction i using Nat.strong_induction_on generalizing a with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi := Nat.unpair_left_le i
      have hj := Nat.unpair_right_le i
      have aux (b : family 1 k) (hb : norm b ≤ norm a+1) :
          norm (decode b (Nat.unpair i).1) ≤ i*(norm a + 2*(i+1)+2) :=
        (ih _ (Nat.lt_succ_of_le hi) _).trans (Nat.mul_le_mul hi (by omega))
      rw [decode,Nat.succ_mul i]
      dsimp only
      split
      · exact (aux _ (parent_norm a)).trans (Nat.le_add_right ..)
      · have := aux _ (norm_plus a 1)
        exact (append_le _ _ _).trans (by omega)

theorem decode_nil (k i x : ℕ) (hi : i ≤ x) :
    norm (decode (nilCNF 1 k) i) ≤ entry x := by
  apply (decode_norm _ _).trans
  unfold entry
  exact Nat.mul_le_mul (by omega) (by rw [norm_nil]; omega)

end
#print axioms decode_back
#print axioms decode_add
#print axioms decode_high
#print axioms decode_nil
end GCut.Syntax.Rise.Uniform
