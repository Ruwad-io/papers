import ThreeColourProofs.RamseyPairWidth

/-!
Between two discoveries of new cells, a node of depth t with r points
left can pay all its children using a coefficient (2^(t+r)+1)^r.
At a discovery the exponent drops, so the coefficient may reset.
-/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q k l m n d s p x : ℕ} {S T U : Nodes} {f : Paint 2} {c : Fin 2}

def pay (r t : ℕ) := (2^(t+r)+1)^r

theorem pay_le {i j t u : ℕ} (h : i ≤ j) (ht : t ≤ u) : pay i t ≤ pay j u :=
  (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add ht h))) i).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h)

def budget (q x : ℕ) := q * ramsey 2 x 2
def expense (q x : ℕ) := q+1+pay (budget q x) (x+1)

theorem expense_mono (q : ℕ) : Monotone (expense q) :=
  fun _ _ h => Nat.add_le_add_left (pay_le (Nat.mul_le_mul_left q (ramsey_mono h))
    (Nat.succ_le_succ h)) _

theorem size_pay {b : Count q} {t : ℕ} (h : right b ≤ budget q x) (ht : t ≤ x) :
    norm (charge (left b) (pay (right b) (t+1))) ≤ expense q x := by
  have le : norm (left b) < q+1 := (ofLex b).1.isLt
  have hi : pay (right b) (t+1) ≤ pay (budget q x) (x+1) := pay_le h (Nat.succ_le_succ ht)
  unfold expense
  exact mono_norm (by omega) (by omega) (by omega)

theorem pay_drop {n i j t : ℕ} (hn : n ≤ width 2 1 t) (h : i < j) :
    n*pay i (t+1) < pay j t := by
  have hn' : n < 2^(t+j)+1 := Nat.lt_succ_of_le
    ((show n ≤ 2^t by simpa [width] using hn).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb : 2^(t+1+i)+1 ≤ 2^(t+j)+1 :=
    Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) (by omega))
  unfold pay
  have hi := Nat.pow_le_pow_right (n := 2^(t+j)+1) (Nat.succ_pos _) (show i+1 ≤ j from h)
  rw [pow_succ'] at hi
  exact ((Nat.mul_lt_mul_of_pos_right hn' (Nat.pow_pos (Nat.succ_pos _))).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb i))).trans_le hi

theorem strict_pay {a b : Count q} {n t : ℕ} (h : b < a) (hn : n ≤ width 2 1 t) :
    charge (left b) (n * pay (right b) (t+1)) < charge (left a) (pay (right a) t) := by
  rcases Prod.Lex.lt_iff.mp h with hl|⟨he,hlt⟩
  · have h' : left b < left a := hl
    apply greater_iff.mpr
    refine ⟨left a,fun i hi => ?_,?_⟩
    · simp [charge,hi.ne',(h'.trans hi).ne]
    · simp [charge,h'.ne,pay,Nat.pow_pos (Nat.succ_pos _)]
  · have he' : left b = left a := by simp [left,he]
    have h' := pay_drop hn (show right b < right a from hlt)
    rw [he']
    exact greater_iff.mpr ⟨left a,fun i hi => by simp [charge,hi.ne'],by simpa [charge] using h'⟩

end
#print axioms strict_pay
end GPalette.Pair
