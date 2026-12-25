import ThreeColourProofs.UniformRiseHalfBase
import Mathlib.Tactic.Ring

/-!
Two ways to bring the coefficients back to the budget m. At even height, two repetitions
followed by m repetitions suffice. At odd height, the finite tail of length 2m absorbs a cubic
cost.
-/
namespace GCut.Half
open DescentPH
noncomputable section

variable {d m n l k s x u v : ℕ} {e E : family 0 k} {Γ : Seq}

def width (m : ℕ) := (m+1)*2

def bill (m : ℕ) := (m+1)*(3*m)

theorem width_bill (hm : 4 ≤ m) : width m ≤ bill m :=
  Nat.mul_le_mul_left _ (by omega)

theorem bill_ge (m : ℕ) : 3*m ≤ bill m :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem width_mono (h : n ≤ m) : width n ≤ width m := Nat.mul_le_mul_right _ (by omega)

theorem bill_mono (h : n ≤ m) : bill n ≤ bill m := Nat.mul_le_mul (by omega) (by omega)

theorem cubic (hm : 4 ≤ m) : (m+1)*bill (3*m) ≤ 2*(2^(2*m)*(2*m)) := by
  have hh : (m+1)*(3*m+1)*9 ≤ 2^(2*m)*4 := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [show 2*(i+1) = 2*i+2 by omega,pow_add]
      calc
        _ ≤ (2*(i+1))*(2*(3*i+1))*9 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
        _ = ((i+1)*(3*i+1)*9)*4 := by ring
        _ ≤ _ := by omega
  calc
    _ = ((m+1)*(3*m+1)*9)*m := by unfold bill; ring
    _ ≤ (2^(2*m)*4)*m := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

theorem norm_tail (hm : 4 ≤ m) (hE : norm E+1 ≤ m) (h : nilCNF 0 k < E) (hv : v ≤ m) :
    norm (plus (power E) v) ≤ m := by
  apply app_norm_le _ _ _ hv
  · simp [power,h.ne]
  · have := power_small (e := E) (m := m-1) (by omega) (by omega)
    omega
  · exact Nat.zero_le _

theorem tail_lt (h : nilCNF 0 k < E) (v : ℕ) : plus (power E) v < copies E 2 := by
  unfold copies
  rw [append_succ _ _ 1]
  exact replace_last (power E) h v

theorem repeat_tail (hm : 4 ≤ m) (hE : norm E+1 ≤ m) (h : nilCNF 0 k < E)
    (hv : v ≤ m) (p : D d (2^v*m) (power E) Γ) : D d m (plus (power E) v) Γ := by
  induction v generalizing m with
  | zero => simpa [plus] using p
  | succ v ih =>
    refine .rep hm (norm_tail hm hE h hv) (b := plus (power E) v) ?_ ?_
    · unfold plus
      rw [append_succ _ _ v]
      exact drop_last _ _
    · apply ih (by omega) (by omega) (by omega)
      rw [← Nat.mul_assoc,← pow_succ]
      exact p

theorem pack_even (hm : 4 ≤ m) (he : norm e ≤ m) (hE : norm E+1 ≤ m)
    (h : nilCNF 0 k < E) (heE : e < E)
    (p : D d (bill m) (copies e (width m)) Γ) : D d m (plus (power E) 1) Γ := by
  refine .rep hm (norm_tail hm hE h (by omega)) (drop_last _ _) ?_
  refine .rep (by omega) (power_small (by omega) (by omega))
    (replace_last (nilCNF 1 k) heE (width m + m)) ?_
  apply D.repeat_copies (by omega) (by omega) (by unfold width; omega)
  apply p.weak _ (Set.Subset.refl _)
  have := repeated_budget (x := m) hm le_rfl
  unfold bill
  rw [show m = m-1+1 by omega] at this ⊢
  simp only [Nat.add_sub_cancel,pow_succ] at this ⊢
  exact this.trans (Nat.mul_le_mul (by omega) (by omega))

theorem pack_odd (hm : 4 ≤ m) (hE : norm E+1 ≤ m)
    (h : nilCNF 0 k < E) (heE : e < E)
    (p : D d ((m+1)*bill (3*m)) (copies e ((m+1)*width (3*m))) Γ) :
    D d m (copies E 2) Γ := by
  refine .rep hm (copies_norm (by omega) (by omega) (by omega)) (tail_lt h (2*m)) ?_
  apply repeat_tail (by omega) (by omega) h le_rfl
  have h₀ := cubic hm
  have h₁ := bill_ge (3*m)
  have h₂ : bill (3*m) ≤ (m+1)*bill (3*m) := Nat.le_mul_of_pos_left _ (by omega)
  refine .rep (by omega) (power_small (by omega) (by omega))
    (replace_last (nilCNF 1 k) heE _) (p.weak h₀ (Set.Subset.refl _))

end
#print axioms cubic
#print axioms pack_even
#print axioms pack_odd
end GCut.Half
