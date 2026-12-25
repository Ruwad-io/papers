import ThreeColourProofs.RamseyPairControl

/-! A linear input suffices at the reduced rank. -/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q k l m n d s p x : ℕ} {S T U : Nodes} {f : Paint 2} {c : Fin 2}
variable {t : ℕ}

theorem cost_le (hq : q+1 ≤ t) (hx : x ≤ t) (hd : d+2 ≤ t) :
    cost q d x ≤ (ff 2)^[4*d+16] t := by
  have growth (i : ℕ) (hi : 1 ≤ i) : t+1 ≤ (ff 2)^[i] t :=
    (ff_grow 2 t).trans_le (ff_count 2 t hi)
  induction d with
  | zero =>
    rw [cost,show 4*0+16 = 4+12 by decide,Function.iterate_add_apply]
    have h := growth 12 (by decide)
    exact one_lift (by decide : 1 ≤ 2) (by omega) (by omega) (by omega)
      ((expense_le (by omega) hx hq).trans (Nat.le_succ _))
  | succ d ih =>
    rw [cost,show 4*(d+1)+16 = 4+(4*d+16) by omega,Function.iterate_add_apply]
    have h := growth (4*d+16) (by omega)
    exact one_lift (by decide : 1 ≤ 2) (by omega) (by omega) (by omega)
      (Nat.succ_le_succ (ih (by omega)))

def threshold (q d : ℕ) := max (q+4) (4*d+17)

theorem space_ff (hu : threshold q d ≤ t) (hx : x ≤ t) :
    space (cost q d) (threshold q d) x ≤ ff 3 t := by
  have ht : q+1 ≤ t ∧ d+2 ≤ t ∧ 4*d+18 ≤ t+1 := by unfold threshold at hu; omega
  have base := ff_two_iter t (4*d+16)
  apply le_trans _ (ff_count 2 t ht.2.2)
  rw [show 4*d+18 = 2+(4*d+16) by omega,Function.iterate_add_apply]
  exact space_le (cost_le ht.1 hx ht.2.1) (hu.trans base) (hx.trans base)

def clock (q d : ℕ) : Clock (cost q d) q where
  shift := 3
  time := space (cost q d) (threshold q d)
  pr := Primrec.nat_iff.mp (space_pr (cost_pr q d) _ _ (Primrec.const _) Primrec.id)
  ahead _ := by unfold space; omega
  initial _ := by unfold space threshold; omega
  norm _ := by unfold space threshold; omega
  terms _ := by unfold space; omega
  tick _ := space_ff (by unfold space; omega) (by unfold space; omega)

theorem interval {h N : ℕ} (hq : 1 ≤ q)
    (H : Trace norm (cost q (h+1)) (reserve q (h+1+1)) (Ico m N))
    (hu : threshold q (h+1) ≤ t) (hm : m ≤ t) :
    N < endPoint (h+2) (q+1) t := by
  let a := reserve q (h+1)
  have ht : q+4 ≤ t := (le_max_left ..).trans hu
  have he := duration_reserve (clock q (h+1)) H
  have hs : (clock q (h+1)).time m ≤ fast (plus a 3) t :=
    (space_ff hu hm).trans (shifted_ff a (by omega))
  calc
    N < fast (plus a 3) ((clock q (h+1)).time m) := he
    _ ≤ (fast (plus a 3))^[2] t := (fast_strict _).monotone hs
    _ ≤ (fast (plus a 3))^[t+1] t := fast_count _ _ (by omega)
    _ = fast (plus a 4) t := (plus_step _ _ _).symm
    _ ≤ endPoint (h+2) (q+1) t := ceiling_shift hq ht _

end
#print axioms clock
#print axioms interval
end GPalette.Pair
