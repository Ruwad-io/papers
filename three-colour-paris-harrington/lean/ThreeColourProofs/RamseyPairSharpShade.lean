import ThreeColourProofs.RamseyPairRise

/-!
Only the next two comparisons are needed. A red window (colour 0)
forces the first strict drop. A blue window starting with a strict
drop forces the next drop and gives a blue window one level below.
-/
namespace GPalette.Pair.Sharp
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {h k i j x y l p : ℕ}

def shade : {h k : ℕ} → (ℕ → family h k) → ℕ → Fin 2
  | 0, _, _, _ => 0
  | h+1, _, a, i =>
    if diffs a i ≤ diffs a (i+1) then 1
    else if h = 0 ∨ diffs a (i+2) < diffs a (i+1) then shade (diffs a) i
    else 0

theorem shade_ext {a b : ℕ → family h k} (H : ∀ t ≤ h+1, a (i+t) = b (j+t)) :
    shade a i = shade b j := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hd (t : ℕ) (ht : t ≤ h+1) : diffs a (i+t) = diffs b (j+t) := by
      unfold diffs
      rw [H t (by omega),Nat.add_assoc,Nat.add_assoc,H (t+1) (by omega)]
    have he : (h = 0 ∨ diffs a (i+2) < diffs a (i+1)) ↔
        (h = 0 ∨ diffs b (j+2) < diffs b (j+1)) := by
      by_cases hh : h = 0
      · simp [hh]
      rw [hd 2 (by omega),hd 1 (by omega)]
    rw [shade,shade,if_congr he (ih hd) rfl,show diffs a i = diffs b j from hd 0 (by omega),
      hd 1 (by omega)]

theorem zero_start {a : ℕ → family (h+1) k} (H : shade a i = 0) :
    diffs a (i+1) < diffs a i := by
  rw [shade] at H
  split at H
  · contradiction
  exact lt_of_not_ge (by assumption)

theorem shade_down {a : ℕ → family (h+1) k}
    (hi : diffs a (i+1) < diffs a i) (hj : diffs a (i+2) < diffs a (i+1)) :
    shade (diffs a) i = shade a i := by
  symm
  rw [shade,ite_eq_right hi.not_ge,ite_eq_left (.inr hj)]

theorem one_fall {a : ℕ → family (h+1) k} (hc : shade a i = 1)
    (hl : diffs a (i+1) < diffs a i) : diffs a (i+2) < diffs a (i+1) := by
  rw [shade,ite_eq_right hl.not_ge] at hc
  split at hc
  next hf =>
    rcases hf with rfl|hs
    · rw [shade] at hc
      contradiction
    exact hs
  contradiction

theorem one_tail {a : ℕ → family (h+1) k}
    (hc : ∀ i, p ≤ i → i < l → shade a i = 1)
    (hj : p ≤ j) (hf : diffs a (j+1) < diffs a j) :
    ∀ i, j ≤ i → i ≤ l → diffs a (i+1) < diffs a i := by
  intro i hi hu
  induction i,hi using Nat.le_induction with
  | base => exact hf
  | succ i hi ih => exact one_fall (hc i (by omega) (by omega)) (ih (by omega))

end
#print axioms shade_ext
#print axioms one_tail
end GPalette.Pair.Sharp
