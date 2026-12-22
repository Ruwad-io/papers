import ThreeColourProofs.RamseyPairSharpShade

/-! Count window starts rather than all points visible in a window.
A red run loses one start at each level, a blue run loses none. -/
namespace GPalette.Pair.Sharp
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {h k i j x y l p : ℕ}

theorem zero_starts (hk : 1 ≤ k) (a : ℕ → family h k)
    (desc : ∀ i, i < l → a (i+1) < a i)
    (hc : ∀ i, i < l → shade a i = 0) : l+1 ≤ k+h := by
  induction h generalizing l with
  | zero =>
    have H (i : ℕ) (hi : i ≤ l) : bottom (a i)+i < k := by
      induction i with
      | zero => exact bottom_lt hk _
      | succ i ih =>
        have h : bottom (a (i+1)) < bottom (a i) := desc i hi
        have := ih (by omega)
        omega
    have := H l le_rfl
    omega
  | succ h ih =>
    have down (i : ℕ) (hi : i < l) : diffs a (i+1) < diffs a i := zero_start (hc i hi)
    have same (i : ℕ) (hi : i < l-1) : shade (diffs a) i = 0 :=
      (shade_down (down i (by omega)) (down (i+1) (by omega))).trans (hc i (by omega))
    have := ih _ (fun i hi => down i (by omega)) same
    omega

theorem one_starts (a : ℕ → family h k) (hp : p < l)
    (desc : ∀ i, p ≤ i → i ≤ l → a (i+1) < a i)
    (hc : ∀ i, p ≤ i → i < l → shade a i = 1) :
    l+1 ≤ p + weight (a p) := by
  induction h generalizing p with
  | zero =>
    have H := hc p le_rfl hp
    rw [shade] at H
    contradiction
  | succ h ih =>
    rw [weigh]
    by_cases H : ∃ j, p ≤ j ∧ j < l ∧ diffs a (j+1) < diffs a j
    · let j := Nat.find H
      obtain ⟨hj,hj',hf⟩ := show p ≤ j ∧ j < l ∧ diffs a (j+1) < diffs a j from
        Nat.find_spec H
      have inc (i : ℕ) (hi : p ≤ i) (hu : i < j) : diffs a i ≤ diffs a (i+1) := by
        exact le_of_not_gt (fun hl => Nat.find_min H hu ⟨hi,by omega,hl⟩)
      obtain ⟨hlen,hmem⟩ := prefix_cost a hj (fun i hi hu => desc i hi (by omega)) inc
      have down := one_tail hc hj hf
      have hh := ih _ hj' down (fun i hi hu => (shade_down (down i hi hu.le)
        (down (i+1) (by omega) hu)).trans (hc i (by omega) hu))
      have he := subcost_le _ hmem
      omega
    have inc (i : ℕ) (hi : p ≤ i) (hu : i < l) : diffs a i ≤ diffs a (i+1) :=
      le_of_not_gt (fun hi' => H ⟨i,hi,hu,hi'⟩)
    have hh := prefix_cost a hp.le desc inc
    omega

theorem zero_window (hk : 1 ≤ k) (a : ℕ → family h k)
    (desc : ∀ i, i+1 < l → a (i+1) < a i)
    (hc : ∀ i, i+h+1 < l → shade a i = 0) : l ≤ k+2*h := by
  have H := zero_starts (l := l-(h+1)) hk a (fun i hi => desc i (by omega))
    (fun i hi => hc i (by omega))
  omega

theorem one_window (a : ℕ → family h k) (hl : h+2 ≤ l)
    (desc : ∀ i, i+1 < l → a (i+1) < a i)
    (hc : ∀ i, i+h+1 < l → shade a i = 1) :
    l ≤ weight (a 0)+h := by
  by_cases hh : h = 0
  · subst h
    have H := hc 0 (by omega)
    rw [shade] at H
    contradiction
  have H := one_starts (l := l-(h+1)) (p := 0) a (by omega)
    (fun i _ hi => desc i (by omega)) (fun i _ hi => hc i (by omega))
  omega

end
#print axioms zero_window
#print axioms one_window
end GPalette.Pair.Sharp
