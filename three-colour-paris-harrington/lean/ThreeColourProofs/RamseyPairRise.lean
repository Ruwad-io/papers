import ThreeColourProofs.RamseyPairInterval

/-! The length of a weakly increasing run of first differences
is bounded by the initial sum of coefficients. Its last difference
still occurs in the initial support. -/
namespace GPalette.Pair
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {h k i j x y l p : ℕ}

def rest (a : family (h+1) k) (e : family h k) :=
  (coeff a).sum (fun t c => if e ≤ t then c else 0)

theorem rest_le (a : family (h+1) k) (e : family h k) : rest a e ≤ total a := by
  apply Finsupp.sum_le_sum
  intro i _
  split <;> omega

theorem rest_anti (a : family (h+1) k) {e f : family h k} (hef : e ≤ f) :
    rest a f ≤ rest a e := by
  apply Finsupp.sum_le_sum
  intro i _
  by_cases hi : f ≤ i
  · rw [ite_eq_left hi,ite_eq_left (hef.trans hi)]
  rw [ite_eq_right hi]
  exact Nat.zero_le _

theorem rest_drop {a b : family (h+1) k} (hab : b < a) :
    rest b (delta a b) < rest a (delta a b) := by
  let e := delta a b
  let S := (coeff b).support ∪ (coeff a).support
  obtain ⟨he,h⟩ := delta_spec hab
  unfold rest
  rw [Finsupp.sum_of_support_subset (coeff b) (show _ ⊆ S from subset_union_left) _ (by simp),
    Finsupp.sum_of_support_subset (coeff a) (show _ ⊆ S from subset_union_right) _ (by simp)]
  apply Finset.sum_lt_sum
  · intro i _
    rcases lt_trichotomy i e with hi | rfl | hi
    · simp [show ¬ delta a b ≤ i from hi.not_ge]
    · simpa [e] using h.le
    simp [he _ hi]
  exact ⟨e,mem_union_right _ (delta_mem hab),by simpa [e] using h⟩

theorem prefix_cost (a : ℕ → family (h+1) k) (hp : p ≤ j)
    (desc : ∀ i, p ≤ i → i ≤ j → a (i+1) < a i)
    (inc : ∀ i, p ≤ i → i < j → diffs a i ≤ diffs a (i+1)) :
    j+1 ≤ p+total (a p) ∧ diffs a j ∈ (coeff (a p)).support := by
  have bound (z : ℕ) (hz : p ≤ z) (hi : z ≤ j) :
      rest (a z) (diffs a z)+z ≤ total (a p)+p := by
    induction z with
    | zero =>
      have : p = 0 := by omega
      subst p
      exact Nat.add_le_add_right (rest_le ..) _
    | succ z ih =>
      by_cases he : z+1 = p
      · rw [he]
        exact Nat.add_le_add_right (rest_le ..) _
      have h := ih (by omega) (by omega)
      have ht : rest (a (z+1)) (diffs a (z+1)) < rest (a z) (diffs a z) :=
        (rest_anti _ (inc z (by omega) (by omega))).trans_lt (rest_drop (desc _ (by omega) (by omega)))
      omega
  have last : rest (a (j+1)) (diffs a j) < rest (a j) (diffs a j) :=
    rest_drop (desc j hp le_rfl)
  have he (z : ℕ) (hz : p ≤ z) (hi : z ≤ j) : diffs a z ≤ diffs a j := by
    have aux (w : ℕ) (hw : z ≤ w) (hj : w ≤ j) : diffs a z ≤ diffs a w := by
      induction w,hw using Nat.le_induction with
      | base => exact le_rfl
      | succ w hw ih => exact (ih (by omega)).trans (inc w (by omega) (by omega))
    exact aux j hi le_rfl
  have hl (z : ℕ) (hz : p ≤ z) (hi : z ≤ j) :
      coeff (a z) (diffs a j) ≤ coeff (a p) (diffs a j) := by
    induction z with
    | zero => rw [show p = 0 by omega]
    | succ z ih =>
      by_cases h : z+1 = p
      · rw [h]
      apply le_trans _ (ih (by omega) (by omega))
      have hh := delta_spec (desc z (by omega) (by omega))
      rcases (he z (by omega) (by omega)).eq_or_lt with he|he
      · rw [← he]
        exact hh.2.le
      exact (hh.1 _ he).le
  constructor
  · have := bound j hp le_rfl
    omega
  · have hu := hl j hp le_rfl
    have hm : diffs a j ∈ (coeff (a j)).support := delta_mem (desc j hp le_rfl)
    rw [Finsupp.mem_support_iff] at hm ⊢
    omega

end
#print axioms prefix_cost
end GPalette.Pair
