import ThreeColourProofs.DescentPHColor

namespace DescentPH
noncomputable section

variable {h k : ℕ}

theorem bottom_inj {a b : family 0 k} (H : bottom a = bottom b) : a = b := by
  exact Fin.ext H

theorem same_bound (a : ℕ → family (h+1) k) (n : ℕ)
    (desc : ∀ i, i < n → a (i+1) < a i)
    (same : ∀ i, i < n → diffs a i = diffs a 0) : n ≤ norm (a 0) := by
  have aux (i : ℕ) (hi : i ≤ n) :
      coeff (a i) (diffs a 0) + i ≤ coeff (a 0) (diffs a 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have st : coeff (a (i+1)) (diffs a i) < coeff (a i) (diffs a i) :=
        (delta_spec (desc i hi)).2
      rw [same i hi] at st
      have := ih (by omega)
      omega
  have h0 := coeff_le_norm (a 0) (diffs a 0)
  have := aux n le_rfl
  omega

theorem increasing_bound (a : ℕ → family (h+1) k) (n : ℕ)
    (desc : ∀ i, i < n → a (i+1) < a i)
    (inc : ∀ i, i+1 < n → diffs a i < diffs a (i+1)) : n ≤ norm (a 0) := by
  have str (i j : ℕ) (hi : i < j) (hj : j < n) :
      diffs a i < diffs a j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hij
      · exact inc i hj
      · exact (ih hij (by omega)).trans (inc j hj)
  have mem (j : ℕ) (hj : j ∈ Finset.range n) : diffs a j ∈ (coeff (a 0)).support := by
    have hl := Finset.mem_range.mp hj
    have aux (i : ℕ) (hi : i ≤ j) :
        coeff (a i) (diffs a j) = coeff (a 0) (diffs a j) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        exact ((delta_spec (desc i (by omega))).1 _ (str i j hi hl)).trans
          (ih (by omega))
    rw [Finsupp.mem_support_iff, ← aux j le_rfl]
    exact Finsupp.mem_support_iff.mp (delta_mem (desc j hl))
  have inj : Set.InjOn (diffs a) ↑(Finset.range n) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((str i j hij (Finset.mem_range.mp hj)).ne he)
    · exact hij
    · exact False.elim ((str j i hij (Finset.mem_range.mp hi)).ne he.symm)
  have hc := Finset.card_le_card_of_injOn (diffs a) mem inj
  rw [Finset.card_range] at hc
  exact hc.trans (card_le_norm _)

end
end DescentPH
