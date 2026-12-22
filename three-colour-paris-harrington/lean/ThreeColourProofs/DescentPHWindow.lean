import ThreeColourProofs.DescentPHDiffs
/-! A weak form of the Paris–Harrington obstruction.  Only consecutive
windows of the chosen subsequence are assumed monochromatic. -/
namespace DescentPH
noncomputable section

private theorem color_cases {h k : ℕ} (hk : 1 ≤ k)
    (a : ℕ → family (h+2) k) (i : ℕ) :
    (color a i = k+3*h ∧ diffs a i < diffs a (i+1)) ∨
    (color a i = k+3*h+1 ∧ diffs a i = diffs a (i+1)) ∨
    (color a i = k+3*h+2 ∧ diffs a (i+1) < diffs a i ∧ ¬falling (diffs a) i) ∨
    (color a i < k+3*h ∧ falling (diffs a) i ∧ color a i = color (diffs a) i) := by
  have hc : color (diffs a) i < k+3*h := color_lt (by omega) hk (diffs a) i
  rw [color]
  split
  · exact Or.inl ⟨rfl, by assumption⟩
  next hne =>
    split
    · exact Or.inr (Or.inl ⟨rfl, by assumption⟩)
    next hneq =>
      split
      · exact Or.inr (Or.inr (Or.inr ⟨hc, by assumption, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, lt_of_le_of_ne (le_of_not_gt hne) (Ne.symm hneq),
          by assumption⟩))

theorem window_bound {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (a : ℕ → family h k) (l : ℕ)
    (desc : ∀ i, i+1 < l → lt (a (i+1)) (a i))
    (mono : ∀ i, i+h < l → color a i = color a 0) : l ≤ norm (a 0)+2*h := by
  induction h generalizing l with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      have same (i : ℕ) (hi : i < l-1) : diffs a i = diffs a 0 := by
        have he := mono i (by omega)
        simp only [color] at he
        exact bottom_inj he
      have := same_bound a (l-1) (fun i hi => desc i (by omega)) same
      omega
    | succ h =>
      by_cases hl : l ≤ 2*(h+2)
      · omega
      have pat (i : ℕ) (hi : i+(h+2) < l) :
          (color a 0 = k+3*h ∧ diffs a i < diffs a (i+1)) ∨
          (color a 0 = k+3*h+1 ∧ diffs a i = diffs a (i+1)) ∨
          (color a 0 = k+3*h+2 ∧ diffs a (i+1) < diffs a i ∧ ¬falling (diffs a) i) ∨
          (color a 0 < k+3*h ∧ falling (diffs a) i ∧
            color a 0 = color (diffs a) i) := by
        have H := color_cases hk a i
        rw [mono i hi] at H
        exact H
      rcases pat 0 (by omega) with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _, hf⟩ | ⟨hc, _, he⟩
      · have inc (i : ℕ) (hi : i+1 < l-(h+1)) : diffs a i < diffs a (i+1) := by
          rcases pat i (by omega) with A | A | A | A
          · exact A.2
          all_goals omega
        have := increasing_bound a (l-(h+1)) (fun i hi => desc i (by omega)) inc
        omega
      · have same (i : ℕ) (hi : i < l-(h+1)) : diffs a i = diffs a 0 := by
          induction i with
          | zero => rfl
          | succ i hyp =>
            rcases pat i (by omega) with A | A | A | A
            · omega
            · exact A.2.symm.trans (hyp (by omega))
            all_goals omega
        have := same_bound a (l-(h+1)) (fun i hi => desc i (by omega)) same
        omega
      · exfalso
        apply hf
        intro j hj
        simp only [Nat.zero_add]
        rcases pat j (by omega) with A | A | A | A
        · omega
        · omega
        · exact A.2.1
        · omega
      · have prev (i : ℕ) (hi : i+(h+2) < l) :
            falling (diffs a) i ∧ color a 0 = color (diffs a) i := by
          rcases pat i hi with A | A | A | A
          · omega
          · omega
          · omega
          · exact A.2
        have down (i : ℕ) (hi : i+1 < l-1) : diffs a (i+1) < diffs a i := by
          let j := min i (l-(h+3))
          have hfall := (prev j (by unfold j; omega)).1 (i-j) (by unfold j; omega)
          rw [show j+(i-j) = i by unfold j; omega] at hfall
          exact hfall
        have cm (i : ℕ) (hi : i+(h+1) < l-1) :
            color (diffs a) i = color (diffs a) 0 :=
          (prev i (by omega)).2.symm.trans he
        have hr := ih (by omega) (diffs a) (l-1) down cm
        have hd : norm (diffs a 0) ≤ norm (a 0) :=
          subnorm _ (delta_mem (desc 0 (by omega)))
        omega

end
end DescentPH
#print axioms DescentPH.window_bound
