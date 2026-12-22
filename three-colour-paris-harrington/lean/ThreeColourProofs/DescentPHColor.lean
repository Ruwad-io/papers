import ThreeColourProofs.DescentPHBase

namespace DescentPH
noncomputable section

theorem color_lt {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (a : ℕ → family h k) (start : ℕ) : color a start < k+3*(h-1) := by
  induction h generalizing start with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      rw [color]
      exact bottom_lt hk _
    | succ h =>
      have hrec := ih (by omega) (diffs a) start
      rw [color]
      split
      · omega
      split
      · omega
      split <;> omega

theorem diffs_ext {h k : ℕ} {a b : ℕ → family (h+1) k} {j i : ℕ}
    (e : ∀ t, t ≤ h+1 → a (j+t) = b (i+t)) :
    ∀ t, t ≤ h → diffs a (j+t) = diffs b (i+t) := by
  intro t ht
  simp only [diffs, Nat.add_assoc, e t (by omega), e (t+1) (by omega)]

theorem falling_ext {h k : ℕ} {a b : ℕ → family h k} {j i : ℕ}
    (e : ∀ t, t ≤ h → a (j+t) = b (i+t)) :
    falling a j ↔ falling b i := by
  unfold falling
  apply forall_congr'
  intro t
  by_cases ht : t < h
  · simp only [Nat.add_assoc, e t (by omega), e (t+1) (by omega)]
  · simp only [ht, false_implies]

theorem color_ext {h k : ℕ} {a b : ℕ → family h k} {j i : ℕ}
    (e : ∀ t, t ≤ h → a (j+t) = b (i+t)) : color a j = color b i := by
  induction h with
  | zero => simp only [color]
  | succ h ih =>
    have d := diffs_ext e
    have d0 : diffs a j = diffs b i := d 0 (by omega)
    cases h with
    | zero => simp only [color, d0]
    | succ h =>
      have d1 := d 1 (by omega)
      have dd := ih d
      have hf := falling_ext d
      simp only [color, d0, d1, dd]
      by_cases hm : falling (diffs a) j
      · simp [hm, hf.mp hm]
      · simp [hm, mt hf.mpr hm]

theorem delta_spec {h k : ℕ} {a b : family (h+1) k} (H : b < a) :
    (∀ d, delta a b < d → coeff b d = coeff a d) ∧
    coeff b (delta a b) < coeff a (delta a b) := by
  simp only [delta, dite_eq_left H]
  exact (greater_iff.mp H).choose_spec

theorem delta_mem {h k : ℕ} {a b : family (h+1) k} (H : b < a) :
    delta a b ∈ (coeff a).support :=
  Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (delta_spec H).2))

theorem card_le_norm {h k : ℕ} (a : family (h+1) k) :
    (coeff a).support.card ≤ norm a := by
  rw [norm]
  exact le_max_left _ _

theorem coeff_le_norm {h k : ℕ} (a : family (h+1) k) (e : family h k) :
    coeff a e ≤ norm a := by
  rw [norm]
  by_cases he : e ∈ (coeff a).support
  · exact (le_max_left (coeff a e) (norm e)).trans
      ((Finset.le_sup (f := fun d => max (coeff a d) (norm d)) he).trans (le_max_right _ _))
  · rw [Finsupp.notMem_support_iff.mp he]
    exact Nat.zero_le _

theorem subnorm {h k : ℕ} (a : family (h+1) k) {e : family h k}
    (he : e ∈ (coeff a).support) : norm e ≤ norm a := by
  rw [norm]
  exact (le_max_right (coeff a e) (norm e)).trans
    ((Finset.le_sup (f := fun d => max (coeff a d) (norm d)) he).trans (le_max_right _ _))

end
end DescentPH
#print axioms DescentPH.color_lt
#print axioms DescentPH.color_ext
