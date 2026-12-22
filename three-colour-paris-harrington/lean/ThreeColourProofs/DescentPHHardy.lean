import ThreeColourProofs.DescentPHRun
import ThreeColourProofs.DescentPHWindow
/-! The finite interval below the fast-growing endpoint carries a colouring
with a linear bound on the length of any monochromatic subsequence of windows. -/
namespace DescentPH
noncomputable section

theorem interval {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (x P : ℕ)
    (hP : max k x + 2*h + 2 ≤ P) :
    ∃ a : ℕ → family h k,
      (∀ i, P ≤ i → i < endPoint h k x → norm (a i)+P ≤ max k x+i+1) ∧
      (∀ i j, P ≤ i → i < j → j < endPoint h k x → lt (a j) (a i)) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  have hp : 1 ≤ k ∧ max k x + 1 ≤ P := ⟨hk, by omega⟩
  obtain ⟨n,u,hn,_,hb,hd⟩ :=
    (run_top h k x).trace (max k x + 1) (by omega) (top_norm _ _ _)
  change endPoint h.succ k x ≤ x+n at hn
  have smaller (i j : ℕ) (hij : i < j) (hj : j ≤ n) : u j < u i := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hl
      · exact hd i (by omega)
      · exact (hd j (by omega)).trans (ih hl (by omega))
  refine ⟨fun i => u (i-P), ?_, ?_⟩
  · intro i hi hE
    have H := hb (i-P) (by omega)
    dsimp only
    omega
  · intro i j hi hj hE
    exact smaller (i-P) (j-P) (by omega) (by omega)

theorem interval_window {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (x P : ℕ)
    (hP : max k x + 2*h + 2 ≤ P) :
    ∃ a : ℕ → family h k,
    ∀ (u : ℕ → ℕ) (l : ℕ), 0 < l → P ≤ u 0 →
      (∀ i, i+1 < l → u i < u (i+1)) →
      (∀ i, i < l → u i < endPoint h k x) →
      (∀ i, i+h < l → color (a ∘ u) i = color (a ∘ u) 0) →
      l+P ≤ max k x + u 0 + 1 + 2*h ∧ l < u 0 := by
  obtain ⟨a, hs, hd⟩ := interval hh hk x P hP
  refine ⟨a, ?_⟩
  intro u l hl hu up hi hc
  have lower (i : ℕ) (h : i < l) : P ≤ u i := by
    induction i with
    | zero => exact hu
    | succ i ih => exact (ih (by omega)).trans (up i h).le
  have dec (i : ℕ) (h : i+1 < l) : lt ((a ∘ u) (i+1)) ((a ∘ u) i) :=
    hd _ _ (lower i (by omega)) (up i h) (hi _ h)
  have H := window_bound hh hk (a ∘ u) l dec hc
  have hb := hs (u 0) hu (hi 0 hl)
  simp only [Function.comp_apply] at H
  omega

end
end DescentPH
#print axioms DescentPH.interval
#print axioms DescentPH.interval_window
