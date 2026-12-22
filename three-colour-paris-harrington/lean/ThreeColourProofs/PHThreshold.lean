import ThreeColourProofs.PHRamseyCost
import ThreeColourProofs.DescentPHTower
import ThreeColourProofs.PaletteGrowth

/-! No asymptotic comparison assumptions. The entry condition in
    three_long just involves the fixed natural number R(3,4,4). -/
namespace GPalette
open DescentPH
variable {n m c N : ℕ}

theorem early_endpoint (hn : 7 ≤ n) (hm : n+1 ≤ m) :
    B n m ≤ endPoint 2 1 (m/2) := by
  rw [endPoint_omega]
  exact B_le_omega (by omega) (by omega) (by omega) (by omega)

theorem later_endpoint (hn : 6 ≤ n) {y : ℕ} (hy : n+1 ≤ y) :
    B n (H (n-2) y) ≤ endPoint (n-2) (y+2) y := by
  have hx := H_ge (n-2) y
  have h := B_le_omega (n := n) (x := H (n-2) y) (y := H (n-2) y)
    (by omega) (by omega) (by omega) (by omega)
  exact h.trans (endPoint_extra (by omega) (by omega))

theorem three_long (hn : 7 ≤ n) (hm : n+1 ≤ m)
    (hr : ramsey 3 4 4 + (n-4) ≤ 2*m-2)
    (hc : 3 ≤ c) (h : PH c m n N) :
    (H (n-2))^[n-4] m < N := by
  obtain ⟨hl,hu⟩ := witness_bound (by omega) hm hr (early_endpoint hn hm)
    (fun _ hy => later_endpoint (by omega) (hm.trans hy)) hc h
  rw [show n-4 = n-2-2 by omega]
  exact hl.trans hu

theorem three_long_uniform :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ c ≥ 3, ∀ N, PH c m n N → (H (n-2))^[n-4] m < N := by
  refine ⟨7 + ramsey 3 4 4, ?_⟩
  intro n hn m hm c hc N h
  exact three_long (by omega) hm (by omega) hc h

end GPalette
#print axioms GPalette.early_endpoint
#print axioms GPalette.later_endpoint
#print axioms GPalette.three_long
#print axioms GPalette.three_long_uniform
