import ThreeColourProofs.RamseyPairSharpPaint

/-! A direct binary obstruction. No ordinary Ramsey number enters
the lower bound. The required size is linear in all three parameters. -/
namespace GPalette
open DescentPH Pair Pair.Sharp Finset
noncomputable section

variable {r k x m N : ℕ}

theorem ramsey_binary_linear_lower (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hm : 2*x+k+4*r+6 ≤ m) (H : PH 2 m (r+2) N) : endPoint r k x < N := by
  obtain ⟨h,rfl⟩ : ∃ h, r = h+2 := ⟨r-2,by omega⟩
  let p := 2*x+2*(h+2)+5
  obtain ⟨a,hb,hd⟩ := delayed_interval h k x p (by omega)
  by_contra! hsmall
  obtain ⟨S,hS,hc,hL,c,hcol⟩ := H (colour p a)
  have hs : S ⊆ range (endPoint (h+2) k x) := hS.trans (range_mono hsmall)
  have hu : c = 0 ∨ c = 1 := by omega
  rcases hu with rfl|rfl
  · have := colour_zero hk hd hs hcol
    omega
  · have := colour_one hb hd hs (by omega) hL hcol
    omega

theorem sharp_step_four (hr : 2 ≤ r) (hk : 1 ≤ k) :
    4*k ≤ endPoint r k 4 := by
  induction k,hk using Nat.le_induction with
  | base => exact (endPoint_grow (by omega : 1 ≤ r) le_rfl 4).le
  | succ k hk ih =>
    let f := endPoint r k
    have hu (z : ℕ) : z < f z := endPoint_grow (by omega : 1 ≤ r) hk _
    have hi (j : ℕ) : 4*k+j ≤ f^[j+1] 4 := by
      induction j with
      | zero => exact ih
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact Nat.succ_le_of_lt (ih.trans_lt (hu _))
    exact (show 4*(k+1) ≤ f^[4+1] 4 by rw [Nat.mul_succ]; exact hi 4).trans
      (endPoint_step hr hk 4)

theorem sharp_absorb_four (hr : 2 ≤ r) (k : ℕ) :
    endPoint r (k+1) (4*max 4 k) ≤ endPoint r (k+5) 4 := by
  have hk : 1 ≤ k+4 := by omega
  have he : 4*max 4 k ≤ endPoint r (k+4) 4 :=
    (show 4*max 4 k ≤ 4*(k+4) by omega).trans (sharp_step_four hr hk)
  have ht := iterates_mono (f := endPoint r (k+4))
    (fun z => (endPoint_grow (by omega : 1 ≤ r) hk z).le) 4 (by decide : 2 ≤ 4+1)
  exact (endPoint_level hr (by omega) (by omega : k+1 ≤ k+4) _).trans
    (((endPoint_strict (by omega : 1 ≤ r) hk).monotone he).trans
      (ht.trans (endPoint_step hr hk 4)))

end
#print axioms ramsey_binary_linear_lower
#print axioms sharp_absorb_four
end GPalette

