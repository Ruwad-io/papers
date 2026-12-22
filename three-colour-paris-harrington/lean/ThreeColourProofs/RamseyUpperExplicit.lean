import ThreeColourProofs.RamseyUpperControl

/-! The numerical conclusion before interpreting it in the Z calculus. -/
namespace GPalette
open DescentPH GCut Finset Upper
noncomputable section

variable {q h m N t r : ℕ}

theorem Upper.bad_interval (hq : 1 ≤ q) {f : Paint q}
    (hb : Upper.Bad (h+1+2) f (Ico m N)) (hu : threshold q (h+1) ≤ t) (hm : m ≤ t) :
    N < endPoint (h+2) (q+1) t := by
  let a := reserve q (h+1)
  have ht : q+4 ≤ t := (le_max_left ..).trans hu
  have he := duration_reserve (explicitClock hq (h+1)) (descent hq hb)
  have hs : (explicitClock hq (h+1)).time m ≤ fast (plus a 3) t :=
    (space_ff hq hu hm).trans (shifted_ff a (by omega))
  calc
    N < fast (plus a 3) ((explicitClock hq (h+1)).time m) := he
    _ ≤ (fast (plus a 3))^[2] t := (fast_strict _).monotone hs
    _ ≤ (fast (plus a 3))^[t+1] t := fast_count _ _ (by omega)
    _ = fast (plus a 4) t := (plus_step _ _ _).symm
    _ ≤ endPoint (h+2) (q+1) t := ceiling_shift hq ht _

/-- Uniform in the arity, the number of colours, and the required size.
The ambient initial interval is zero-based, with endpoint excluded. -/
theorem ramsey_explicit (hr : 2 ≤ r) (hq : 1 ≤ q) (hm : m ≤ t)
    (ht : q+4 ≤ t) (hd : 4*r+5 ≤ t) : PH q m (r+1) (endPoint r (q+1) t) := by
  obtain ⟨h,rfl⟩ : ∃ h, r = h+2 := ⟨r-2,by omega⟩
  intro f
  let N := endPoint (h+2) (q+1) t
  by_contra miss
  have bad : Upper.Bad (h+1+2) f (Ico m N) := by
    intro Y hY hL hh
    obtain ⟨i,hi,h⟩ := hL
    exact miss ⟨Y,fun j hj => mem_range.mpr (mem_Ico.mp (hY hj)).2,
      (mem_Ico.mp (hY hi)).1.trans h,⟨i,hi,h⟩,hh⟩
  exact lt_irrefl N (Upper.bad_interval hq bad (by unfold threshold; omega) hm)

end
#print axioms Upper.bad_interval
#print axioms ramsey_explicit
end GPalette
