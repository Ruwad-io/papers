import ThreeColourProofs.PaletteFourteen
import ThreeColourProofs.PHProofPrice

/-! The numerical Paris–Harrington theorem with explicit arity 10. -/
namespace GPalette
open DescentPH
noncomputable section

theorem three_iterates {n m c N : ℕ} (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hc : 3 ≤ c) (h : PH c m n N) : (H (n-2))^[n-4] m < N := by
  obtain ⟨hl,hu⟩ := Fourteen.witness_bound hn hm (early_endpoint (by omega) hm)
    (fun _ hy => later_endpoint (by omega) (hm.trans hy)) hc h
  rw [show n-4 = n-2-2 by omega]
  exact hl.trans hu

theorem three_colours {n m : ℕ} (hn : 10 ≤ n) (hm : n+1 ≤ m) :
    ¬ PH 3 m n ((H (n-2))^[n-4] m) :=
  fun h => (three_iterates hn hm le_rfl h).false

theorem two_thresholds {n : ℕ} (hn : 10 ≤ n) :
    (∀ N, PH 3 (n+1) (n-1) N → PH 2 (n+1) n N) ∧
    (∀ c ≥ 3, ∀ N, PH c (n+1) n N → (H (n-2))^[n-4] (n+1) < N) :=
  ⟨fun _ => binary_reduction (by omega),
    fun _ hc _ => three_iterates hn le_rfl hc⟩

theorem small_parameters {r z a t : ℕ} (hr : 2 ≤ r) (hz : 4 ≤ z)
    (ha : a ≤ z) (ht : t ≤ z) :
    2*a+1 ≤ H r z + 1 ∧ 3^(max 1 t + 1) ≤ H r z := by
  have up : (ff 2)^[4] z ≤ H r z := calc
    _ ≤ ff 3 z := ff_count 2 z (by omega)
    _ ≤ ff (z+1) z := ff_level (by omega) _
    _ ≤ H r z := H_omega hr z
  have hlin : ff 2 z ≤ (ff 2)^[4] z := ff_count 2 z (show 1 ≤ 4 by decide)
  have he := ff_two_exp (t := z) (a := 2) (q := 3) (d := z)
    (by omega) (by omega) (by omega) le_rfl
  have hh : max 1 t + 1 ≤ 2^z := (show max 1 t ≤ z by omega).trans_lt
    (Nat.lt_two_pow_self (n := z))
  have hl := Nat.pow_le_pow_right (by decide : 0 < 3) hh
  have hf := ff_two_lin z
  exact ⟨by omega,by omega⟩

/-- An arithmetic derivation entering Freund's estimate with normalized
    height a and term depth t must have one parameter larger than v. -/
theorem parameter_lower {n m c N a t : ℕ} (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hc : 3 ≤ c) (h : PH c m n N)
    (hk : N ≤ endPoint (n-2) (2*a+1) (3^(max 1 t + 1))) :
    v n m < max a t := by
  have hv := v_ge n m
  have hi := three_iterates hn hm hc h
  rw [show n-4 = (n-6)+1+1 by omega, Function.iterate_succ_apply',
    Function.iterate_succ_apply'] at hi
  by_contra! hsmall
  have hp := small_parameters (r := n-2) (z := v n m) (a := a) (t := t)
    (by omega) (by omega) (by omega) (by omega)
  exact hi.not_ge (hk.trans (tower_extract (by omega) (by omega) hp.1 hp.2))

end
end GPalette
#print axioms GPalette.three_iterates
#print axioms GPalette.three_colours
#print axioms GPalette.two_thresholds
#print axioms GPalette.parameter_lower
