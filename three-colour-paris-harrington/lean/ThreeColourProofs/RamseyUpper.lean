import ThreeColourProofs.RamseyUpperExplicit
import ThreeColourProofs.CutRise
import ThreeColourProofs.PHBoolean

/-!
Numerical upper bounds for fixed-colour Paris–Harrington numbers.
The finite derivations below are in the interpreted Z calculus.
No formal arithmetization of its interpreted matrices is claimed.
-/
namespace GPalette
open DescentPH GCut.Syntax Finset Upper
noncomputable section

variable {q r m N : ℕ} {Q : Rule}

/-- For fixed arity r+1 ≥ 3 and q ≥ 1 colours the input change is
primitive recursive. The k parameter of the endpoint is exactly q+1. -/
theorem ramsey_upper (hr : 2 ≤ r) (hq : 1 ≤ q) :
    ∃ p, Nat.Primrec p ∧ ∀ m, PH q m (r+1) (endPoint r (q+1) (p m)) := by
  refine ⟨fun m => m + max (q+4) (4*r+5),?_,fun m => ?_⟩
  · exact Primrec.nat_iff.mp (Primrec.nat_add.comp Primrec.id (Primrec.const _))
  · dsimp only
    exact ramsey_explicit hr hq (by omega) (by omega) (by omega)

theorem proves_ramsey (hr : 2 ≤ r) (hq : 1 ≤ q) {u : ℕ → ℕ} (hu : Primrec u) :
    ProvesLaw r (fun x N => PH q (u x) (r+1) N) := by
  obtain ⟨p,hp,H⟩ := ramsey_upper hr hq
  exact proves_majorized hr le_rfl (Nat.succ_pos q)
    (Primrec.nat_iff.mp ((Primrec.nat_iff.mpr hp).comp hu)) (fun x => ⟨_,le_rfl,H (u x)⟩)

/-- The gap between the known lower and upper grades is independent of k. -/
theorem scale_band (hr : 2 ≤ r) {k : ℕ} (hk : 4 ≤ k) :
    ¬ Grade r k (scaleLaw r k) ∧ Grade r (k+3*(r-1)+2) (scaleLaw r k) := by
  refine ⟨scale_above hr hk,fun x => ⟨_,le_rfl,?_⟩⟩
  exact ramsey_explicit hr (Nat.succ_pos (k+3*(r-1))) (by omega) (by omega) (by omega)

theorem fixed_arity_upper (hr : 2 ≤ r) : FixedArityUpper r := by
  intro k _
  apply proves_ramsey hr (Nat.succ_pos _)
  have h₀ := Primrec.nat_add.comp (Primrec.const k) Primrec.id
  have h₁ := Primrec.nat_mul.comp (Primrec.const 8) h₀
  exact Primrec.nat_add.comp (Primrec.nat_add.comp h₁ (Primrec.const (3*r))) (Primrec.const 3)

theorem proof_iff_below_ramsey (hr : 2 ≤ r) :
    ProvesLaw r Q ↔ BelowRamsey r Q := by
  obtain ⟨H,H'⟩ := scale_equivalence (Q := Q) hr (fixed_arity_upper hr)
  exact H.trans H'

namespace Stream

theorem gate_of_ramsey (A : Signal) (h : PH 3 m (r+2) N) : gate r A m N := by
  refine ⟨?_,fun i _ hi => le_of_not_gt (fun hl => (z_step r i).2 N hl ?_)⟩
  · obtain ⟨Y,hY,hm,_⟩ := h (fun _ => 0)
    exact hm.trans ((card_le_card hY).trans_eq (card_range _))
  · intro f
    obtain ⟨Y,hY,hm,h'⟩ := h f
    exact ⟨Y,hY,hi.trans hm,h'⟩

theorem gate_explicit (hr : 1 ≤ r) (A : Signal) (m : ℕ) :
    gate r A m (endPoint (r+1) 4 (max m (4*r+9))) :=
  gate_of_ramsey A (ramsey_explicit (by omega : 2 ≤ r+1) (by omega : 1 ≤ 3)
    (by omega) (by omega) (by omega))

/-- One grade works for all selectors and all ranks. Before the first
transition, simply return the input. -/
theorem gate_grade (hr : 1 ≤ r) (A : Signal) : Grade (r+1) 4 (gate r A) := by
  intro x
  by_cases hx : x < r+3
  · have hg := endPoint_grow (by omega : 1 ≤ r+1) (by omega : 1 ≤ 4) (8*(4+x))
    refine ⟨x,by omega,le_rfl,?_⟩
    intro i _ hi
    exact False.elim (hx.not_ge ((z_start r i).trans hi))
  · refine ⟨_,le_rfl,gate_of_ramsey A ?_⟩
    exact ramsey_explicit (by omega : 2 ≤ r+1) (by omega : 1 ≤ 3)
      (by omega) (by omega) (by omega)

theorem proves_gate (hr : 1 ≤ r) (A : Signal) : ProvesLaw (r+1) (gate r A) :=
  (proof_iff_slow (by omega : 2 ≤ r+1)).mpr ⟨4,le_rfl,gate_grade hr A⟩

theorem gate_rank (hr : 8 ≤ r) {A : Signal} :
    (ProvesLaw r (gate r A) ↔ ∃ J, ∀ j ≥ J, j ∉ A) ∧ ProvesLaw (r+1) (gate r A) :=
  ⟨empty_iff hr,proves_gate (by omega) A⟩

end Stream
end
#print axioms ramsey_upper
#print axioms proves_ramsey
#print axioms scale_band
#print axioms fixed_arity_upper
#print axioms proof_iff_below_ramsey
#print axioms Stream.gate_explicit
#print axioms Stream.gate_grade
#print axioms Stream.proves_gate
#print axioms Stream.gate_rank
end GPalette
