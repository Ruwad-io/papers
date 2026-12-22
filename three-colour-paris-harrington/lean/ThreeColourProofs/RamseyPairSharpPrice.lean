import ThreeColourProofs.RamseyPairSharpLower
import ThreeColourProofs.RamseyPairLaw

/-! At fixed arity the height/term budget of a single binary
instance grows linearly in its required cardinality. -/
namespace GPalette
open DescentPH Pair GCut.Syntax
noncomputable section

variable {n m p : ℕ}

theorem binary_Z_linear_floor (hn : 4 ≤ n) (h : ZProof 2 n m p) :
    m ≤ p + 4*n + 10 := by
  obtain ⟨l,t,P,L,hl,ht,hP,hL,hZ⟩ := h
  have hr : 2 ≤ n-2 := by omega
  obtain ⟨i,hi,h⟩ := hZ.extract hr hL
  obtain ⟨N,hN,hph⟩ := hP i h
  have hx : 4*level l t ≤ 4*max 4 p := by unfold level; omega
  have hu : N ≤ endPoint (n-2) (p+5) 4 :=
    (hN.trans hi).trans (((endPoint_strict (by omega : 1 ≤ n-2)
      (by omega : 1 ≤ l+1)).monotone hx).trans ((endPoint_level hr
        (by omega : 1 ≤ l+1) (by omega : l+1 ≤ p+1) _).trans (sharp_absorb_four hr p)))
  by_contra! hsmall
  have he : PH 2 m (n-2+2) N := by rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]; exact hph
  exact (ramsey_binary_linear_lower hr (by omega : 1 ≤ p+5) (x := 4) (by omega) he).not_ge hu

theorem binary_Z_linear_band :
    ∃ C, ∀ {n m : ℕ}, 4 ≤ n → n ≤ m →
      ZProof 2 n m (C+5*m) ∧
      ∀ p, ZProof 2 n m p → m ≤ p+4*n+10 := by
  obtain ⟨C,hC⟩ := binary_ZProof
  refine ⟨C,?_⟩
  intro n m hn hm
  refine ⟨hC hn hm,?_⟩
  exact fun _ h => binary_Z_linear_floor hn h

end
#print axioms binary_Z_linear_floor
#print axioms binary_Z_linear_band
end GPalette

