import ThreeColourProofs.RamseyPairExplicit
import ThreeColourProofs.RamseyPairBudget
import ThreeColourProofs.PHNormalized

/-!
For all binary instances, the proof height in Z is at most 5m
plus an absolute constant, and the term budget is one.
The statement measures the height of interpreted derivations.
It does not measure arithmetic formulas or encoded proofs.
-/
namespace GPalette
open DescentPH GCut.Syntax GCut.Syntax.Rise
noncomputable section

variable {m n N M : ℕ}

theorem PH.extend_right {c : ℕ} (h : PH c m n N) (hm : N ≤ M) : PH c m n M := by
  intro f
  obtain ⟨S,hS,h⟩ := h f
  exact ⟨S,hS.trans (Finset.range_mono hm),h⟩

theorem binary_Z_exact :
    ∃ C, ∀ {n m : ℕ}, 4 ≤ n → n ≤ m →
      Z (n-2) 1 (C+n+4*m+Nat.clog 2 (2*(m-n)+3)) [sentence (PH 2 m n)] := by
  obtain ⟨C,hC⟩ := top_sentence
  refine ⟨C,?_⟩
  intro n m hn hm
  let d := n-2
  let k := 2*(m-n)+2
  let t := max (4*n+5) (2*(m-n)+5)
  have ht : t+1 ≤ 2^(5*d+2*k) := by
    calc
      t+1 ≤ 8*(d+k+1) := by omega
      _ ≤ 2^3*2^(d+k) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ = 2^(3+(d+k)) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hp := hC (by omega : 2 ≤ d) (by omega : 1 ≤ k) t ht (PH 2 m n)
    (fun _ h => (ramsey_binary hn hm).extend_right h)
  exact Uniform.U.up hp (by rw [show k+1 = 2*(m-n)+3 by omega]; omega)

theorem binary_Z :
    ∃ C, ∀ {n m : ℕ}, 4 ≤ n → n ≤ m → Z (n-2) 1 (C+5*m) [sentence (PH 2 m n)] := by
  obtain ⟨C,hC⟩ := binary_Z_exact
  refine ⟨C+2,?_⟩
  intro n m hn hm
  have hh : Nat.clog 2 (2*(m-n)+3) ≤ m-n+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have hi := Nat.lt_two_pow_self (n := m-n)
    norm_num
    omega
  exact Uniform.U.up (hC hn hm) (by omega)

theorem binary_ZProof :
    ∃ C, ∀ {n m : ℕ}, 4 ≤ n → n ≤ m → ZProof 2 n m (C+5*m) := by
  obtain ⟨C,hC⟩ := binary_Z
  refine ⟨C,?_⟩
  intro n m hn hm
  exact ⟨C+5*m,1,PH 2 m n,[],le_rfl,by omega,fun i hi => ⟨i,le_rfl,hi⟩,
    by simp,hC hn hm⟩

end
#print axioms binary_Z_exact
#print axioms binary_Z
#print axioms binary_ZProof
end GPalette
