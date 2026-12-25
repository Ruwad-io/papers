import ThreeColourProofs.RamseyPairTightBudget
import ThreeColourProofs.RamseyPairProof

/-! The binary upper bound with height C + 5n + 4(m-n)
and term depth one, uniformly in both parameters. -/
namespace GPalette
open DescentPH GCut.Syntax GCut.Syntax.Rise
noncomputable section

theorem binary_Z_tight :
    ∃ C, ∀ {n m : ℕ}, 4 ≤ n → n ≤ m →
      Z (n-2) 1 (C+n+4*m) [sentence (PH 2 m n)] := by
  obtain ⟨C,hC⟩ := top_sentence_tight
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
  exact Uniform.U.up hp (by omega)

theorem binary_ZProof_tight :
    ∃ C, ∀ {n m : ℕ}, 4 ≤ n → n ≤ m → ZProof 2 n m (C+n+4*m) := by
  obtain ⟨C,hC⟩ := binary_Z_tight
  refine ⟨C,?_⟩
  intro n m hn hm
  exact ⟨C+n+4*m,1,PH 2 m n,[],le_rfl,by omega,fun i hi => ⟨i,le_rfl,hi⟩,
    by simp,hC hn hm⟩

end
#print axioms binary_Z_tight
#print axioms binary_ZProof_tight
end GPalette
