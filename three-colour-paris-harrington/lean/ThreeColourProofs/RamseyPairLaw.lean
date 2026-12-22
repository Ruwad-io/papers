import ThreeColourProofs.RamseyPairProof

/-!
The linear bound for the individual instances does not extend to
a single proof of their universal closure at the same rank.
-/
namespace GPalette
open DescentPH GCut.Syntax
noncomputable section

variable {r n k m x N : ℕ} {u : ℕ → ℕ} {P : Rule}

def binaryLaw (r : ℕ) : Rule := fun m N => PH 2 m (r+2) N

def binaryStart (r k : ℕ) := ramsey (r+1) (r+2) (k+3*(r-1)+1)

theorem binary_above (hr : 1 ≤ r) (hk : 1 ≤ k)
    (ht : binaryStart r k ≤ m) (hm : max k x + 3*r+3 ≤ m) (h : binaryLaw r m N) :
    endPoint r k x < N := by
  apply ramsey_cofinal hr hk hm
  intro f
  obtain ⟨S,hS,hc,hL,hh⟩ := h (test (r+1) f)
  exact ⟨S,hS,hc,hL,binary_test (by omega) (by omega) (by omega) (ht.trans hc) hh⟩

theorem binary_service (hr : 2 ≤ r) (h : ProvesLaw r P) :
    ∃ B, Z r 1 8 (relative P [fun x => binaryLaw r (B+8*x)]) := by
  obtain ⟨k,hk,hP⟩ := slow_of_proof hr h
  let B := binaryStart r k+8*k+3*r+3
  refine ⟨B,Z.dominate_given (by omega : 1 ≤ r) (List.mem_singleton_self _) ?_⟩
  intro x N h
  obtain ⟨y,hy,hQ⟩ := hP x
  exact ⟨y,hy.trans (binary_above (by omega : 1 ≤ r) (by omega : 1 ≤ k)
    (by unfold B; omega) (by unfold B; omega) h).le,hQ⟩

theorem binary_no_grade (hr : 2 ≤ r) (hk : 4 ≤ k)
    (hu : ∀ i, 16*i+3*r+3 ≤ u i) :
    ¬Grade r k (fun i => binaryLaw r (u i)) := by
  let i := binaryStart r k+k
  intro H
  obtain ⟨N,hN,h⟩ := H i
  have := hu i
  exact (binary_above (by omega : 1 ≤ r) (by omega : 1 ≤ k)
    (by unfold i at *; omega) (by unfold i at *; omega) h).not_ge hN

theorem binary_no_uniform (hr : 2 ≤ r) {p : ℕ → ℕ} (hp : Primrec p)
    (hu : ∀ i, i ≤ u (p i)) :
    ¬ProvesLaw r (fun i => binaryLaw r (u i)) := by
  intro H
  let v (i : ℕ) := p (16*i+3*r+3)
  have hv : Primrec v := hp.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.id)
      (Primrec.const (3*r))) (Primrec.const 3))
  obtain ⟨k,hk,hP⟩ := slow_of_proof hr H
  have ha := (Primrec.nat_iff.mpr (Rise.affine k)).comp hv
  have HH : ProvesLaw r (fun i => binaryLaw r (u (v i))) :=
    proves_majorized hr le_rfl (by omega : 1 ≤ k) (Primrec.nat_iff.mp ha) (fun i => hP (v i))
  obtain ⟨l,hl,hQ⟩ := slow_of_proof hr HH
  exact binary_no_grade (u := fun i => u (v i)) hr hl (fun _ => hu _) hQ

theorem binary_rank (hr : 2 ≤ r) :
    ¬ProvesLaw r (binaryLaw r) ∧ ProvesLaw (r+1) (binaryLaw r) :=
  ⟨binary_no_uniform (u := id) hr Primrec.id (fun _ => le_rfl),
    proves_ramsey (by omega : 2 ≤ r+1) (by decide : 1 ≤ 2) Primrec.id⟩

end
#print axioms binary_above
#print axioms binary_service
#print axioms binary_no_uniform
#print axioms binary_rank
end GPalette
