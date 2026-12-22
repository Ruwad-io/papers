import ThreeColourProofs.CutRiseTower
import ThreeColourProofs.PHUniversal

/-!
Majorants at all finite ranks and the exact law criterion for the
interpreted calculus Z. No axiom of arithmetic or fixed arity Ramsey
upper bound is assumed here.
-/
namespace GPalette
open DescentPH GCut.Syntax GCut.Syntax.Rise
noncomputable section
variable {d r k : ℕ} {p : ℕ → ℕ} {Q : Rule}

theorem proves_majorized (hr : 2 ≤ r) (hd : r ≤ d) (hk : 1 ≤ k)
    (hp : Nat.Primrec p) (hQ : ∀ x, ∃ y ≤ endPoint r k (p x), Q x y) :
    ProvesLaw d Q := by
  obtain ⟨h,rfl⟩ : ∃ h, r = h+2 := ⟨r-2,by omega⟩
  have hd' := hr.trans hd
  have H := close_compose hd' (fun _ => (endPoint_strict (by omega : 1 ≤ h+2) hk).monotone)
    (primitive_major hd' hp) (full_tower hd hk)
  obtain ⟨l,t,H⟩ := H
  have hh : Z d t l [law (fun x y => endPoint (h+2) k (p x) ≤ y)] := H
  refine ⟨_,_,Z.dominate_single hd' hh ?_⟩
  intro x b hxb
  obtain ⟨y,hy,hQ⟩ := hQ x
  exact ⟨y,hy.trans hxb,hQ⟩

theorem proves_bound (hr : 2 ≤ r) (hk : 1 ≤ k) : ProvesLaw r (BoundLaw r k) :=
  proves_majorized hr le_rfl hk (affine k) (fun _ => ⟨_,le_rfl,rfl⟩)

theorem proof_iff_slow (hr : 2 ≤ r) : ProvesLaw r Q ↔ Slow r Q :=
  bound_equivalence hr (fun _ hk => proves_bound hr (by omega))

theorem proof_iff_majorized (hr : 2 ≤ r) :
    ProvesLaw r Q ↔ ∃ k ≥ 1, ∃ p, Nat.Primrec p ∧
      ∀ x, ∃ y ≤ endPoint r k (p x), Q x y := by
  constructor
  · intro h
    obtain ⟨k,hk,hQ⟩ := slow_of_proof hr h
    exact ⟨k,by omega,_,affine k,hQ⟩
  · rintro ⟨k,hk,p,hp,hQ⟩
    exact proves_majorized hr le_rfl hk hp hQ

end
#print axioms GPalette.proves_majorized
#print axioms GPalette.proves_bound
#print axioms GPalette.proof_iff_slow
#print axioms GPalette.proof_iff_majorized
end GPalette
