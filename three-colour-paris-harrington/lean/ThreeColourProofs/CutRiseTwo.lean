import ThreeColourProofs.CutRiseOrdinal
import Mathlib.Computability.Primrec.Basic

/-! All inputs majorized by an arbitrary primitive recursive function
may be fed to a proved fast-growing law. The exponent is finite at rank two. -/
namespace GCut.Syntax
open DescentPH
noncomputable section
namespace Rise

variable {d n k h : ℕ}

theorem close_compose {F G : Rate n} (hd : 2 ≤ d) (mono : ∀ ρ, Monotone (G ρ))
    (p : Pr d [major F]) (q : Pr d [major G]) : Pr d [major (fun ρ x => G ρ (F ρ x))] := by
  let R : Rate n := fun ρ x => G ρ (F ρ x)
  have hc : Pr d [major R,(major G).dual] := by
    apply Pr.cut hd (major_neg F) _ _ (compose (by omega) mono (F := F)) p
    · simp [R,List.cons_subset]
    · simp [List.cons_subset]
  apply Pr.cut hd (major_neg G) _ _ hc q <;> simp [R,List.cons_subset]

theorem primitive_major (hd : 2 ≤ d) {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    Pr d [major (fun _ : Env 0 => f)] := by
  obtain ⟨l,h⟩ := Z.primitive_bound (Q := fun x y => f x ≤ y) hd hf
    (fun x => ⟨f x,le_rfl,le_rfl⟩)
  exact Pr.ofZ h

theorem affine (k : ℕ) : Nat.Primrec (fun x => 8*(k+x)) :=
  Primrec.nat_iff.mp (Primrec.nat_mul.comp (Primrec.const 8)
    (Primrec.nat_add.comp (Primrec.const k) Primrec.id))

theorem dominated (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hb : Boost d (tower h k)) {p : ℕ → ℕ} (hp : Nat.Primrec p) {Q : ℕ → ℕ → Prop}
    (hQ : ∀ x, ∃ y ≤ endPoint (h+2) k (p x), Q x y) :
    ∃ l t, Z d t l [law Q] := by
  have H := close_compose hd (fun _ => (endPoint_strict (by omega : 1 ≤ h+2) hk).monotone)
    (primitive_major hd hp) (boost_tower hd hk hb)
  obtain ⟨l,t,H⟩ := H
  have hh : Z d t l [law (fun x y => endPoint (h+2) k (p x) ≤ y)] := H
  refine ⟨_,_,Z.dominate_single hd hh ?_⟩
  intro x b hxb
  obtain ⟨y,hy,hQ⟩ := hQ x
  exact ⟨y,hy.trans hxb,hQ⟩

end Rise

theorem Z.two_levels {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∃ l t, Z d t l [law (fun x y => y = endPoint 2 k (8*(k+x)))] :=
  Rise.dominated hd hk (Rise.boost_finite hd (tower 0 k)) (Rise.affine k)
    (fun _ => ⟨_,le_rfl,rfl⟩)

end
#print axioms Rise.dominated
#print axioms Z.two_levels
end GCut.Syntax
