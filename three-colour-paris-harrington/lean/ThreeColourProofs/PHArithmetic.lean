import ThreeColourProofs.PHCeiling
import ThreeColourProofs.CutSyntax

/-! Numerical witnesses for finite normalized derivations.
    True universal premises are allowed as false existential side formulas. -/
namespace GCut.Syntax
open DescentPH
noncomputable section

variable {r l t v : ℕ} {P : ℕ → Prop} {L : List (ℕ → Prop)}

def level (l t : ℕ) := max 4 (max l t)

theorem side_simple (L : List (ℕ → Prop)) : Simple (sides L) := by
  rintro A ⟨Q,_,rfl⟩
  exact .ask Q

theorem side_false (hL : ∀ Q ∈ L, ∀ i, ¬ Q i) : ¬ Solved (sides L) v := by
  rintro (⟨A,⟨Q,_,hQ⟩,_⟩ | ⟨q,⟨Q,hQL,hQ⟩,i,_,ht⟩)
  · cases hQ
  · have eq : Q i = q i := Form.atom.inj (congrFun (Form.ex.inj hQ) i)
    exact hL Q hQL i (eq.symm ▸ ht)

theorem Z.extract (p : Z r t l (goals P L)) (hr : 2 ≤ r)
    (hL : ∀ Q ∈ L, ∀ i, ¬ Q i) :
    ∃ i ≤ endPoint r (l+1) (4*level l t), P i := by
  have hm : 4 ≤ level l t := le_max_left _ _
  have hl : l ≤ level l t := (le_max_left ..).trans (le_max_right ..)
  have ht : t ≤ level l t := (le_max_right ..).trans (le_max_right ..)
  have h := (p.closed hm ht).ceiling hr hl ((side_simple L).add (.ask P))
  exact h.question.resolve_right (side_false hL)

theorem Z.diagonal (p : Z r t l (goals P L)) (hr : 2 ≤ r)
    (hL : ∀ Q ∈ L, ∀ i, ¬ Q i) :
    ∃ i ≤ DescentPH.diagonal r (4*level l t), P i := by
  obtain ⟨i,hi,h⟩ := p.extract hr hL
  have hl : l ≤ level l t := (le_max_left ..).trans (le_max_right ..)
  exact ⟨i,hi.trans (tower_extract hr (by omega) (by omega) le_rfl),h⟩

end
end GCut.Syntax
#print axioms GCut.Syntax.Z.extract
#print axioms GCut.Syntax.Z.diagonal
