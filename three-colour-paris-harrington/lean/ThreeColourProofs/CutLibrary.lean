import ThreeColourProofs.CutLibraryBase
import ThreeColourProofs.PHArithmetic

/-!
Extract one case of the universal law without adding a level to the tower. After the first
reduction the conclusion is inverted at the value x. The height is kept and the budget m becomes
m+x.
-/
namespace GCut.Syntax
open DescentPH

variable {d l t m : ℕ} {Q : ℕ → ℕ → Prop}

theorem Z.eval_law (p : Z d t l [law Q]) (hm : 4 ≤ m) (ht : t ≤ m) :
    FinD d m l (insert (.all (fun x => ask (Q x))) ∅) := by
  have hh := p.eval (fun _ => 0) hm ht (fun i => Fin.elim0 i)
  simpa [view,ask] using hh

theorem Z.law_bound (p : Z d t l [law Q]) (hd : 2 ≤ d) (hm : 4 ≤ m) (hl : l ≤ m)
    (ht : t ≤ m) (x : ℕ) : ∃ y ≤ endPoint d (l+1) (4*(m+x)), Q x y := by
  obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
  let a := ofNatK l (show l < l+2 by omega)
  have h₀ : D (j+1) m (peak a (0+1)) (insert (.all (fun i => ask (Q i))) ∅) :=
    (p.eval_law hm ht).first hl (show l < l+2 by omega)
  have h₁ := (h₀.inv x).collapse
  rw [Nat.zero_add] at h₁
  have hs : Simple ∅ := by intro A hA; cases hA
  have h₂ := (h₁.ceiling (hs.add (.ask (Q x)))).question
  exact h₂.resolve_right (by simp [Solved])

theorem Z.law_diagonal (p : Z d t l [law Q]) (hd : 2 ≤ d) (x : ℕ) :
    ∃ y ≤ DescentPH.diagonal d (4*(level l t+x)), Q x y := by
  have hm : 4 ≤ level l t := le_max_left _ _
  have hl : l ≤ level l t := (le_max_left ..).trans (le_max_right ..)
  have ht : t ≤ level l t := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨y,hy,hQ⟩ := p.law_bound hd hm hl ht x
  exact ⟨y,hy.trans (tower_extract hd (by omega) (by omega) le_rfl),hQ⟩

#print axioms Z.eval_law
#print axioms Z.law_bound
#print axioms Z.law_diagonal

end GCut.Syntax
