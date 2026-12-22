import ThreeColourProofs.UniformRiseHalfSharp
import ThreeColourProofs.RelBoundTower

/-!
At every rank d ≥ 2 the price of level k is at least 2k−2, even if an arbitrary depth of terms
is allowed.
-/
namespace DescentPH.Seed
noncomputable section

theorem jump_over_shift (g : Seed) {d i j m x : ℕ} (hd : 2 ≤ d) (hij : i < j)
    (hx : 1 ≤ x) (hm : m ≤ x) : g.endPoint d i (m+x) < g.endPoint d j x := by
  have hh : g.run x ≤ g.endPoint d i x := by
    cases d with
    | zero => exact le_rfl
    | succ d => exact g.lower _ _
  have hg : m+x < g.endPoint d i x := by have := g.big x; omega
  have hu := iterates_mono (f := g.endPoint d i)
    (fun y => (g.endPoint_grow d i y).le) x (show 2 ≤ x+1 by omega)
  exact (g.endPoint_strict d i hg).trans_le
    (hu.trans ((g.endPoint_step hd i x).trans (g.endPoint_level hd hij x)))

end
end DescentPH.Seed

namespace GCut.Syntax
open DescentPH Rise
noncomputable section
variable {d k l t : ℕ} {P : Rule} {L : List Rule} {g : Seed}

theorem Z.height_lower (p : Z d t l (relative P L)) (hd : 2 ≤ d) (hL : Answers g L)
    {x₀ : ℕ} (hP : ∀ x ≥ x₀, ∀ y, P x y → g.endPoint d k x ≤ y) : 2*k ≤ l+2 := by
  let m := shift l t
  have hm : 4 ≤ m := le_max_left ..
  let x := max m x₀
  obtain ⟨y,hy,h⟩ := p.seed_bound_sharp hd hL hm (by unfold m shift; omega)
    (by unfold m shift; omega) x
  by_contra! hsmall
  have hx : m ≤ x := le_max_left ..
  have hlt : l/2+1 < k := by omega
  exact (g.jump_over_shift hd hlt (by omega) hx).not_ge ((hP x (le_max_right ..) y h).trans hy)

namespace Rise

theorem seeded_height_lower (hd : 2 ≤ d) (p : Z d t l
    [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual]) :
    2*k ≤ l+2 := by
  let P : Rule := fun x y => g.endPoint d k x ≤ y
  let Q : Rule := fun x y => g.run x ≤ y
  have hL : Answers g [Q] := by
    intro R hR x
    rw [List.mem_singleton.mp hR]
    exact ⟨g.run x,le_rfl,le_rfl⟩
  have hp : Z d t l (relative P [Q]) := p
  exact hp.height_lower hd hL (k := k) (x₀ := 0) (fun _ _ _ h => h)

theorem no_unit_slope (hd : 2 ≤ d) (g : Seed) (C : ℕ) :
    ¬ ∀ k, ∃ t, Z d t (k+C)
      [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] := by
  intro h
  obtain ⟨t,p⟩ := h (C+3)
  have := seeded_height_lower hd p
  omega

end Rise
end
#print axioms Z.height_lower
#print axioms Rise.seeded_height_lower
#print axioms Rise.no_unit_slope
end GCut.Syntax
