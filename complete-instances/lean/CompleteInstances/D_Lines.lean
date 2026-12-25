/-
# Article D — instances of `LS_p`: the lifting `P_{p,k} → P_{p,k+1}` (`sec:fekete`) and the
line structure behind `prop:baseline`
-/
import CompleteInstances.D_Match

open Finset

set_option linter.unusedSectionVars false

namespace CompleteInstances

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- An instance of `LS_p` on the lines of `G` (`def:ls`): for each line `ℓ` and point `x ∈ ℓ`, the
literal on `v_x` in the clause `C_ℓ` is `v_x` if `Φ ℓ x = true` and `¬v_x` otherwise. An assignment
`v` satisfies `C_ℓ` iff some point `x ∈ ℓ` has `v x = Φ ℓ x`. -/
def LSSat (Φ : Finset G → G → Bool) (v : G → Bool) : Prop :=
  ∀ ℓ, IsLine ℓ → ∃ x ∈ ℓ, v x = Φ ℓ x

/-- `sec:fekete`, range of definition: an unsatisfiable instance on `G` gives an unsatisfiable
instance on `G'` for every injective additive map `G → G'` (e.g. `𝔽_p^k → 𝔽_p^{k+1}`, padding by a
zero coordinate): the clauses of `Φ` are put on the image lines, arbitrary clauses elsewhere. -/
theorem lift_unsat {G' : Type*} [AddCommGroup G'] [DecidableEq G'] [Nonempty G] (ι : G →+ G')
    (hι : Function.Injective ι) (Φ : Finset G → G → Bool) (hΦ : ∀ v, ¬ LSSat Φ v) :
    ∃ Φ' : Finset G' → G' → Bool, ∀ v', ¬ LSSat Φ' v' := by
  classical
  refine ⟨fun ℓ' y => Φ (ℓ'.preimage ι hι.injOn) (Function.invFun ι y), fun v' hv' => ?_⟩
  apply hΦ (v' ∘ ι)
  intro ℓ hℓ
  obtain ⟨y, hy, hyv⟩ := hv' (ℓ.image ι) (hℓ.map ι hι)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  refine ⟨x, hx, ?_⟩
  simp only [Function.comp_apply, hyv, Function.leftInverse_invFun hι x]
  congr 1
  ext z; simp [hι.eq_iff]

/-- `prop:baseline`, the key fact: for a linear form `φ : 𝔽_2^k → 𝔽_2` and a line `{x, y, z}`
(`x + y + z = 0`), the number of points of the line with `φ = 1` is `0` or `2`; in particular some
point of every line lies in the hyperplane `φ = 0`. -/
theorem baseline_line (φ : G →+ ZMod 2) {x y z : G} (h : x + y + z = 0) :
    (φ x = 0 ∨ φ y = 0 ∨ φ z = 0) ∧
    ¬ (φ x = 1 ∧ φ y = 0 ∧ φ z = 0) ∧ ¬ (φ x = 0 ∧ φ y = 1 ∧ φ z = 0) ∧
    ¬ (φ x = 0 ∧ φ y = 0 ∧ φ z = 1) ∧ ¬ (φ x = 1 ∧ φ y = 1 ∧ φ z = 1) := by
  have hs : φ x + φ y + φ z = 0 := by rw [← map_add, ← map_add, h, map_zero]
  generalize φ x = a at hs ⊢
  generalize φ y = b at hs ⊢
  generalize φ z = c at hs ⊢
  revert a b c; decide

/-- Numerical constants of the proof of `thm:U`, in polynomial form:
`18^{1/3} √18000 4^{1/3} < 558.1451` (i.e. `72² · 18000³ < 558.1451⁶`), `504 · 558.1451 < 281306`,
`√18000 / 6 < 22.37`, `558.1451 / 4^{1/3} ≥ 351.6` (i.e. `558.1451³ ≥ 4 · 351.6³`), `351.6 > 22.37`. -/
theorem thmU_constants :
    (72 : ℚ) ^ 2 * 18000 ^ 3 < (5581451 / 10000) ^ 6 ∧ (504 : ℚ) * (5581451 / 10000) < 281306 ∧
    (18000 : ℚ) < (6 * (2237 / 100)) ^ 2 ∧ 4 * (3516 / 10 : ℚ) ^ 3 ≤ (5581451 / 10000) ^ 3 ∧
    (2237 / 100 : ℚ) < 3516 / 10 := by
  norm_num

end CompleteInstances

#print axioms CompleteInstances.thmU_constants
#print axioms CompleteInstances.lift_unsat
#print axioms CompleteInstances.baseline_line
