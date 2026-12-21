/-
# Part I — `cor:graded01` (graded Boolean relaxation)

The threshold `3n` of `thm:main`(i) holds for every *graded* circuit with `τ = n` at the output that is
right on `0/1` inputs, exact on `ℝ^{n×n}` or not.  The proof is that of `prop:redR` and `thm:main`(i)
with the hypothesis "exact" replaced by "graded and `τ_out = n`".
-/
import BoundedCoefficients.L_Main

open Finset Real Filter

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

variable {n : ℕ}

/-- Monotone reduction for graded circuits right on `0/1` inputs, slack `min(η, ⌊(Δ-n)/2⌋)`. -/
theorem red_graded01 (C : Circ (Fin n × Fin n)) (hg : Circ.Graded C) (hτ : Circ.tau C = n)
    (hC : ∀ G, Circ.eval (ind G) C = nu G) :
    let h : Finset (Fin n × Fin n) → Prop := fun G => (n : ℝ) ≤ Circ.posRail C (ind G)
    (∀ G H, G ⊆ H → h G → h H) ∧
    SeparatesWithSlack n h (Min.min (Circ.negDeg C) ((Circ.deg C - n) / 2)) ∧
    ∃ B : BCirc (Fin n × Fin n), (∀ G, B.eval G = decide (h G)) ∧
      B.size ≤ 4 * (n + 1) ^ 2 * (Circ.wires C + 1) := by
  intro h
  obtain ⟨hmono, ⟨hpm, -⟩, B, hB, hsize⟩ := prop_red01 C hC
  refine ⟨hmono, ⟨hpm, ?_⟩, B, hB, hsize⟩
  intro G hlt hG
  simp only [h] at hG
  have hgs := (Circ.lem_gsandwich (ind_inCube G) C hg).1
  have hb := (Circ.sandwich_b (ind_inCube G) C).1
  rw [hC] at hb hgs
  have hb' : (Circ.rail (ind G) 0 C).1 = Circ.posRail C (ind G) := rfl
  rw [hb', hτ] at hgs
  rw [hb'] at hb
  have h1 : (n : ℝ) ≤ nu G + Circ.negDeg C := by linarith
  have h2 : (3 * n : ℝ) ≤ 2 * nu G + Circ.deg C := by push_cast at hgs ⊢; linarith
  have h1' : n ≤ nu G + Circ.negDeg C := by exact_mod_cast h1
  have h2' : 3 * n ≤ 2 * nu G + Circ.deg C := by exact_mod_cast h2
  have hnu := nu_le G
  clear hgs hb hτ hb' h1 h2 hB hsize hpm hmono hC hg
  omega

/-- **`cor:graded01`**: `thm:main`(i) for graded circuits with `τ_out = n` that are right on `0/1` inputs. -/
theorem cor_graded01 : ∃ c > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ ε : ℝ,
    (n : ℝ) ^ (-(1 / 65 : ℝ)) ≤ ε → ε ≤ 1 → ∀ C : Circ (Fin n × Fin n),
    Circ.Graded C → Circ.tau C = n → (∀ G, Circ.eval (ind G) C = nu G) →
    ((Circ.deg C : ℝ) < (3 - 2 * ε) * n ∨ (Circ.negDeg C : ℝ) < (1 - ε) * n) →
    exp (c * log n ^ 2 / (log (log n) + log (4 / ε))) ≤ c₀ * (n : ℝ) ^ 2 * Circ.wires C := by
  obtain ⟨c, hc, N, hgap⟩ := thm_gap
  refine ⟨c, hc, 32, by norm_num, Max.max N 2, fun n hn ε hεn hε1 C hg hτ h01 hdeg => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hW := wires_pos C hn2 h01
  obtain ⟨-, hsep, B, hB, hsize⟩ := red_graded01 C hg hτ h01
  have hκ : ((Min.min (Circ.negDeg C) ((Circ.deg C - n) / 2) : ℕ) : ℝ) < (1 - ε) * n := by
    rcases hdeg with h | h
    · have : (((Circ.deg C - n) / 2 : ℕ) : ℝ) < (1 - ε) * n := by
        have h1 : (((Circ.deg C - n) / 2 : ℕ) : ℝ) * 2 ≤ ((Circ.deg C - n : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self _ 2
        have h2 := n_le_deg C h01
        rw [Nat.cast_sub h2] at h1; linarith
      exact lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) this
    · exact lt_of_le_of_lt (by exact_mod_cast min_le_left _ _) h
  have := separator_bound c N hgap hnN ε hεn hε1 _ _ hsep hκ B (fun G => by rw [hB G]; simp)
  refine this.trans ((by exact_mod_cast hsize : (B.size : ℝ) ≤ ((4 * (n + 1) ^ 2 * (Circ.wires C + 1) : ℕ) : ℝ)).trans
    (size_to_wires _ hW (by omega)))

end BoundedCoefficients

#print axioms BoundedCoefficients.cor_graded01
