/-
# Article D — Tyrrell's bound `γ₃ ≥ 2.218` proved (no longer an explicit hypothesis)

`TyrrellHyp` (`D_ThmE`, used in `rem:values` / `thm:E` with `C = 1`) is deduced here from Tyrrell's
explicit cap in `𝔽₃^{56232}` (F. Tyrrell, *New lower bounds for cap sets*, Discrete Anal. 2023:20),
as formalised in Lean 4 by google-deepmind/formal-papers-2022 (`arxiv/2209.10045`, Apache 2.0),
ported in `CompleteInstances/Ext/Papers/arxiv_2209_10045/` (see `Ext/README-EXT.md`):
* `Papers.arxiv_2209_10045.exists_capSet_56232`: a cap set of size `card56232`;
* `Papers.arxiv_2209_10045.root_56232_gt`: `2.218021 < card56232^{1/56232}`.
With `r_3(n) ≤ γ_3^n` (`r3_le_gamma`, proved in `D_ThmE`) this gives `γ_3 > 2.218021`.
-/
import CompleteInstances.D_ThmE2
import CompleteInstances.Ext.Papers.arxiv_2209_10045.LowerBounds

namespace CompleteInstances

/-- `PaperLib`'s cap sets are our caps. -/
lemma isCap_of_isCapSet {d : ℕ} {A : Finset (Fin d → ZMod 3)} (h : A.IsCapSet) :
    IsCap (G := V 3 d) A := by
  intro ℓ hℓ hl
  obtain ⟨x, y, z, hxy, -, -, rfl, hs⟩ := hl
  have hx : x ∈ A := hℓ (by simp)
  have hy : y ∈ A := hℓ (by simp)
  have hz : z ∈ A := hℓ (by simp)
  exact hxy (h x hx y hy z hz hs).1

/-- **Tyrrell's bound** (`TyrrellHyp`), now a theorem: `γ_3 > 2.218021`. -/
theorem gamma3_gt : (2.218021 : ℝ) < gamma3 := by
  obtain ⟨A, hA, hcard⟩ := Papers.arxiv_2209_10045.exists_capSet_56232
  have h1 : (Papers.arxiv_2209_10045.card56232 : ℝ) ≤ gamma3 ^ 56232 := by
    have := le_rG (isCap_of_isCapSet hA)
    rw [hcard] at this
    exact le_trans (by exact_mod_cast this) (r3_le_gamma 56232)
  have hγ : 0 ≤ gamma3 := by unfold gamma3; positivity
  have h2 := Papers.arxiv_2209_10045.root_56232_gt
  have h3 : (Papers.arxiv_2209_10045.card56232 : ℝ) ^ (1 / (56232 : ℝ)) ≤ gamma3 := by
    calc (Papers.arxiv_2209_10045.card56232 : ℝ) ^ (1 / (56232 : ℝ))
        ≤ (gamma3 ^ 56232) ^ (1 / (56232 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = gamma3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hγ]; norm_num
  linarith

/-- `TyrrellHyp` holds. -/
theorem tyrrell : TyrrellHyp := by
  unfold TyrrellHyp; have := gamma3_gt; linarith

/-- `thm:E`, `C = 1`, for `W₃`: `W_3(3) ≥ 11`, `W_3(4) ≥ 25`, now under `LowHyp` only. -/
theorem thmE_C1_W3' {c0 : ℝ} (h : LowHyp c0)
    (hC : ∀ k, 3 ≤ k → (W3 (2 * k) : ℝ) ≤ 1 * (W3 k : ℝ) ^ 2) : 11 ≤ W3 3 ∧ 25 ≤ W3 4 :=
  thmE_C1_W3 h tyrrell hC

end CompleteInstances

#print axioms CompleteInstances.tyrrell
#print axioms CompleteInstances.thmE_C1_W3'
