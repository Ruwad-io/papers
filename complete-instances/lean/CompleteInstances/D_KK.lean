/-
# Article D — `lem:kk` (clique counts of a `k`-uniform family), first assertions

Uses Lovász's real form of the Kruskal–Katona theorem, `Finset.choose_sub_le_card_shadow_iterate`,
from the Lean 4 library `PaperLib` (google-deepmind/formal-papers, Apache 2.0), ported in
`CompleteInstances/Ext/PaperLib/Combinatorics/SetFamily/LovaszShadow.lean` (see `Ext/README-EXT.md`);
the real binomial `binom x j` of the article is `Ring.choose x j`.

Proved here (`lem:kk`, first sentence): if `𝓜` is a family of `k`-sets (`k ≥ 1`) with
`|𝓜| = binom x k` for a real `x`, `k − 1 ≤ x`, then for every integer `y` with `k ≤ y ≤ x`,
`𝓜` has at most `binom x y` cliques with `y` elements.
-/
import CompleteInstances.D
import CompleteInstances.Ext.PaperLib.Combinatorics.SetFamily.LovaszShadow

open Finset

namespace CompleteInstances

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A clique of a family `𝓜` of `k`-sets: a set all of whose `k`-subsets belong to `𝓜`. -/
def IsKClique (k : ℕ) (𝓜 : Finset (Finset α)) (Y : Finset α) : Prop :=
  ∀ s ⊆ Y, s.card = k → s ∈ 𝓜

open Classical in
/-- The cliques with `y` elements. -/
noncomputable def kCliques (k : ℕ) (𝓜 : Finset (Finset α)) (y : ℕ) : Finset (Finset α) :=
  (powersetCard y univ).filter (IsKClique k 𝓜)

/-- The `(y−k)`-th shadow of the `y`-cliques lies in `𝓜`. -/
lemma shadow_kCliques_subset {k y : ℕ} (hky : k ≤ y) (𝓜 : Finset (Finset α)) :
    (shadow^[y - k] (kCliques k 𝓜 y)) ⊆ 𝓜 := by
  classical
  intro t ht
  rw [mem_shadow_iterate_iff_exists_card] at ht
  obtain ⟨u, hu, hdisj, hmem⟩ := ht
  simp only [kCliques, mem_filter, mem_powersetCard] at hmem
  obtain ⟨⟨-, hcard⟩, hcl⟩ := hmem
  refine hcl t subset_union_left ?_
  rw [card_union_of_disjoint hdisj, hu] at hcard
  omega

/-- **`lem:kk`**, first assertion: `#{y-cliques} ≤ binom x y` for `k ≤ y ≤ x`, where
`binom x k = |𝓜|` (the uniformity of `𝓜` is not needed). -/
theorem kk_cliques_le {k y : ℕ} (hk : 1 ≤ k) (hky : k ≤ y) {𝓜 : Finset (Finset α)}
    {x : ℝ} (hx : ((k - 1 : ℕ) : ℝ) ≤ x)
    (he : Ring.choose x k = 𝓜.card) (hyx : (y : ℝ) ≤ x) :
    ((kCliques k 𝓜 y).card : ℝ) ≤ Ring.choose x y := by
  classical
  by_contra hcon
  push Not at hcon
  have hy1 : 1 ≤ y := hk.trans hky
  -- choose `z` with `binom z y = #cliques`
  obtain ⟨z, hz, hzF⟩ := Ring.exists_choose_real_eq hy1 (Nat.cast_nonneg (kCliques k 𝓜 y).card)
  have hxy1 : ((y - 1 : ℕ) : ℝ) ≤ x := by
    have : ((y - 1 : ℕ) : ℝ) ≤ y := by exact_mod_cast Nat.sub_le y 1
    linarith
  -- `z > x`, by strict monotonicity of `binom · y`
  have hzx : x < z := by
    by_contra h
    push Not at h
    have := (Ring.strictMonoOn_choose_real hy1).monotoneOn hz hxy1 h
    linarith
  have hyz : (y : ℝ) ≤ z := hyx.trans hzx.le
  have hsized : ((kCliques k 𝓜 y : Finset (Finset α)) : Set (Finset α)).Sized y := by
    intro Y hY
    simp only [kCliques, coe_filter, mem_powersetCard] at hY
    exact hY.1.2
  have hL := Finset.choose_sub_le_card_shadow_iterate (k := y - k) (Nat.sub_le y k) hyz hsized
    hzF.le
  rw [Nat.sub_sub_self hky] at hL
  have hsub := card_le_card (shadow_kCliques_subset hky 𝓜)
  have hle : Ring.choose z k ≤ Ring.choose x k := by
    rw [he]; exact hL.trans (by exact_mod_cast hsub)
  have hlt := Ring.strictMonoOn_choose_real hk hx (hx.trans hzx.le) hzx
  simp only at hlt
  linarith

end CompleteInstances

#print axioms CompleteInstances.kk_cliques_le
