-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/WitnessS0.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
-- License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `PaperLib.`/`Papers.`/`TauCeti.` -> `CompleteInstances.Ext.<same>`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Tyrrell, "New Lower Bounds for Cap
   Sets", arXiv:2209.10045, https://arxiv.org/abs/2209.10045, DOI:
   https://doi.org/10.19086/da.91076. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.ExtendedCapProduct
public import CompleteInstances.Ext.Papers.arxiv_2209_10045.Defs
public import CompleteInstances.Ext.Papers.arxiv_2209_10045.TrieVerifier
public import CompleteInstances.Ext.Papers.arxiv_2209_10045.WitnessI11_7

/-!
# Explicit Meta-Extendable Collection `(S₀, S₁, S₂)` in Dimension 11

Formal verification of Lemma `metacoll` from `arXiv:2209.10045`: constructing an admissible set
`S₀ ⊆ I(11, 3)` of size `37` such that `(S₀, S₁, S₂)` is meta-extendable (`IsMetaExtendable`),
where `S₁ = setI11_7` is `I(11, 7)` and `S₂` is obtained from `S₁` by swapping `1 ↔ 2` in every
coordinate.

## Main declarations

* `Papers.arxiv_2209_10045.trieS0`: ternary trie encoding the 37 weight-3 vectors of `S₀`.
* `Papers.arxiv_2209_10045.setS0`: finite subset of `Fin 11 → Fin 3` decoded from `trieS0`.
* `Papers.arxiv_2209_10045.setS2`: coordinatewise `1 ↔ 2` swap of `setI11_7`.
* `Papers.arxiv_2209_10045.card_setS0`, `Papers.arxiv_2209_10045.ternaryWeight_setS0`,
  `Papers.arxiv_2209_10045.isAdmissibleTernary_setS0`: admissibility, size `37`, and constant
  weight `3` of `setS0`.
* `Papers.arxiv_2209_10045.isMetaExtendable_setS0_setI11_7`,
  `Papers.arxiv_2209_10045.exists_metaExtendable_11_7_37`: full `metacoll` verification.

## Source correspondence

Formalizes Lemma `metacoll` (`L357–364`) in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_10045

/-- Explicit ternary trie witness for `S₀ ⊆ I(11, 3)` of size `37`. -/
def trieS0 : TTrie :=
  .n
    (.n
      (.n
        (.n
          (.n
            (.n
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .e .l) .e))
                  .e
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e (.n .l .e .e)) .e))
                .e
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e (.n .l .e .e)) .e)
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                  .e))
              .e
              (.n (.n (.n (.n .e (.n .e .e .l) .e) .e .e) .e .e) .e .e))
            .e
            (.n
              (.n
                .e
                (.n
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e .e)
                  .e
                  (.n (.n (.n .l .e .e) .e .e) .e .e))
                .e)
              (.n (.n (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e .e) .e .e) .e .e)
              .e))
          .e
          (.n .e (.n .e .e (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e)) .e))
        .e
        (.n
          (.n .e (.n .e .e (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e)) .e)
          (.n
            (.n .e .e (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e))
            .e
            (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e))
          .e))
      (.n
        (.n
          (.n
            .e
            .e
            (.n
              (.n
                (.n (.n .e (.n (.n .l .e .e) .e .e) .e) .e .e)
                (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e)
                .e)
              (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e)
              .e))
          .e
          (.n
            (.n .e (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e)
            (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e)
            .e))
        .e
        (.n
          (.n .e (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e) .e)
          (.n (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e) .e .e)
          .e))
      .e)
    (.n
      (.n
        (.n
          (.n
            .e
            .e
            (.n
              (.n
                (.n (.n .e (.n (.n .l .e .e) .e .e) .e) .e .e)
                (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e)
                .e)
              (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e)
              .e))
          .e
          (.n
            (.n .e (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e)
            (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e)
            .e))
        .e
        (.n
          (.n .e (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e) .e)
          (.n (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e) .e .e)
          .e))
      .e
      (.n
        (.n
          (.n .e .e (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e))
          .e
          (.n (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e) .e .e))
        .e
        (.n (.n (.n (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e .e) .e .e) .e .e)))
    .e

/-- Explicit `S₀ ⊆ Fin 11 → Fin 3` of size `37` and constant weight `3`. -/
def setS0 : Finset (Fin 11 → Fin 3) :=
  trieS0.toFinset 11

/-- Swapped `I(11, 7)` admissible set `S₂` obtained by exchanging `1 ↔ 2` in `setI11_7`. -/
def setS2 : Finset (Fin 11 → Fin 3) :=
  trieI11_7.swap.toFinset 11

theorem setS0_eq : setS0 = trieS0.toFinset 11 := rfl

theorem setS2_eq : setS2 = trieI11_7.swap.toFinset 11 := rfl

private lemma trieS0_isClean : trieS0.isClean 11 = true := by rfl

private lemma trieS0_hasConstWeight : trieS0.hasConstWeight 11 3 = true := by rfl

private lemma trieS0_uniqueSupports : trieS0.uniqueSupports = true := by rfl

private lemma trieS0_size : trieS0.size 11 = 37 := by rfl

private lemma trieS0_c1 : trieS0.c1 = true := by rfl

/-- `setS0` has cardinality `37`. -/
theorem card_setS0 : setS0.card = 37 :=
  (TTrie.size_eq_card trieS0_isClean).trans trieS0_size

/-- Every vector in `setS0` has ternary weight `3`. -/
theorem ternaryWeight_setS0 : ∀ s ∈ setS0, Finset.ternaryWeight s = 3 := by
  rw [setS0_eq]
  exact TTrie.hasConstWeight_sound trieS0_hasConstWeight

/-- `setS0` is an admissible ternary set in `Fin 11 → Fin 3`. -/
theorem isAdmissibleTernary_setS0 : setS0.IsAdmissibleTernary := by
  rw [setS0_eq, Finset.isAdmissibleTernary_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    have hdiff :=
      TTrie.uniqueSupports_sound (d := 11) (t := trieS0) trieS0_uniqueSupports hx hy hne
    have hwx : Finset.ternaryWeight x = 3 :=
      TTrie.hasConstWeight_sound trieS0_hasConstWeight x hx
    have hwy : Finset.ternaryWeight y = 3 :=
      TTrie.hasConstWeight_sound trieS0_hasConstWeight y hy
    let sx := Finset.univ.filter fun i : Fin 11 ↦ x i ≠ 0
    let sy := Finset.univ.filter fun i : Fin 11 ↦ y i ≠ 0
    have hne_s : sx ≠ sy := by
      intro eq
      rcases hdiff with ⟨k, ⟨hk0, hk1⟩ | ⟨hk1, hk0⟩⟩
      · have hk_y : k ∈ sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩
        rw [← eq] at hk_y
        exact (Finset.mem_filter.mp hk_y).2 hk0
      · have hk_x : k ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩
        rw [eq] at hk_x
        exact (Finset.mem_filter.mp hk_x).2 hk0
    have hex1 : ∃ i, i ∈ sy \ sx := by
      by_contra h
      push Not at h
      have hsub : sy ⊆ sx := fun i hi ↦ by
        by_contra hi'
        exact h i (Finset.mem_sdiff.mpr ⟨hi, hi'⟩)
      exact hne_s (Finset.eq_of_subset_of_card_le hsub (by
        change Finset.ternaryWeight x ≤ Finset.ternaryWeight y; omega)).symm
    have hex2 : ∃ j, j ∈ sx \ sy := by
      by_contra h
      push Not at h
      have hsub : sx ⊆ sy := fun j hj ↦ by
        by_contra hj'
        exact h j (Finset.mem_sdiff.mpr ⟨hj, hj'⟩)
      exact hne_s (Finset.eq_of_subset_of_card_le hsub (by
        change Finset.ternaryWeight y ≤ Finset.ternaryWeight x; omega))
    rcases hex1 with ⟨i, hi⟩
    rcases hex2 with ⟨j, hj⟩
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi hj
    exact ⟨⟨i, by simpa using hi.2, hi.1.2⟩, ⟨j, hj.1.2, by simpa using hj.2⟩⟩
  · intro x hx y hy z hz hxy hyz hxz
    exact TTrie.c1_sound (d := 11) (t := trieS0) trieS0_c1 hx hy hz hxy hyz hxz

private lemma setS2_eq_swap :
    setS2 = setI11_7.image (fun s i ↦ Ternary.swapOneTwo (s i)) :=
  TTrie.toFinset_swap trieI11_7

/-- `setS2` is a constant-weight admissible set `I(11, 7)`. -/
theorem isConstWeightAdmissible_setS2 : Finset.IsConstWeightAdmissible 11 7 setS2 := by
  have h1 := isConstWeightAdmissible_setI11_7
  refine ⟨?_, ?_, ?_⟩
  · rw [setS2_eq_swap]
    exact h1.1.swapOneTwo
  · rw [setS2_eq_swap, Finset.card_image_of_injective _ (fun a b h ↦
      funext fun i ↦ Ternary.swapOneTwo_injective (congrFun h i))]
    exact h1.2.1
  · intro s hs
    rw [setS2_eq_swap, Finset.mem_image] at hs
    rcases hs with ⟨u, hu, rfl⟩
    have huw := h1.2.2 u hu
    simpa [Finset.ternaryWeight_def] using huw

private lemma trieS1_hasConstWeight : trieI11_7.hasConstWeight 11 7 = true := by rfl

private lemma trieS2_hasConstWeight : trieI11_7.swap.hasConstWeight 11 7 = true := by rfl

private lemma trieS0_c2_S1 : TTrie.c2 trieS0 trieI11_7 = true := by rfl

private lemma trieS0_c2_S2 : TTrie.c2 trieS0 trieI11_7.swap = true := by rfl

private lemma trieS0_c3_S1_S2 : TTrie.c3 trieS0 trieI11_7 trieI11_7.swap = true := by rfl

/-- The triple `(setS0, setI11_7, setS2)` is meta-extendable (`metacoll`). -/
theorem isMetaExtendable_setS0_setI11_7 :
    IsMetaExtendable setS0 setI11_7 setS2 := by
  have ha0 : (trieS0.toFinset 11).IsAdmissibleTernary := isAdmissibleTernary_setS0
  have ha1 : (trieI11_7.toFinset 11).IsAdmissibleTernary := isConstWeightAdmissible_setI11_7.1
  have ha2 : (trieI11_7.swap.toFinset 11).IsAdmissibleTernary := isConstWeightAdmissible_setS2.1
  exact TTrie.isMetaExtendable_of_checks ha0 ha1 ha2
    trieS0_hasConstWeight trieS1_hasConstWeight trieS2_hasConstWeight (by decide)
    trieS0_c2_S1 trieS0_c2_S2 trieS0_c3_S1_S2

/-- Existence of the meta-extendable collection `(S₀, S₁, S₂)` from Lemma `metacoll`. -/
theorem exists_metaExtendable_11_7_37 :
    ∃ (S₀ S₁ S₂ : Finset (Fin 11 → Fin 3)),
      IsMetaExtendable S₀ S₁ S₂ ∧
      Finset.IsConstWeightAdmissible 11 7 S₁ ∧
      Finset.IsConstWeightAdmissible 11 7 S₂ ∧
      S₀.card = 37 ∧
      (∀ s ∈ S₀, Finset.ternaryWeight s = 3) :=
  ⟨setS0, setI11_7, setS2, isMetaExtendable_setS0_setI11_7,
    isConstWeightAdmissible_setI11_7, isConstWeightAdmissible_setS2,
    card_setS0, ternaryWeight_setS0⟩

end Papers.arxiv_2209_10045
