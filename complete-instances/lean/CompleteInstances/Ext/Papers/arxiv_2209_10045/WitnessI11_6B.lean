-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/WitnessI11_6B.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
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

public import CompleteInstances.Ext.Papers.arxiv_2209_10045.TrieVerifier

/-!
# Branches 1 and 2 of the Explicit Admissible Set Witness `I(11, 6)`

Remaining sub-branches (`v 0 = 1` and `v 0 = 2`) of the constant-weight admissible ternary set
`I(11, 6)` in `Fin 11 → Fin 3`, together accounting for 252 vectors of weight 5 on the remaining 10
coordinates.

## Main declarations

* `Papers.arxiv_2209_10045.trieI11_6_a1`: depth-10 trie for the `v 0 = 1` branch of `I(11, 6)`.
* `Papers.arxiv_2209_10045.trieI11_6_a2`: depth-10 trie for the `v 0 = 2` branch of `I(11, 6)`.
* `Papers.arxiv_2209_10045.trieI11_6_a1_checks`, `Papers.arxiv_2209_10045.trieI11_6_a2_checks`:
  well-formedness, weight, support-uniqueness, size, and `c1` verification for branches 1 and 2.

## Source correspondence

Supports Lemma `computer caps` (`I(11, 6)`) in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_10045

/-- Branch `v 0 = 1` (depth 10, weight 5) of the `I(11, 6)` trie witness. -/
def trieI11_6_a1 : TTrie :=
  .n
    (.n
      (.n
        (.n
          .e
          .e
          (.n
            .e
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .l .e)) .e)
                (.n (.n .e .e (.n .e .e .l)) (.n .e .e (.n .l .e .e)) (.n (.n .e .e .l) .e .e))
                .e)
              (.n (.n .e (.n .e .e (.n .l .e .e)) .e) (.n (.n (.n .e .e .l) .e .e) .e .e) .e)
              (.n
                (.n (.n .e .e (.n .e .l .e)) .e (.n (.n .e .l .e) .e .e))
                (.n (.n .e .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e))
            .e))
        .e
        (.n
          (.n
            .e
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .l .e)) .e)
                (.n .e (.n (.n .e .e .l) .e (.n .l .e .e)) .e)
                (.n (.n .e .e (.n .e .l .e)) .e .e))
              (.n (.n .e .e (.n (.n .e .l .e) (.n .l .e .e) .e)) .e .e)
              (.n
                (.n (.n .e .e (.n .e .l .e)) .e .e)
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e))
            .e)
          (.n
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .e .l)) .e)
                .e
                (.n (.n .e .e (.n .e .l .e)) .e (.n (.n .e .l .e) (.n .l .e .e) .e)))
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e))
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e))
            (.n (.n (.n .e (.n .e .e (.n .l .e .e)) .e) .e .e) .e .e)
            (.n
              (.n
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) .e)
                .e
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e))
              .e
              (.n
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e)))
          .e))
      .e
      (.n
        (.n
          (.n
            .e
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .e .l)) .e)
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) .e)
                (.n .e (.n .e .e (.n .l .e .e)) .e))
              (.n
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) .e)
                .e
                (.n (.n .e (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e))
              (.n (.n .e (.n .e .e (.n .l .e .e)) .e) (.n (.n (.n .e .e .l) .e .e) .e .e) .e))
            .e)
          (.n
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .e .l)) .e)
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) .e)
                (.n .e (.n .e .e (.n .l .e .e)) .e))
              (.n
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) .e)
                .e
                (.n (.n .e (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e))
              (.n (.n .e (.n .e .e (.n .l .e .e)) .e) (.n (.n (.n .e .e .l) .e .e) .e .e) .e))
            .e
            (.n
              (.n
                (.n (.n .e (.n .e .e .l) .e) .e .e)
                .e
                (.n (.n .e (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e))
              .e
              (.n
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e)))
          .e)
        (.n
          (.n
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .e .l)) .e)
                .e
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e)))
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e))
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e))
            .e
            (.n
              (.n
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) .e)
                .e
                (.n (.n .e (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e))
              .e
              (.n
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e)))
          .e
          (.n
            (.n
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e))
                (.n (.n .e .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e)
              (.n
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e
                (.n (.n (.n .l .e .e) .e .e) .e .e))
              .e)
            .e
            (.n
              (.n
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e)
              (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e)
              .e)))
        .e))
    .e
    (.n
      (.n
        (.n
          (.n
            (.n
              (.n .e (.n .e .e (.n .e (.n .e .e .l) .e)) .e)
              (.n
                (.n .e .e (.n .e (.n .e .l .e) .e))
                (.n .e .e (.n .e (.n .l .e .e) .e))
                (.n (.n .e (.n .e .l .e) .e) (.n (.n .e .l .e) .e .e) .e))
              .e)
            .e
            .e)
          .e
          .e)
        (.n
          (.n
            (.n .e .e (.n .e (.n (.n .e .e (.n .l .e .e)) .e .e) .e))
            .e
            (.n
              (.n
                (.n (.n .e .e (.n .e .l .e)) .e (.n (.n .e .l .e) .e .e))
                (.n (.n .e .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e)
              (.n .e .e (.n (.n (.n .l .e .e) .e .e) .e .e))
              .e))
          (.n
            .e
            (.n
              (.n
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e
                (.n (.n (.n .l .e .e) .e .e) .e .e))
              .e
              (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e))
            .e)
          .e)
        .e)
      (.n
        (.n
          (.n
            .e
            .e
            (.n
              (.n
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) (.n .e (.n .l .e .e) .e))
                .e
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e))
              .e
              (.n
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e)))
          .e
          (.n
            (.n
              (.n
                (.n .e (.n .e .e (.n .l .e .e)) .e)
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e)
              (.n
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e
                (.n (.n (.n .l .e .e) .e .e) .e .e))
              .e)
            .e
            (.n
              (.n
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e)
              (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e)
              .e)))
        .e
        (.n
          (.n
            (.n
              (.n
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) (.n .e (.n .l .e .e) .e))
                .e
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e))
              .e
              (.n
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e))
            .e
            .e)
          .e
          (.n
            (.n
              (.n
                (.n (.n .e (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e)
              (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e)
              .e)
            .e
            .e)))
      (.n
        .e
        .e
        (.n
          (.n .e (.n (.n (.n (.n (.n .e .l .e) .e .e) .e .e) .e .e) .e .e) .e)
          .e
          (.n (.n (.n (.n (.n (.n .e .l .e) .e .e) .e .e) .e .e) .e .e) .e .e))))

/-- Branch `v 0 = 2` (depth 10, weight 5) of the `I(11, 6)` trie witness. -/
def trieI11_6_a2 : TTrie :=
  .n
    (.n
      (.n
        (.n
          (.n
            (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .l .e)) .e)) .e)
            (.n
              (.n .e (.n .e .e (.n .e (.n .e .e .l) .e)) .e)
              (.n
                (.n .e .e (.n .e (.n .e .e .l) .e))
                .e
                (.n (.n .e (.n .e .l .e) .e) (.n (.n .e .l .e) .e .e) (.n .e (.n .l .e .e) .e)))
              .e)
            .e)
          (.n
            (.n
              (.n .e (.n .e .e (.n .e (.n .e .e .l) .e)) .e)
              (.n
                (.n .e .e (.n .e (.n .e .e .l) .e))
                .e
                (.n (.n .e (.n .e .l .e) .e) (.n (.n .e .l .e) .e .e) (.n .e (.n .l .e .e) .e)))
              .e)
            .e
            .e)
          .e)
        (.n
          (.n
            (.n
              (.n .e (.n .e .e (.n .e (.n .e .e .l) .e)) .e)
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e (.n .e .e .l) .e) .e .e)
                (.n .e (.n (.n .e .l .e) (.n .l .e .e) .e) .e))
              .e)
            .e
            .e)
          .e
          .e)
        .e)
      (.n
        (.n
          (.n
            (.n
              (.n .e (.n .e .e (.n .e (.n .e .e .l) .e)) .e)
              (.n
                (.n .e .e (.n .e (.n .e .l .e) .e))
                (.n .e .e (.n .e (.n .l .e .e) .e))
                (.n (.n .e (.n .e .l .e) .e) (.n (.n .e .l .e) .e .e) .e))
              .e)
            .e
            .e)
          (.n
            .e
            .e
            (.n
              (.n
                (.n .e (.n (.n .e .e .l) .e .e) (.n .e (.n .l .e .e) .e))
                .e
                (.n (.n (.n .e .l .e) .e .e) .e .e))
              .e
              .e))
          .e)
        (.n
          (.n
            .e
            .e
            (.n
              (.n (.n .e .e (.n .e (.n .l .e .e) .e)) .e (.n (.n (.n .e .l .e) .e .e) .e .e))
              .e
              .e))
          .e
          (.n (.n (.n .e (.n (.n (.n .e .e .l) .e .e) .e .e) .e) .e .e) .e .e))
        .e)
      .e)
    (.n
      (.n
        (.n
          (.n
            .e
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .e .l)) .e)
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) .e)
                (.n .e (.n .e .e (.n .l .e .e)) .e))
              (.n
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) .e)
                .e
                (.n (.n .e (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e))
              (.n (.n .e (.n .e .e (.n .l .e .e)) .e) (.n (.n (.n .e .e .l) .e .e) .e .e) .e))
            .e)
          (.n
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .e .l)) .e)
                (.n .e (.n (.n .e .e .l) .e .e) .e)
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) .e))
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e))
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e))
            .e
            (.n
              (.n
                (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .e .l) .e .e) (.n .e (.n .l .e .e) .e))
                .e
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e))
              .e
              (.n
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e)))
          .e)
        (.n
          (.n
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .e .l)) .e)
                .e
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e)))
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e))
                (.n (.n (.n .e .e .l) .e .e) .e (.n (.n .l .e .e) .e .e))
                .e))
            .e
            (.n
              (.n (.n .e (.n .e .e (.n .l .e .e)) .e) (.n (.n (.n .e .e .l) .e .e) .e .e) .e)
              (.n (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e)) .e .e)
              .e))
          .e
          (.n
            (.n
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e))
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e)
              (.n
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e
                (.n (.n (.n .l .e .e) .e .e) .e .e))
              .e)
            .e
            .e))
        .e)
      (.n
        (.n
          (.n
            (.n
              (.n
                (.n .e (.n .e .e (.n .e .e .l)) .e)
                .e
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e)))
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) (.n (.n .e .l .e) .e .e))
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e (.n (.n .l .e .e) .e .e))
                .e))
            .e
            .e)
          .e
          .e)
        (.n
          (.n
            .e
            .e
            (.n
              (.n
                (.n (.n .e (.n .l .e .e) .e) (.n (.n .l .e .e) .e .e) .e)
                (.n (.n (.n .l .e .e) .e .e) .e .e)
                .e)
              (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e)
              .e))
          .e
          .e)
        .e)
      .e)
    (.n
      .e
      (.n
        (.n
          .e
          .e
          (.n
            (.n (.n (.n (.n .e .e (.n .e .l .e)) .e (.n (.n .e .l .e) .e .e)) .e .e) .e .e)
            .e
            .e))
        .e
        .e)
      (.n .e .e (.n .e (.n .e (.n (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e .e) .e) .e)))

/-- Verification checks for `trieI11_6_a1`. -/
theorem trieI11_6_a1_checks :
    trieI11_6_a1.isClean 10 = true ∧
    trieI11_6_a1.hasConstWeight 10 5 = true ∧
    trieI11_6_a1.uniqueSupports = true ∧
    trieI11_6_a1.size 10 = 154 ∧
    trieI11_6_a1.c1 = true := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  refine TTrie.c1_node_of (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

/-- Verification checks for `trieI11_6_a2`. -/
theorem trieI11_6_a2_checks :
    trieI11_6_a2.isClean 10 = true ∧
    trieI11_6_a2.hasConstWeight 10 5 = true ∧
    trieI11_6_a2.uniqueSupports = true ∧
    trieI11_6_a2.size 10 = 98 ∧
    trieI11_6_a2.c1 = true := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  refine TTrie.c1_node_of (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

end Papers.arxiv_2209_10045
