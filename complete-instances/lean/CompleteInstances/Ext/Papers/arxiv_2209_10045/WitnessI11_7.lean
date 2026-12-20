-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/WitnessI11_7.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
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
public import CompleteInstances.Ext.Papers.arxiv_2209_10045.TrieVerifier

/-!
# Explicit Constant-Weight Admissible Set Witness `I(11, 7)`

Formal verification via the kernel `TTrie` checker (`Papers.arxiv_2209_10045.TTrie`) of an
explicit constant-weight admissible ternary set `I(11, 7)` of size `Nat.choose 11 7 = 330` in
`Fin 11 → Fin 3`.

## Main declarations

* `Papers.arxiv_2209_10045.trieI11_7`: ternary trie encoding the 330 vectors of `I(11, 7)`.
* `Papers.arxiv_2209_10045.setI11_7`: finite subset of `Fin 11 → Fin 3` decoded from `trieI11_7`.
* `Papers.arxiv_2209_10045.isConstWeightAdmissible_setI11_7`: proof that `setI11_7` is
  `Finset.IsConstWeightAdmissible 11 7`.
* `Papers.arxiv_2209_10045.exists_constWeightAdmissible_11_7`: existential `I(11, 7)` lemma.

## Source correspondence

Supports Lemma `computer caps` (`I(11, 7)`), Theorem `thm:396`, and Lemma `metacoll` in
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_10045

/-- Explicit ternary trie witness for the constant-weight admissible set `I(11, 7)`. -/
def trieI11_7 : TTrie :=
  .n
    (.n
      (.n
        (.n
          (.n .e .e (.n .e (.n .e (.n .e (.n .e .e (.n .e (.n .e .l .e) .e)) .e) .e) .e))
          (.n .e .e (.n (.n .e (.n .e (.n .e .e (.n .e (.n .e .l .e) .e)) .e) .e) .e .e))
          (.n
            (.n .e (.n .e (.n .e (.n .e .e (.n .e (.n .e .l .e) .e)) .e) .e) .e)
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e))
        (.n
          (.n .e .e (.n (.n .e (.n .e (.n .e .e (.n .e (.n .e .l .e) .e)) .e) .e) .e .e))
          .e
          (.n
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e
            .e))
        (.n
          (.n
            (.n .e (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e)) .e) .e)
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e)
          (.n
            (.n (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e)) .e) .e .e)
            (.n
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e)
          .e))
      (.n
        (.n
          (.n .e .e (.n (.n .e (.n .e (.n .e .e (.n .e (.n .e .l .e) .e)) .e) .e) .e .e))
          .e
          (.n
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e
            .e))
        .e
        (.n
          (.n
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e
            .e)
          (.n
            (.n
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e
            (.n
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e)
              (.n
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e
                (.n
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e)
                  .e
                  (.n (.n (.n .l .e .e) .e .e) .e .e)))
              .e))
          .e))
      (.n
        (.n
          (.n
            (.n .e (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e)) .e) .e)
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e)
          (.n
            (.n (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e)) .e) .e .e)
            (.n
              (.n
                (.n .e .e (.n .e .e (.n .e (.n .e .l .e) .e)))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e)
          .e)
        (.n
          (.n
            (.n (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e)) .e) .e .e)
            (.n
              (.n
                (.n .e .e (.n .e .e (.n .e (.n .e .l .e) .e)))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e)
          .e
          .e)
        .e))
    (.n
      (.n
        (.n
          (.n .e .e (.n (.n .e (.n .e (.n .e .e (.n .e (.n .e .l .e) .e)) .e) .e) .e .e))
          .e
          (.n
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e
            .e))
        .e
        (.n
          (.n
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e
            .e)
          (.n
            (.n
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e
            (.n
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e)
              (.n
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e
                (.n
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e)
                  .e
                  (.n (.n (.n .l .e .e) .e .e) .e .e)))
              .e))
          .e))
      .e
      (.n
        (.n
          (.n
            (.n (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e)) .e) .e .e)
            (.n
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e)
          .e
          .e)
        (.n
          .e
          .e
          (.n
            (.n
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e)
                  .e)
                .e)
              (.n
                (.n
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e)
                  .e)
                .e
                .e)
              (.n
                .e
                (.n
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e)
                  .e
                  (.n (.n (.n .l .e .e) .e .e) .e .e))
                .e))
            (.n
              (.n (.n (.n .e (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e)) .e .e) .e .e)
              .e
              .e)
            (.n
              (.n
                .e
                (.n (.n .e (.n (.n .l .e .e) .e .e) .e) .e (.n (.n (.n .l .e .e) .e .e) .e .e))
                .e)
              (.n (.n (.n (.n (.n .e .e .l) .e .e) .e .e) .e .e) .e .e)
              .e)))
        .e))
    (.n
      (.n
        (.n
          (.n
            (.n .e (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e)) .e) .e)
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e)
          (.n
            (.n (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e)) .e) .e .e)
            (.n
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e)
          .e)
        (.n
          (.n
            (.n (.n .e (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e)) .e) .e .e)
            (.n
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e)
          .e
          .e)
        .e)
      (.n
        (.n
          (.n
            (.n
              .e
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e .e (.n .e .l .e)) (.n .e (.n .l .e .e) .e) (.n (.n .e .e .l) .e .e))
                  .e))
              .e)
            .e
            .e)
          (.n
            (.n
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e
            (.n
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e)
              (.n
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e
                (.n
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e)
                  .e
                  (.n (.n (.n .l .e .e) .e .e) .e .e)))
              .e))
          .e)
        (.n
          (.n
            (.n
              (.n
                (.n .e .e (.n .e (.n .e .e (.n .e .e .l)) .e))
                .e
                (.n
                  (.n .e (.n .e .e (.n .e .e .l)) .e)
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e))
              .e
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e))
            .e
            (.n
              (.n
                (.n
                  (.n .e .e (.n .e (.n .e .l .e) .e))
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e)
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e)
              (.n
                (.n
                  (.n (.n .e (.n .e .e .l) .e) (.n (.n .e .l .e) .e .e) (.n .e .e (.n .l .e .e)))
                  .e
                  (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))
                .e
                (.n
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e)
                  .e
                  (.n (.n (.n .l .e .e) .e .e) .e .e)))
              .e))
          .e
          (.n
            .e
            (.n
              (.n
                (.n
                  (.n (.n .e .e (.n .e .l .e)) .e .e)
                  (.n (.n (.n .e .e .l) .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e)
                  .e)
                .e
                .e)
              .e
              (.n .e (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e) .e))
            (.n
              (.n .e (.n (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e .e) .e .e) .e)
              (.n
                (.n
                  (.n (.n .e .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e)
                  .e
                  (.n (.n (.n .l .e .e) .e .e) .e .e))
                .e
                .e)
              .e)))
        .e)
      .e)

/-- Explicit `I(11, 7)` subset of `Fin 11 → Fin 3` of size `330`. -/
def setI11_7 : Finset (Fin 11 → Fin 3) :=
  trieI11_7.toFinset 11

private lemma trieI11_7_isClean : trieI11_7.isClean 11 = true := by rfl

private lemma trieI11_7_hasConstWeight : trieI11_7.hasConstWeight 11 7 = true := by rfl

private lemma trieI11_7_uniqueSupports : trieI11_7.uniqueSupports = true := by rfl

private lemma trieI11_7_size : trieI11_7.size 11 = Nat.choose 11 7 := by rfl

private lemma trieI11_7_c1 : trieI11_7.c1 = true := by
  refine TTrie.c1_node_of (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

/-- The finite set `setI11_7` is a constant-weight admissible set `I(11, 7)`. -/
theorem isConstWeightAdmissible_setI11_7 : Finset.IsConstWeightAdmissible 11 7 setI11_7 :=
  TTrie.isConstWeightAdmissible_of_checks trieI11_7_isClean trieI11_7_hasConstWeight
    trieI11_7_uniqueSupports trieI11_7_size trieI11_7_c1

/-- Existence of a constant-weight admissible set `I(11, 7)` (`computer caps`). -/
theorem exists_constWeightAdmissible_11_7 :
    ∃ S : Finset (Fin 11 → Fin 3), Finset.IsConstWeightAdmissible 11 7 S :=
  ⟨setI11_7, isConstWeightAdmissible_setI11_7⟩

end Papers.arxiv_2209_10045
