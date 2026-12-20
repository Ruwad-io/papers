-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/WitnessI10_6.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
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
# Explicit Constant-Weight Admissible Set Witness `I(10, 6)`

Formal verification via the kernel `TTrie` checker (`Papers.arxiv_2209_10045.TTrie`) of an
explicit constant-weight admissible ternary set `I(10, 6)` of size `Nat.choose 10 6 = 210` in
`Fin 10 → Fin 3`.

## Main declarations

* `Papers.arxiv_2209_10045.trieI10_6`: ternary trie encoding the 210 vectors of `I(10, 6)`.
* `Papers.arxiv_2209_10045.setI10_6`: finite subset of `Fin 10 → Fin 3` decoded from `trieI10_6`.
* `Papers.arxiv_2209_10045.isConstWeightAdmissible_setI10_6`: proof that `setI10_6` is
  `Finset.IsConstWeightAdmissible 10 6`.
* `Papers.arxiv_2209_10045.exists_constWeightAdmissible_10_6`: existential `I(10, 6)` lemma.

## Source correspondence

Supports Lemma `computer caps` (`I(10, 6)`) in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_10045

/-- Explicit ternary trie witness for the constant-weight admissible set `I(10, 6)`. -/
def trieI10_6 : TTrie :=
  .n
    (.n
      (.n
        (.n
          (.n .e .e (.n .e (.n .e (.n .e (.n .e (.n .e .l .e) .e) .e) .e) .e))
          (.n
            (.n .e (.n .e (.n .e .e (.n .e .e (.n .e .l .e))) .e) .e)
            (.n
              (.n .e (.n .e .e (.n .e .e (.n .e .l .e))) .e)
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e)
          .e)
        (.n
          .e
          (.n
            (.n
              (.n .e .e (.n .e (.n .e (.n .e .e .l) .e) .e))
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e
            (.n
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e)
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))))
          .e)
        (.n
          (.n
            (.n .e (.n .e (.n .e .e (.n .e .e (.n .e .l .e))) .e) .e)
            (.n
              (.n .e (.n .e .e (.n .e .e (.n .e .l .e))) .e)
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e)
          .e
          .e))
      (.n
        (.n
          .e
          (.n
            (.n
              (.n .e (.n .e .e (.n .e .e (.n .e .l .e))) .e)
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e
            (.n
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e)
              (.n .e (.n .e (.n (.n .l .e .e) .e .e) .e) .e)
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e .e))))
          .e)
        .e
        .e)
      (.n
        (.n
          (.n
            (.n .e (.n .e (.n .e .e (.n .e .e (.n .e .l .e))) .e) .e)
            (.n
              (.n .e (.n .e .e (.n .e .e (.n .e .l .e))) .e)
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e)
          .e
          .e)
        (.n
          (.n
            (.n
              (.n .e .e (.n .e (.n .e (.n .e .e .l) .e) .e))
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e
            (.n
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e)
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))))
          .e
          (.n
            (.n
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .l .e) (.n .l .e .e) .e))
                .e)
              (.n .e (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e)
              (.n
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .l .e) (.n .l .e .e) .e))
                .e
                (.n .e .e (.n (.n .l .e .e) .e .e))))
            (.n
              (.n
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .l .e) (.n .l .e .e) .e))
                .e
                (.n .e .e (.n (.n .l .e .e) .e .e)))
              (.n (.n .e .e (.n (.n .l .e .e) .e .e)) (.n (.n (.n .l .e .e) .e .e) .e .e) .e)
              .e)
            (.n
              (.n .e (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e)
              .e
              (.n (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e .e))))
        .e))
    (.n
      (.n
        (.n
          (.n
            (.n .e (.n .e .e (.n .e (.n .e (.n .e .e .l) .e) .e)) .e)
            (.n
              (.n .e (.n .e .e (.n .e .e (.n .e .l .e))) .e)
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e)
          .e
          .e)
        (.n
          (.n
            (.n
              (.n .e .e (.n .e (.n .e (.n .e .e .l) .e) .e))
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e
            (.n
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e)
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))))
          .e
          (.n
            (.n
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .l .e) (.n .l .e .e) .e))
                .e)
              (.n .e (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e)
              (.n
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .l .e) (.n .l .e .e) .e))
                .e
                (.n .e .e (.n (.n .l .e .e) .e .e))))
            (.n
              (.n
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .l .e) (.n .l .e .e) .e))
                .e
                (.n .e .e (.n (.n .l .e .e) .e .e)))
              (.n (.n .e .e (.n (.n .l .e .e) .e .e)) (.n (.n (.n .l .e .e) .e .e) .e .e) .e)
              .e)
            (.n
              (.n .e (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e)
              .e
              (.n (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e .e))))
        .e)
      (.n
        (.n
          (.n
            (.n
              (.n .e .e (.n .e (.n .e (.n .e .e .l) .e) .e))
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e
            (.n
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e)
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))))
          .e
          (.n
            (.n
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .l .e) (.n .l .e .e) .e))
                .e)
              (.n .e (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e)
              (.n
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .l .e) (.n .l .e .e) .e))
                .e
                (.n .e .e (.n (.n .l .e .e) .e .e))))
            (.n
              (.n
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .l .e) (.n .l .e .e) .e))
                .e
                (.n .e .e (.n (.n .l .e .e) .e .e)))
              (.n (.n .e .e (.n (.n .l .e .e) .e .e)) (.n (.n (.n .l .e .e) .e .e) .e .e) .e)
              .e)
            (.n
              (.n .e (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e)
              .e
              (.n (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e .e))))
        .e
        (.n
          (.n
            (.n
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n .e .e (.n (.n .e .e .l) .e (.n .l .e .e))))
              (.n (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e))) .e .e)
              .e)
            .e
            .e)
          (.n
            (.n
              (.n
                (.n .e (.n .e .e (.n .l .e .e)) .e)
                .e
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e .e))
              (.n (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e .e) .e .e)
              .e)
            .e
            .e)
          (.n
            (.n .e .e (.n .e (.n (.n (.n .l .e .e) .e .e) .e .e) .e))
            (.n (.n (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e .e) .e .e) .e .e)
            (.n
              (.n (.n .e (.n (.n .l .e .e) .e .e) .e) .e .e)
              (.n (.n (.n (.n .l .e .e) .e .e) .e .e) .e .e)
              .e))))
      .e)
    (.n
      (.n
        (.n
          .e
          (.n
            (.n
              (.n .e .e (.n .e (.n .e (.n .e .e .l) .e) .e))
              .e
              (.n
                (.n .e .e (.n .e .e (.n .e .l .e)))
                .e
                (.n (.n .e (.n .e .e .l) .e) .e (.n (.n .e .e .l) .e (.n .l .e .e)))))
            .e
            (.n
              (.n
                (.n .e (.n .e (.n .e .e .l) .e) .e)
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e)
              .e
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .l .e) (.n .l .e .e) .e) .e)
                .e
                (.n (.n (.n .e .l .e) (.n .l .e .e) .e) .e (.n (.n .l .e .e) .e .e)))))
          .e)
        .e
        .e)
      (.n
        .e
        .e
        (.n
          (.n
            (.n
              (.n .e (.n (.n .e .e (.n .e .l .e)) .e .e) .e)
              (.n .e (.n (.n (.n .e .e .l) .e (.n .l .e .e)) (.n (.n .l .e .e) .e .e) .e) .e)
              .e)
            (.n
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n .e .e (.n .l .e .e)) .e)
                .e
                (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e .e))
              .e
              .e)
            (.n
              (.n (.n .e (.n (.n .e .e .l) .e .e) .e) (.n .e (.n (.n .l .e .e) .e .e) .e) .e)
              (.n (.n (.n (.n .e .e .l) .e (.n .l .e .e)) .e .e) .e .e)
              (.n (.n .e (.n (.n .l .e .e) .e .e) .e) .e (.n (.n (.n .l .e .e) .e .e) .e .e))))
          (.n
            (.n
              (.n
                (.n (.n .e .e (.n .e .l .e)) (.n (.n .e .e .l) .e .e) .e)
                (.n .e (.n (.n .l .e .e) .e .e) .e)
                .e)
              .e
              .e)
            .e
            .e)
          (.n
            (.n .e (.n (.n .e .e (.n (.n .l .e .e) .e .e)) .e .e) .e)
            (.n (.n .e .e (.n (.n (.n .l .e .e) .e .e) .e .e)) .e .e)
            .e)))
      .e)

/-- Explicit `I(10, 6)` subset of `Fin 10 → Fin 3` of size `210`. -/
def setI10_6 : Finset (Fin 10 → Fin 3) :=
  trieI10_6.toFinset 10

private lemma trieI10_6_isClean : trieI10_6.isClean 10 = true := by rfl

private lemma trieI10_6_hasConstWeight : trieI10_6.hasConstWeight 10 6 = true := by rfl

private lemma trieI10_6_uniqueSupports : trieI10_6.uniqueSupports = true := by rfl

private lemma trieI10_6_size : trieI10_6.size 10 = Nat.choose 10 6 := by rfl

private lemma trieI10_6_c1 : trieI10_6.c1 = true := by
  refine TTrie.c1_node_of (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

/-- The finite set `setI10_6` is a constant-weight admissible set `I(10, 6)`. -/
theorem isConstWeightAdmissible_setI10_6 : Finset.IsConstWeightAdmissible 10 6 setI10_6 :=
  TTrie.isConstWeightAdmissible_of_checks trieI10_6_isClean trieI10_6_hasConstWeight
    trieI10_6_uniqueSupports trieI10_6_size trieI10_6_c1

/-- Existence of a constant-weight admissible set `I(10, 6)` (`computer caps`). -/
theorem exists_constWeightAdmissible_10_6 :
    ∃ S : Finset (Fin 10 → Fin 3), Finset.IsConstWeightAdmissible 10 6 S :=
  ⟨setI10_6, isConstWeightAdmissible_setI10_6⟩

end Papers.arxiv_2209_10045
