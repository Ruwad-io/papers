-- Ported from google-deepmind/formal-papers-2022, file `arxiv/2209.10045/Papers/arxiv_2209_10045/WitnessI11_6.lean`, commit `a21e82040a1aeee5094971a08c6eac4fb58fe3d4`.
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
public import CompleteInstances.Ext.Papers.arxiv_2209_10045.WitnessI11_6A
public import CompleteInstances.Ext.Papers.arxiv_2209_10045.WitnessI11_6B

/-!
# Explicit Constant-Weight Admissible Set Witness `I(11, 6)`

Assembles the three root sub-tries from `WitnessI11_6A` and `WitnessI11_6B` and verifies all
pairwise and cross-branch conditions to obtain a constant-weight admissible set `I(11, 6)` of size
`Nat.choose 11 6 = 462` in `Fin 11 → Fin 3`.

## Main declarations

* `Papers.arxiv_2209_10045.trieI11_6`: ternary trie encoding the 462 vectors of `I(11, 6)`.
* `Papers.arxiv_2209_10045.setI11_6`: finite subset of `Fin 11 → Fin 3` decoded from `trieI11_6`.
* `Papers.arxiv_2209_10045.isConstWeightAdmissible_setI11_6`: proof that `setI11_6` is
  `Finset.IsConstWeightAdmissible 11 6`.
* `Papers.arxiv_2209_10045.exists_constWeightAdmissible_11_6`: existential `I(11, 6)` lemma.

## Source correspondence

Supports Lemma `computer caps` (`I(11, 6)`) and Remark `otherbounds` in
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_10045

/-- Explicit ternary trie witness for the constant-weight admissible set `I(11, 6)`. -/
def trieI11_6 : TTrie :=
  .n trieI11_6_a0 trieI11_6_a1 trieI11_6_a2

/-- Explicit `I(11, 6)` subset of `Fin 11 → Fin 3` of size `462`. -/
def setI11_6 : Finset (Fin 11 → Fin 3) :=
  trieI11_6.toFinset 11

private lemma trieI11_6_isClean : trieI11_6.isClean 11 = true := by
  have h : trieI11_6.isClean 11 =
      (trieI11_6_a0.isClean 10 && trieI11_6_a1.isClean 10 && trieI11_6_a2.isClean 10) := rfl
  rw [h, trieI11_6_a0_checks.1, trieI11_6_a1_checks.1, trieI11_6_a2_checks.1]
  rfl

private lemma trieI11_6_hasConstWeight : trieI11_6.hasConstWeight 11 6 = true := by
  have h : trieI11_6.hasConstWeight 11 6 =
      (trieI11_6_a0.hasConstWeight 10 6 &&
        (trieI11_6_a1.hasConstWeight 10 5 && trieI11_6_a2.hasConstWeight 10 5)) := rfl
  rw [h, trieI11_6_a0_checks.2.1, trieI11_6_a1_checks.2.1, trieI11_6_a2_checks.2.1]
  rfl

private lemma trieI11_6_uniqueSupports : trieI11_6.uniqueSupports = true := by
  have h12 : TTrie.suppDisjoint trieI11_6_a1 trieI11_6_a2 = true := by rfl
  have h : trieI11_6.uniqueSupports =
      (trieI11_6_a0.uniqueSupports && trieI11_6_a1.uniqueSupports &&
        trieI11_6_a2.uniqueSupports && TTrie.suppDisjoint trieI11_6_a1 trieI11_6_a2) := rfl
  rw [h, trieI11_6_a0_checks.2.2.1, trieI11_6_a1_checks.2.2.1, trieI11_6_a2_checks.2.2.1, h12]
  rfl

private lemma trieI11_6_size : trieI11_6.size 11 = Nat.choose 11 6 := by
  have h : trieI11_6.size 11 =
      trieI11_6_a0.size 10 + trieI11_6_a1.size 10 + trieI11_6_a2.size 10 := rfl
  rw [h, trieI11_6_a0_checks.2.2.2.1, trieI11_6_a1_checks.2.2.2.1, trieI11_6_a2_checks.2.2.2.1]
  decide

private lemma trieI11_6_c1 : trieI11_6.c1 = true := by
  refine TTrie.c1_node_of trieI11_6_a0_checks.2.2.2.2 trieI11_6_a1_checks.2.2.2.2
    trieI11_6_a2_checks.2.2.2.2 ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl

/-- The finite set `setI11_6` is a constant-weight admissible set `I(11, 6)`. -/
theorem isConstWeightAdmissible_setI11_6 : Finset.IsConstWeightAdmissible 11 6 setI11_6 :=
  TTrie.isConstWeightAdmissible_of_checks trieI11_6_isClean trieI11_6_hasConstWeight
    trieI11_6_uniqueSupports trieI11_6_size trieI11_6_c1

/-- Existence of a constant-weight admissible set `I(11, 6)` (`computer caps`). -/
theorem exists_constWeightAdmissible_11_6 :
    ∃ S : Finset (Fin 11 → Fin 3), Finset.IsConstWeightAdmissible 11 6 S :=
  ⟨setI11_6, isConstWeightAdmissible_setI11_6⟩

end Papers.arxiv_2209_10045
