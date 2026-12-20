# `MonotoneRealSat/Ext/`: results from other Lean projects, ported to Lean 4.37.0 / Mathlib v4.37.0

All source repositories are under the **Apache License 2.0** (copies: `LICENSE-*-Apache-2.0.txt` in this folder).
Each file starts with an attribution header (repository, original path, commit, licence); every changed line of
code is marked `-- PORT:`. Declaration names and their namespaces (`PaperLib.…`, `Papers.…`, `Cslib.…`, `ZMod.…`,
`Finset.…`) are unchanged. The only mechanical change: the import paths `PaperLib.`, `Papers.`, `Cslib.`,
`CslibFrontier.`, `TauCeti.` become `MonotoneRealSat.Ext.<same path>`.

## Sources
| Repository | Commit | Original toolchain | Files ported |
|---|---|---|---|
| github.com/google-deepmind/formal-papers (PaperLib) | `6fbdced1be1cb1154052f19f5ca64052e32dc819` | Lean v4.36.0, Mathlib v4.36.0 | `PaperLib/Combinatorics/...` (additive combinatorics, binomial asymptotics, set families) |
| github.com/cslib-community/cslib-frontier | `5c3fc421770550bd9898842685614968cb1199e8` | Lean v4.37.0 | `CslibFrontier/Init`, `Foundations/BooleanAnalysis/Bernoulli` and its closure |
| github.com/leanprover/cslib | `8279282593a9c0903f6632ff173309b06808747f` | Lean v4.38.0-rc1 | `Cslib/Init`, `Foundations/Data/BitString`, `Foundations/Lint/Basic`, `Tactic/{GrindAttrs, Membership}` |

Compilation fixes: `Matrix.rank` is now `cRank.toNat` in Mathlib v4.37 (two proofs rewritten with
`Matrix.finrank_range_mulVecLin`); one explicit import `Mathlib.Data.Nat.Choose.Bounds`; one `simp` step closed by
`exact absurd hmem (by decide)`.

`PaperLib` contains "megatheorems" (private axioms tagged `@[megatheorem]`). **None of the ported files depends on
them**: `bash check_axioms.sh` reports only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by` or `extern` in `Ext/`.

## What is used, and where
| Bridge file | Statement of the paper obtained | External theorems used |
|---|---|---|
| `MonotoneRealSat/J_Sunflower.lean` | `lem:sunflower` proved for an absolute constant `B ≥ 1` (`MonotoneRealSat.ckrHalf`); `MonotoneRealSat.thm_main_uncond` = `thm:main` with no hypothesis | `PaperLib.SetFamily.exists_robustSunflower_of_card_le` (Rao's lemma, complete proof) |

Build: `cd lean && lake build` (the default target includes `Ext/`).
