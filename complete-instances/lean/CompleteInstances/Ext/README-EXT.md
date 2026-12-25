# `CompleteInstances/Ext/`: results from other Lean projects, ported to Lean 4.37.0 / Mathlib v4.37.0

All source repositories are under the **Apache License 2.0** (copies: `LICENSE-*-Apache-2.0.txt` in this folder).
Each file starts with an attribution header (repository, original path, commit, licence); every changed line of
code is marked `-- PORT:`. Declaration names and their namespaces (`PaperLib.…`, `Papers.…`, `Cslib.…`, `ZMod.…`,
`Finset.…`) are unchanged. The only mechanical change: the import paths `PaperLib.`, `Papers.`, `Cslib.`,
`CslibFrontier.`, `TauCeti.` become `CompleteInstances.Ext.<same path>`.

## Sources
| Repository | Commit | Original toolchain | Files ported |
|---|---|---|---|
| github.com/google-deepmind/formal-papers (PaperLib) | `6fbdced1be1cb1154052f19f5ca64052e32dc819` | Lean v4.36.0, Mathlib v4.36.0 | `PaperLib/Combinatorics/...` (additive combinatorics, binomial asymptotics, set families) |
| github.com/google-deepmind/formal-papers-2022 | `a21e82040a1aeee5094971a08c6eac4fb58fe3d4` | Lean v4.36.0 | `arxiv/2209.10045/Papers/arxiv_2209_10045/*` except `CnfEncoding` (Tyrrell, *New lower bounds for cap sets*) |
| github.com/TauCetiProject/TauCeti | `7a603b651c9a479a9839139808a5c656b18f7cfd` | Lean v4.37.0 | `TauCeti/Analysis/SpecialFunctions/Choose` |

Compilation fixes: `Matrix.rank` is now `cRank.toNat` in Mathlib v4.37 (two proofs rewritten with
`Matrix.finrank_range_mulVecLin`); one explicit import `Mathlib.Data.Nat.Choose.Bounds`; one `simp` step closed by
`exact absurd hmem (by decide)`.

`PaperLib` contains "megatheorems" (private axioms tagged `@[megatheorem]`). **None of the ported files depends on
them**: `bash check_axioms.sh` reports only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by` or `extern` in `Ext/`.

## What is used, and where
| Bridge file | Statement of the paper obtained | External theorems used |
|---|---|---|
| `CompleteInstances/D_Kleinberg.lean` | `thm:kleinberg` proved (`CompleteInstances.kleinberg`); `CompleteInstances.sigma_two : σ₂ = log₂3 − 2/3` (last item of `thm:main`(a), with no hypothesis) | `PaperLib.ZMod.not_exists_tricolored_sumFree_above_exponent`, `PaperLib.ZMod.exists_tricolored_sumFree_ge_rpow` |
| `CompleteInstances/D_Tyrrell.lean` | `rem:values` proved (`CompleteInstances.tyrrell`), and `γ₃ > 2.218021` (`CompleteInstances.gamma3_gt`) | `Papers.arxiv_2209_10045.exists_capSet_56232`, `root_56232_gt` |
| `CompleteInstances/D_KK.lean` | `lem:kk`, first claim (`CompleteInstances.kk_cliques_le`) | `Finset.choose_sub_le_card_shadow_iterate` (Kruskal–Katona, Lovász's real form), `Ring.strictMonoOn_choose_real`, `Ring.exists_choose_real_eq` |

Build: `cd lean && lake build` (the default target includes `Ext/`).
