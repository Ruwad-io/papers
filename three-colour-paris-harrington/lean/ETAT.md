# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. One library, `ThreeColourProofs`, 211 modules. Build with `lake build`, then run
`bash check_axioms.sh`. Labels are those of `paper/main.tex`.

"Conditional" means that the Lean theorem has an explicit hypothesis on witnesses, displayed as `eq:hyp` in the paper.

The second project, `../lean-arithmetic` (library `ArithmeticProofs`, 7 modules), treats coded proofs of arithmetic. It uses the
library AlphaCentauri, revision `639affd0`. It proves the bound on codes without a hypothesis on witnesses, for the coded one-sided
calculus of that library and for a prenex form of the Paris-Harrington statement. AlphaCentauri states some results from the literature as Lean axioms. `check_axioms.sh` checks that no declaration of this
project depends on them.

| Statement | Lean | Status |
|---|---|---|
| Theorem 1 `th:main`, bound on witnesses | `GPalette.three_iterates` (`PHExplicit`) | checked |
| Bound on witnesses from coded proofs in IΣ_{n-2} with true Π₁ axioms, uniform in n | `exists_uniform_bound` (`TraceBound`) | checked |
| Explicit arithmetical formula for the Paris-Harrington statement | `GPalette.phFormula_iff` (`Sentence`) | checked |
| True instances have coded proofs, so the next statement is not vacuous | `GPalette.exists_realProof` (`Sentence`) | checked |
| Theorem 1 `th:main`, bound on codes, prenex form | `GPalette.genuine_price` (`Sentence`) | checked |
| Theorem 1 `th:main`, other presentations of proofs and of the statement | none | paper |
| Theorem 2(1) `th:binary`, bound on witnesses | `GPalette.binary_diagonal` (`PaletteDiagonal`) | checked |
| Theorem 2(1), provability in one fragment | none | paper |
| Theorem 2(2), bound on witnesses | `GPalette.ramsey_binary` | checked |
| Theorem 2(2), construction of proofs | none | paper |
| Theorem 3(1) `th:price` | `GPalette.binary_ZProof_tight`, `GPalette.binary_Z_linear_floor` | checked |
| Theorem 3(2) `th:price` | `GPalette.Mix.Z_cycles` (`RamseyMixLimit`) | checked |
| Implication (4) `eq:link` | `GPalette.two_thresholds` | checked |
| Lemma 4 `lem:windows` | `window_bound` (`DescentPHWindow`) | checked |
| Lemma 5 `lem:interval` | `interval`, `interval_window` (`DescentPHHardy`) | checked |
| Lemma 6 `lem:boolean`, Lemma 7 `lem:glue` | `PaletteRamsey`, `PaletteGlue` | checked |
| Lemma 8 `lem:fourteen` | `ramsey_fourteen` (`PaletteFourteenRamsey`) | checked |
| Proposition 9 `prop:trace`, Lemma 10 `lem:progress` | none | paper |
| Lemma 12 `lem:extract`, normalized calculus | `GCut.Syntax.Z.extract` | first bound checked |
| Lemma 12, direct normalization of arithmetical proofs | none | paper; `lean-arithmetic` uses another route |
| Corollary 13 `cor:parameter` | `GPalette.Z_explicit` | checked |
| Lemma 14 `lem:dom` | none | paper |
| Proposition 15 `prop:second`, growth estimate | `GPalette.Mix.scheme_bound` (`RamseyMixReflect`) | checked |
| Proposition 15, bound by one scheme | none | paper |
| Corollary 16 `cor:second` | `GPalette.Mix.reflect_price`, `GPalette.Mix.reflect_freund` | conditional |
| Corollary 17 `cor:stream` | none | paper |
| Theorem 18 `th:limit`, bound on witnesses | `GPalette.Mix.cycles_iterates` | checked |

The Lean proofs may be organised in a different way from the text.
