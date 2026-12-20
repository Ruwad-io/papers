# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `TropicalSpanningTrees`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Lemma `lem:sets`, Lemma `lem:subst`, Lemma `lem:Q`, Lemma `lem:Q3`, Lemma `lem:profile`, Lemma `lem:profile3`, Lemma `lem:circuit`, Lemma `lem:walk`, Theorem `thm:G`, Lemma `lem:density`, Corollary `cor:E1`, Corollary `cor:E2`, Lemma `lem:epsKn`; Theorem `thm:main` (with and without the test family (iii), for all $n\ge4$, all constants computed in Lean); Corollary `cor:partial` (stated with $\delta\, n!$ orderings instead of $\delta\, n!/2$ paths).
- **Partly checked:** Theorem `thm:three`; Lemma `lem:E` (one class and consecutive blocks, which is what the corollaries use); Remark `rem:trivial`, Remark `rem:range`.

The other statements are proved in the text only.
