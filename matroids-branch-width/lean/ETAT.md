# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `MatroidsBranchWidth`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Theorem `thm:bw-upper`, Lemma `lem:galois`, Lemma `lem:bw-glue`, \eqref{eq:boundary` (with rooted branch decompositions and matroids given by vectors).
- **Partly checked:** \eqref{eq:bw-trivial}, Remark `rem:bw-states`.

The other statements are proved in the text only.
