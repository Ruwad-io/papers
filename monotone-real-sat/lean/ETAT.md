# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `MonotoneRealSat`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** \eqref{eq:trivialUB}, Lemma `lem:subspace`, Proposition `prop:barrier`, Lemma `lem:odd`.
- **Checked under an explicit hypothesis:** Theorem `thm:closure`, Lemma `lem:invariant`, Lemma `lem:graphbound` (with `lem:sunflower` (for $p=1/2$) as hypothesis).
- **Partly checked:** Theorem `thm:formula` (the odd expanders, with the cited spectral result as hypothesis).

The other statements are proved in the text only.
