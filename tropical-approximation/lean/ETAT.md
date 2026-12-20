# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `TropicalApproximation`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Lemma `lem:as-subst`, Lemma `lem:as-profile`, Lemma `lem:as-chain`, Lemma `lem:as-triangle`, Lemma `lem:as-paths`, Lemma `lem:as-exact`, Lemma `lem:as-P`, Lemma `lem:as-pgl`; Theorem `thm:as-sym` (part (b) and the displayed relations, for circuits written as trees).
- **Checked under an explicit hypothesis:** Theorem `thm:as-sym` (part (a), with the conclusion of the reduced-test theorem of the companion paper as hypothesis).
- **Partly checked:** Lemma `lem:as-sym`, \eqref{eq:as-budget`.

The other statements are proved in the text only.
