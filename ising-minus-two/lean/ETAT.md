# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `IsingMinusTwo`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Lemma `lem:fold`, Lemma `lem:alt`, Proposition `prop:two`, Lemma `lem:relay`.
- **Checked under an explicit hypothesis:** Proposition `prop:gap`, Theorem `thm:barrier` (the signed case, with the theorem of Vijayakumar on ten vertices as hypothesis; $\lambda_{\min}(E_{10`)$ and $\tau_0$ are computed in Lean).
- **Partly checked:** Lemma `lem:lattice` (parts (a), (b)); Proposition `prop:closed` (the lower bounds); Proposition `prop:distance` (the identities of (b)); Theorem `thm:ladder` (the scalar part).

The other statements are proved in the text only.
