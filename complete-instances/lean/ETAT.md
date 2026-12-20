# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `CompleteInstances`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Lemma `lem:pajor`, Lemma `lem:star`, Lemma `lem:im`, Lemma `lem:prod`, Proposition `prop:sigma`, Lemma `lem:mgrow`, Lemma `lem:doubling`; Theorem `thm:main` (part (a), except the identity $\sigma_2=b$); Theorem `thm:E` (the equivalence of (A), (A$'$) and (M)).
- **Checked under an explicit hypothesis:** Theorem `thm:kleinberg` (it gives $\sigma_2=b$ in `thm:main`(a)); Theorem `thm:E` (the remaining equivalences, with the conclusions of `thm:U` as hypotheses); Theorem `thm:F` (with the statements of `cor:proof`(i) and `rem:quant` it uses as hypotheses).
- **Partly checked:** Theorem `thm:naesharp` (the direct implication of (a)); Theorem `thm:U` (the numerical constants and the end of the chain of inequalities).

The other statements are proved in the text only.
