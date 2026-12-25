# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. One Lake project with two libraries: `BoundedCoefficients` (Part I) and
`MinkowskiSummands` (Part II). Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

Part I (`BoundedCoefficients`)
- **Checked:** Theorem `thm:main` (both parts and the final assertion, with c = 1/256 and c0 = 32); Lemmas `lem:grad`,
  `lem:sandwich`, `lem:local`, `lem:gsandwich`, `lem:pluck`; Propositions `prop:graded`, `prop:red01`, `prop:redR`;
  Theorems `thm:gap`, `thm:maxmin`; Theorem `thm:rao` under Rao's theorem as a hypothesis; Corollary `cor:graded01`
  (file `L_GradedBool.lean`, theorem `cor_graded01`; the hypothesis "output bidegree (1;1)" is replaced by the weaker
  tau_out = n).
- **Partly checked:** Proposition `prop:rigid` (the translation identities, not the bound Delta >= n + 4 floor(n/2)).

Part II (`MinkowskiSummands`)
- **Checked:** Theorems `thm:face-rect`, `thm:faces`; Lemmas `lem:select`, `lem:prune`, `lem:empty`, `lem:basis`,
  `lem:split`; Theorem `thm:transl` (part (a)); Corollary `cor:classes` (parts (a) and (b)); Theorem `thm:necessary`
  (part (b)).
- **Partly checked:** Theorem `thm:necessary` (part (a): the bounds on k and u, not the asymptotic forms); Corollary
  `cor:count` (the inequalities on delta).

The other statements are proved in the text only.
