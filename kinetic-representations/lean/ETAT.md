# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `KineticRepresentations`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Theorem `thm:edge`, Corollary `cor:edgefield`, Theorem `thm:auxnec`, Lemma `lem:Kkin`; Theorem `thm:degintro` (part (a)); Lemma `lem:det` (parts (2) and (4)); Proposition `prop:trap` (parts (1), (3), (4); in particular the exact minimal degree $N+1$).
- **Partly checked:** Theorem `thm:noaux`, Theorem `thm:main` (the necessity directions); Theorem `thm:aux` (the construction, given $\widetilde W$; not the degree bounds); Lemma `lem:local` (one direction); Proposition `prop:trap` (part (2): the splitting identities and the depth bound).

The other statements are proved in the text only.
