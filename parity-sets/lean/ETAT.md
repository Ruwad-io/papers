# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `ParitySets`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Theorem `thm:main` (the bound $N_\ell\ge F(n)$ and all equality cases); Theorem `thm:equality`, Theorem `thm:corona`, Theorem `thm:patterns`, Lemma `lem:lc`, Proposition `prop:cutrank`, Proposition `prop:translate`, Corollary `obs:lcmin`, Lemma `lem:F`, Lemma `lem:isolated`, Lemma `lem:three`, Lemma `lem:pair`, Corollary `cor:free`, Corollary `cor:union`.
- **Partly checked:** Corollary `cor:lcspec`, Theorem `thm:lc-intro` (local complementation, not the pivot); Corollary `cor:max` (parts (i), (ii)); Proposition `prop:upper`, Theorem `thm:Q4` (part (a)); Lemma `lem:rankone` (one direction).

The other statements are proved in the text only.
