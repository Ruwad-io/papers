# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `EffectiveBautin`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Lemma `lem:PS`, Lemma `lie:energy` (the latter with periodic orbits of the differential equation).
- **Checked under an explicit hypothesis:** Theorem `thm:main`, Theorem `thm:hier`, Theorem `thm:radius`, Theorem `thm:hier-radius`, Corollary `rad:cor-unique`, Theorem `thm:cubic`, Corollary `cub:cor:five` (deduced, in a model where the displacement function is a polynomial, from the interval certificates and the zero-structure lemmas taken as hypotheses; the division argument and all constants are checked; the passage from analytic series to polynomials is not formalized).
- **Partly checked:** Theorem `thm:lienardA`, Theorem `thm:lienardB` (the clause on periodic orbits in $\bar D(\rho)$).

The other statements are proved in the text only.
