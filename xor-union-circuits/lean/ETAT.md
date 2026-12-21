# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `XorUnionCircuits`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Lemma `lem:deriv`, Lemma `lem:context`, Lemma `lem:var`, Lemma `lem:free`, Lemma `lem:row`, Lemma `lem:affine`, Lemma `lem:edge`, Lemma `lem:six`, Lemma `lem:sidon-rigid`, Lemma `lem:sidon-affine`, Lemma `lem:fourwords`, Lemma `lem:image`, Lemma `lem:parabola`, Lemma `lem:sidon-live`, Lemma `lem:linctx`, Lemma `lem:children`, Theorem `thm:elim`, Theorem `thm:rank`; Theorem `thm:sidon` (part (a), for circuits with sharing, including the exact value for the cubic parabola).
- **Partly checked:** Corollary `cor:rankparabola` (part (a)).
- **Partly checked (file `XorUnionCircuits/C_Confined.lean`, added in v2):** Theorem `thm:confined`, its three counting steps (the fibre bound, the intersection bound and the uniqueness of the translate of a large set), for any abelian group of exponent two and any homomorphism in place of the quotient map; the covering argument is not formalized.

The other statements are proved in the text only.
