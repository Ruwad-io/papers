# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. Package `OrIn3CNF`. Build with `lake build`, then run `bash check_axioms.sh`.

A statement is listed as checked when the Lean theorem is the statement of the paper and every
step of its proof inside the paper is checked too. Results cited from other works are never axioms:
when needed they are explicit hypotheses of the Lean theorem. Labels are those of `paper/main.tex`.

- **Checked:** Theorem `thm:width`, Lemma `lem:mu`, Lemma `lem:mu2`, Lemma `lem:bollobas`, Corollary `cor:Wbound`, Proposition `prop:W78`, Lemma `lem:paircell`, Lemma `lem:unit`, Proposition `prop:L`; Theorem `thm:or3`, Corollary `cor:lower` (the lower bound for $n\ge17$).
- **Checked under an explicit hypothesis:** Corollary `cor:lower` (for $9\le n\le16$, with the computed values $W_3(5)=10$, $W_3(6)=12$ as hypotheses).
- **Partly checked:** Theorem `thm:slack` (for $h\ge7$); Theorem `thm:sym` (the lower bound in (a)); Proposition `prop:M`.

The other statements are proved in the text only.
