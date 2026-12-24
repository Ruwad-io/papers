# Lean proof of the topological part of Theorem 6.2

Lean 4.37.0, Mathlib v4.37.0. To check: `lake exe cache get && lake build`.
`#print axioms HenonTree.TangencyData.infinite_branchPoints` gives only
`propext`, `Classical.choice`, `Quot.sound`.

- `HenonTree/Separation.lean`: families of separating arcs, the quotient, branch points from triples of arcs (Lemma 3.6).
- `HenonTree/Tangency.lean`: the hypotheses (`TangencyData`) and Step 1.
- `HenonTree/Main.lean`: Steps 2 and 3, final theorem `HenonTree.TangencyData.infinite_branchPoints`.
- `HenonTree/Complements.lean`: the relation is closed, each arc is a class, full statement of Lemma 3.6 (1).

What is proved is that the facts (a)-(d) of Section 7 of the paper imply the conclusion of Theorem 6.2.
These facts are proved by hand in the paper. Stable and unstable manifolds are not formalized.
