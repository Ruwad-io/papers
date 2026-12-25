# Status of the Lean formalisation

Lean 4.37.0, Mathlib v4.37.0. One file, `InverterBasin.lean`. Build with `lake build`, then run `bash check_axioms.sh`.
Labels are those of `paper/main.tex`.

| Statement | Lean | Status |
|---|---|---|
| Theorem 1, the spread does not increase (coordinates that start in an interval of width less than pi - 2 alpha stay in it), for 0 <= beta <= 1 and a given solution | `InverterBasin.Net.spread_invariant` | checked |
| Theorem 1, convergence to the synchronous state; case beta > 1; global existence | none | paper |
| Proposition 2, algebraic part: the discriminant is nonnegative for all stiffnesses up to q if and only if q (1 + sigma)^2 <= 1 | `InverterBasin.local_condition_iff` | checked |
| All other statements and the numerical certificates | none | paper and `code/` |

The Lean model is written directly in deviations from the synchronous state. The change of variables from the angles and filtered
frequencies is on paper.
