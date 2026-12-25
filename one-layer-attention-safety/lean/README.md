# Lean proof of Theorem B (two heads)

Theorems A, B and C in this folder are Theorems 1.1, 1.2 and 1.4 of the paper.

Lean 4.37.0, with Mathlib at commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

    lake build                 # builds without errors
    lake env lean Axioms.lean  # prints the axioms used

Result on 23 December 2026 (full transcript in `BUILD.log`): `Build completed successfully (6243 jobs)`, with no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`; `chain_step` uses only `propext`.

- `exists_out_eq_zero_iff`: the output is 0 on some text if and only if the quadratic system has a solution in ℕ.
- `always_safe_iff`: the output is positive on every text if and only if the system has no solution.
- `gadget` (file `Gadget.lean`): the strict inequality of the product gadget of Theorem C holds if and only if (p + q)·W = q·N, for W ≤ N. The bounds on e and e^{1/4} come from Mathlib.
- `chain_step`: the arithmetic of one chain step of the construction with k + 3 heads.

Not formalized: Matiyasevich's theorem, the reduction from a Diophantine equation to a quadratic system, Theorem A, and the full assembly of the construction with k + 3 heads (the explicit counts of the completeness proof).
