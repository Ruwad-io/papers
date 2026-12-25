# Satisfiability on the lines of F_p^k is governed by the cap-set exponent

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25458092](https://doi.org/10.5281/zenodo.25458092).

<!-- figure -->
![The nine points and twelve lines of the smallest affine plane over three elements; four points with no three in a line are marked.](figure.png)

*Nine points, twelve lines (three points each, four directions). One rule sits on every line. In vermilion, four points with no three on a line: a cap set (1 of 54).* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

In the card game SET there are 81 cards, and three cards form a "set" when, for each
feature, they are all the same or all different. There are 1,080 possible sets. Now turn
this into a puzzle: each card is a yes/no unknown, and each of the 1,080 sets carries a
small rule about its three cards. How hard is it to decide whether all rules can hold at
once?

This paper shows that the difficulty is governed by a famous number: how many cards you
can lay down without ever forming a set (for 81 cards the answer is 20). For larger and
larger decks, the growth rate of this number is the "cap-set exponent", a central open
problem of mathematics. The paper proves that the solving time of the puzzle grows in step
with this exponent: a faster method for the puzzle would give a faster method for every
logic puzzle of a standard kind (3-SAT), and proof systems need proofs whose width
follows the same exponent.

Why it matters: it ties how hard a natural family of puzzles is to a well-known question
about card games and number patterns.

## Technical summary

Put one $`3`$-clause, with arbitrary signs, on every line of $`\mathbb{F}_p^k`$ (three distinct points with sum $`0`$), so that the $`N\approx p^k`$ points are the variables. Complete $`3`$-CSPs, with a constraint on every triple, are decidable in polynomial time (Anand, Lee, Mazzali and Sharma); lines are the most rigid family of scopes beyond them. Our main result is that the complexity of this problem is governed by an additive-combinatorics exponent $`\sigma_p`$: the tri-coloured sum-free exponent of $`\mathbb{F}_p`$ for $`p\ne3`$ and the cap-set exponent for $`p=3`$. The problem is NP-complete and decidable in time $`2^{N^{\sigma_p+o(1)}}`$; an algorithm in time $`2^{O(N^{\sigma_p-\varepsilon})}`$ would decide $`3`$-SAT with $`M`$ clauses in time $`2^{O(M^{1-\varepsilon})}`$; and, unconditionally, the largest resolution width and polynomial-calculus degree of refutations are $`N^{\sigma_p\pm o(1)}`$. So the time exponent for $`\mathrm{AG}(k,3)`$ is the unknown cap-set exponent, and the submultiplicativity of the resolution width is equivalent to a question on the rate of convergence in Fekete's lemma for caps. Two further parts treat Nae-$`3`$-Sat with $`q`$ missing triples (polynomial for $`q=O(n\log^2n)`$, with the exact Vapnik–Chervonenkis dimension of the solution sets) and a threshold $`N/4`$ for free sets when $`p=2`$.

## Contents

```
paper/   main.tex, main.pdf
code/    computer checks and certificates cited in the paper
lean/    Lean 4 project CompleteInstances: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install numpy scipy sympy mpmath networkx ortools python-sat matplotlib`.

```bash
cd code && bash run_all.sh
```

File names cited in the paper are relative to `code/`.

## Check the Lean proofs

Lean 4.37.0 and Mathlib v4.37.0 (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```bash
cd lean
lake exe cache get      # downloads the compiled Mathlib
lake build
bash check_axioms.sh    # every constant uses only propext, Classical.choice, Quot.sound
```

No `sorry` and no `axiom`. Results cited from other works are explicit hypotheses of the
Lean theorems. `lean/ETAT.md` lists the statements of the paper checked in Lean.

## Cite

```bibtex
@misc{Mohamed2026CompleteInstances,
  author = {Sameh Mohamed},
  title  = {Satisfiability on the lines of F_p^k is governed by the cap-set exponent},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25458092},
  url    = {https://github.com/Ruwad-io/papers/tree/main/complete-instances}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
Third-party code is listed in `NOTICE`.
