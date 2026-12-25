# Max-Cut and Ising ground states near smallest eigenvalue -2: polynomial up to 2.021, NP-hard beyond 2.086

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25435833](https://doi.org/10.5281/zenodo.25435833).

<!-- figure -->
![Rosette of the 240 roots of the E8 lattice, projected on a plane with thirtyfold symmetry.](figure.png)

*The 240 roots of the lattice E8, seen along its thirtyfold axis. Networks with smallest eigenvalue at least −2 are built from such lattices.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Split the people of a network into two teams so that as many pairs of rivals as possible
end up in different teams. This is *Max-Cut*, a classic hard problem, also the lowest
energy of a magnet model (the Ising model). In general nobody knows a fast method.

Every network has a number attached to it, its smallest eigenvalue, which measures how
"tightly knit" it is. This paper shows how the difficulty of Max-Cut changes with this
single number. When it is −2 or more, there is a fast method, through old and beautiful
objects called root lattices. For ordinary networks the fast method goes a bit further,
down to about −2.021. But below about −2.085, the problem is as hard as the hardest
puzzles of its kind (NP-hard), even when every person has at most 6 rivals. Between −2.085
and −2.021 the answer is still unknown.

Why it matters: it locates, to two decimal places, where a famous hard problem becomes
hard, along one simple number.

## Technical summary

Let $`A`$ be the adjacency matrix of a signed graph (entries $`0,\pm1`$, zero diagonal) and $`h`$ a rational vector. We study the ground state $`\min_{s\in\{\pm1\}^n} s^\top A s+h^\top s`$, which contains Max-Cut, as a function of the smallest eigenvalue $`\lambda_{\min}(A)`$. (i) If $`A+2I\succeq0`$ the minimum is computable in polynomial time, for arbitrary fields and even for integer $`A`$, through the root lattices of types $`A`$, $`D`$ and $`E`$. (ii) The problem is fixed-parameter tractable in the vertex-deletion distance to this class; folding pendant vertices into the field then gives a polynomial algorithm for unsigned graphs with $`\lambda_{\min}(A)\ge-\lambda`$ for every fixed $`\lambda<\lambda'\approx2.02124`$, beyond Hoffman's limit point $`\lambda^*\approx2.01980`$. (iii) Max-Cut is NP-hard and APX-hard on graphs of maximum degree $`6`$ with $`\lambda_{\min}(A)>-T`$ for every $`T>T_\infty=2.0851684\ldots`$, through a ladder of clique gadgets. (iv) No reduction of the form "rigid three-port gadget joined by long paths" reaches below a universal threshold $`\tau_0\in(2,2.0066)`$, or below $`\lambda'`$ for unsigned graphs. The complexity of Max-Cut for $`\lambda_{\min}\in[-T_\infty,-\lambda']`$ remains open; the threshold, if there is one, is not $`\lambda^*`$ (unless $`\mathrm{P}=\mathrm{NP}`$).

## Contents

```
paper/   main.tex, main.pdf
code/    computer checks and certificates cited in the paper
lean/    Lean 4 project IsingMinusTwo: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install numpy sympy networkx`.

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
@misc{Mohamed2026IsingMinusTwo,
  author = {Sameh Mohamed},
  title  = {Max-Cut and Ising ground states near smallest eigenvalue -2: polynomial up to 2.021, NP-hard beyond 2.086},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25435833},
  url    = {https://github.com/Ruwad-io/papers/tree/main/ising-minus-two}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
