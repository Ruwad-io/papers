# Approximating spanning trees and matchings with tropical circuits

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25446041](https://doi.org/10.5281/zenodo.25446041).

<!-- figure -->
![Eight towns on a circle; a wide gold tree is the best network, a thin coloured tree is the quick one, which is at least half as good.](figure.png)

*Eight towns, random road values. Wide gold: the best tree (57). Thin line: the better of the two quick trees, where each town keeps its best road to an earlier town, or to a later one (53). Never below half: 93 % here.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Imagine 100 towns linked by roads. You want a network that connects all towns, but you
accept an answer that is not perfect: for example, at most twice as long as the best one.
Can a simple calculator, which can only add and take minima or maxima, find such an
approximate answer quickly?

This paper settles the question asked by Jukna and Seiwert for these "tropical" calculators.
For the most valuable network, being within a factor 2 of the best is easy: fewer than
10,000 steps for 100 towns. But getting any closer than a factor 2 requires a number of
steps that grows exponentially with the number of towns. For the shortest network, even a
factor 2, or 10, or any fixed factor, is exponentially expensive, and the best that a
reasonable calculator can do is to be off by a factor that grows slowly, like the
logarithm of the number of towns.

Why it matters: in practice we often settle for "good enough" answers. This paper shows
exactly how good "good enough" can be for these calculators.

## Technical summary

Jukna and Seiwert asked how well tropical circuits of polynomial size can approximate spanning tree and matching problems. We settle their questions for spanning trees. For the minimum spanning tree every constant factor needs $`2^{\Omega(n)}`$ gates, and $`\Theta(\log n)`$ is the best factor at polynomial size. For the maximum spanning tree the factor $`2`$ is achieved with fewer than $`n^2`$ gates, and every factor below $`2`$ needs $`2^{\Omega(n)}`$ gates. For bipartite perfect matchings the factor $`r`$ needs $`2^{\Omega(n/r^2)}`$ gates and $`2^{O(n/r^2)}n^{O(1)}`$ suffice. The proofs cut parse trees into fragments that can be exchanged; for maximisation they produce an edge colouring of $`K_n`$ without rainbow cycles. With scalar gates the questions are open; we show that scalar gates reach $`\frac23`$ of the optimum on Hamiltonian paths with $`n^2`$ additions and prove lower bounds for restricted classes of scalar circuits, together with a reduction of the remaining case to a single inequality between averages. As an application, polynomial-size monotone circuits for denominators of universal flow corrections need degree $`\Theta(n\log n)`$, while degree $`2n-1`$ is possible with subtraction.

## Contents

```
paper/   main.tex, main.pdf
lean/    Lean 4 project TropicalApproximation: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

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
@misc{Mohamed2026TropicalApproximation,
  author = {Sameh Mohamed},
  title  = {Approximating spanning trees and matchings with tropical circuits},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25446041},
  url    = {https://github.com/Ruwad-io/paper-tropical-approximation}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
