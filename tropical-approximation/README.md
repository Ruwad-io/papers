# Thresholds for approximating spanning trees and matchings with tropical circuits

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25446040](https://doi.org/10.5281/zenodo.25446040).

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

Version 2 adds two results. Calculators that may also multiply by fixed positive numbers, a simple
model of neural networks, still need an exponential number of steps to come very close to the best
way of pairing 100 workers with 100 jobs, as long as none of the numbers they multiply by is tiny.
And the same counting shows that a simple kind of logical circuit that checks whether a road network
connects all towns needs exponential size, unless it may use each road a number of times that grows
like the logarithm of the number of towns.

## Technical summary

Jukna and Seiwert asked how well tropical circuits of polynomial size, the model of pure dynamic programming, can approximate spanning tree and matching problems. We determine the thresholds. For the minimum spanning tree every constant factor needs $`2^{\Omega(n)}`$ gates and $`\Theta(\log n)`$ is the best factor at polynomial size; for the maximum spanning tree the factor $`2`$ is reached with fewer than $`n^2`$ gates and every smaller factor needs $`2^{\Omega(n)}`$ gates; for bipartite perfect matchings the factor $`r\le\sqrt n/16`$ needs $`2^{\Omega(n/r^2)}`$ gates, and $`2^{O(n/r^2)}n^{O(1)}`$ gates suffice. The proofs cut parse trees into fragments that can be exchanged and, for the maximum spanning tree, turn them into an edge colouring of $`K_n`$ without rainbow cycles. As a consequence, monotone read-$`k`$ circuits for connectivity need $`\exp(n^{\Omega(1)})`$ gates for $`k\le(\log_2n)/90`$, while read-$`\lceil\log_2n\rceil`$ circuits of cubic size exist. For the circuits with scalar multiplication gates of Hertrich and Stargalla, we show that reaching a fraction $`1-\varepsilon`$ of the optimal perfect matching needs $`e^{0.29n}/(n+1)^2`$ additions when $`\varepsilon`$ is at most $`\frac1{60}`$ of the smallest product of scalars along a path from a variable input to the output, and that for spanning trees $`\frac23`$ of the optimum on Hamiltonian paths costs fewer than $`n^2`$ additions. Whether polynomial-size scalar circuits approximate the minimum spanning tree or the assignment problem within a constant factor, or the maximum spanning tree within a factor below $`2`$, remains open.

## Contents

```
paper/   main.tex, main.pdf
code/    certif_F.py: interval-arithmetic certificate of the constants of Theorem 8.1
lean/    Lean 4 project TropicalApproximation: statements of Section 7 of version 1 (see lean/ETAT.md)
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Check the constants

Python 3 and mpmath (tested with mpmath 1.4.1).

```bash
python3 code/certif_F.py
```

Expected output: two lines that contain `certified: True` (a few seconds).

## Check the Lean proofs

The Lean files check statements of Section 7 of version 1 of the paper (tag `v1`). Version 2 moves that section
to a separate paper in preparation, so these files do not concern the text of version 2.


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
  title  = {Thresholds for approximating spanning trees and matchings with tropical circuits},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25446040},
  url    = {https://github.com/Ruwad-io/papers/tree/main/tropical-approximation}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
