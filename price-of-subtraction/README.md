# The price of subtraction for the assignment problem: degree thresholds, Minkowski subtrahends, and a dichotomy with spanning trees

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean proofs. arXiv: *to be added*. DOI: [10.5281/zenodo.25506431](https://doi.org/10.5281/zenodo.25506431).

<!-- figure -->
![A five-by-five table of values, the best assignment marked in gold, one cell in each row and each column.](figure.png)

*Workers (letters) and jobs (numbers), with a value for each pair. In gold, the best of the 120 assignments: total 37. The paper measures what a network that adds, takes the larger and subtracts must pay to find it.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Three workers and three jobs: each worker is good at some jobs. There are 6 ways to give
each worker one job, and you want the way with the highest total value. This is the
*assignment problem*. With 30 workers there are more ways than atoms in the universe, yet
good methods solve it fast.

Neural networks built from "add", "take the larger" and "subtract" can compute this best
value. Without subtraction, any such network must be enormous (Hertrich and Stargalla).
A recent preprint claims that subtraction makes small networks possible. This paper
measures what the subtraction costs, in two ways.

First, the numbers inside the network. If every value is 0 or 1, a small network exists
exactly when the network may use slopes of about 2 times the number of workers; below
that, it must be huge. For all real values, the slopes must reach about 3 times the
number of workers. Second, the hidden part. Every such network secretly computes "big
monotone part minus another monotone part", and the subtracted part must have a huge
number of corners.

The paper also gives a clear contrast. For a related problem, the best way to connect
10 towns by roads (spanning trees), a simple kind of subtracted part works and gives small
networks. For the assignment problem, the same kind provably fails. The main threshold is
also checked by computer in the proof assistant Lean.

Why it matters: "small network" claims can hide huge numbers or very complex hidden parts.
This paper shows what any small network for this classic problem has to pay.

## Technical summary

Without subtraction, every tropical circuit computing the value $`f_n(w)=\max_\pi\sum_iw_{i\pi(i)}`$ of the assignment problem has exponential size (Hertrich and Stargalla); with subtraction, a December 2026 preprint claims polynomial-size $`(\max,+,-)`$ circuits, i.e.\ bias-free ReLU networks with weights in $`\{-1,0,1\}`$. We measure what the subtraction costs, in two ways, and we determine where these measures become tight.

*Degree.* Give every input degree one and let sums add degrees. Polynomial-size circuits that are exact on $`0/1`$ inputs exist if and only if the formal degree allowed is at least $`2n-n^{1-o(1)}`$: below, a monotone gap-matching bound forces superpolynomial size; at $`2n`$ we give a construction. Polynomial-size circuits exact on all of $`\mathbb{R}^{n\times n}`$ need degree $`3n-n^{1-o(1)}`$. This bound uses only a graded normal form and Boolean inputs, so it holds for every graded circuit that is right on $`0/1`$ inputs; the monotone-separator method behind it cannot pass $`3n`$ (Erdős–Szekeres separators), and Boolean inputs alone cannot pass $`65n`$. This part (the theorem with both thresholds, its reductions and the gap-matching bound) is checked in Lean 4 with Mathlib.

*Subtrahends.* Every such circuit writes $`f_n=f_R-f_Q`$ with $`R=B_n+Q`$ a Minkowski sum with the Birkhoff polytope. A family $`Q`$ for which $`f_{B_n+Q}`$ has polynomial-size monotone circuits must have zero-margin dimension $`\Omega(n^2)`$, a zero-margin edge with $`\Omega(n\log\log n/\log n)`$ non-zero entries, and $`e^{\Omega(n\ln\ln n)}`$ zero-margin edge directions.

*A dichotomy.* We show that every sum of lattice polynomials computed by a circuit of size $`s`$ is a difference of support functions of two generalized permutahedra, each computed by a constant-free $`(\max,+)`$ circuit of size $`O(s)`$; the existence of such a decomposition is classical, the point is the circuit size. For maximum spanning trees this gives explicit generalized-permutahedral subtrahends with circuits of size $`O(n^3\log n)`$, whereas for the assignment problem no generalized permutahedron is a working subtrahend: the circuits then need $`\binom{n}{\lfloor n/3\rfloor}`$ gates. Subtraction that only compares single weights suffices for spanning trees and provably fails for matchings.

## Contents

```
paper/   main.tex, main.pdf
code/    gpsplit (Rust, exact integers) and the small-case tests of Parts I and II (Python)
lean/    Lean 4 project, libraries BoundedCoefficients (Part I) and MinkowskiSummands (Part II)
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

The theorem on generalized permutahedra and the spanning-tree construction are tested by `code/gpsplit`
(Rust, exact integer arithmetic, no dependency). The other scripts test statements on small cases; they are tests,
not proofs. Python 3.10 or later with `numpy` and `sympy`.

```bash
sh code/run_all.sh    # gpsplit (compared with code/gpsplit/expected_output.txt), then Parts I and II, about 10 minutes
```

Expected outputs: `code/gpsplit/expected_output.txt`, `code/tests-degree/*_output.txt`, `code/tests-summands/OUTPUT.txt`.
Some comments inside the Python tests of Part I are in French.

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
@misc{Mohamed2026PriceOfSubtraction,
  author = {Sameh Mohamed},
  title  = {The price of subtraction for the assignment problem: degree thresholds, Minkowski subtrahends, and a dichotomy with spanning trees},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25506431},
  url    = {https://github.com/Ruwad-io/paper-price-of-subtraction}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
