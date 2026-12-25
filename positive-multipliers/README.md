# Positive multipliers for sums of squares at smooth nonisolated zeros

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25508429](https://doi.org/10.5281/zenodo.25508429).

<!-- figure -->
![Sketch: a ball seen in perspective, with three separate closed loops inside it.](figure.png)

*Three separate closed loops inside a ball: the places where the polynomial is zero. Near them, proofs by sums of squares need large helpers. Sketch.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

A polynomial that is never negative on a region can often be proved non-negative by writing it,
after multiplying by a positive "helper" polynomial, as a sum of squares plus simple terms. A sum of
squares is visibly non-negative. For example 2x² − 2x + 1 is never negative because it equals
x² + (x − 1)². The helper is called a multiplier. Things get hard when the polynomial touches zero
along a whole curve or surface instead of a single point.

This paper describes exactly which positive helpers work for a whole family of such polynomials at
once, when the zero set is a smooth curve or surface and the polynomial grows like a parabola away from
it. The answer is a clean algebraic condition. The paper then gives explicit examples in a ball of
three-dimensional space where the zero set is three disjoint closed loops: for every whole number k,
the smallest possible helper has degree exactly 2k. So no fixed degree is enough.

Why it matters: sums of squares are how computers prove inequalities (in optimisation, control and
robotics). The result tells when such proofs need large helpers, and how large.

## Technical summary

Let a compact smooth real zero set be fixed in a basic closed set with archimedean quadratic module. For polynomials with positive transverse Hessian and zero differential there, we characterize the strictly positive multipliers that work simultaneously for the entire contact class. They are the strictly positive elements of the annihilator of the quotient of the first-jet ideal by the ordinary ideal square, provided that all defining inequalities are strict at contact. We give a direct positive matrix construction allowing redundant generators. In a fixed three-dimensional ball we exhibit rational polynomials whose least multiplier degrees are exactly $`2k`$ for every $`k\ge1`$. The real zeros always consist of three disjoint smooth closed curves cut out transversely by two global equations. A second example with six round spheres has minimum degree four.

## Contents

```
paper/   main.tex, main.pdf
code/    optional exact replays of the identities of the paper
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Every identity is written out in the paper and can be checked by hand or with any computer algebra system.
`code/checks/` holds five optional inputs for the exact command `ideal_cofactors` of the open-source library
dynacert (https://github.com/Ruwad-io/dynacert, tag `v0.1.0`). `reparation` and `positivite` are written in the abstract variables u, v, w
before substitution; `four-0` and `four-1` check the cross certificate and the multiplier expansion of Section 4.
`ancien` is a negative control: an earlier witness with an error on the diagonal, which must be rejected
(`"outcome":"false"`, two residual terms). The four other inputs must give `"outcome":"proved"` with zero
residual terms. These checks do not prove the minimality of the degrees or the geometry of the zeros.

```bash
git clone --branch v0.1.0 https://github.com/Ruwad-io/dynacert.git
(cd dynacert && cargo build --release -p dynacert --bin dynacert-call)
export PATH="$PWD/dynacert/target/release:$PATH"
sh code/run_all.sh
```

## Cite

```bibtex
@misc{Mohamed2026PositiveMultipliers,
  author = {Sameh Mohamed},
  title  = {Positive multipliers for sums of squares at smooth nonisolated zeros},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25508429},
  url    = {https://github.com/Ruwad-io/papers/tree/main/positive-multipliers}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
