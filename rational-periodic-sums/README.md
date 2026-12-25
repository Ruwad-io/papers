# Rational periodic sums on products of quadratic repellers

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper. arXiv: *to be added*. DOI: [10.5281/zenodo.25507169](https://doi.org/10.5281/zenodo.25507169).

<!-- figure -->
![The parabola of the rule over the unit square, a periodic cycle drawn as a staircase between the parabola and the diagonal, and below, the dust of points that never escape.](figure.png)

*The rule x → 5x(1 − x) (black curve) and a cycle of length 3 (vermilion staircase). The sum of x along this cycle is 1.317157… Below, the points that survive 1 to 5 steps: the dust is what stays forever.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Take the rule "multiply x by 5 and by 1 − x": from 0.2 you get 0.8, then 0.8, and so on. With a
multiplier above 4, most starting points jump out of the interval [0, 1]; the points that stay forever
form a thin "dust", and among them are the points that come back after N steps (periodic points).
Add up a quantity, say a polynomial in x, along such a cycle. Is the total a fraction (a rational
number) or not?

This paper gives a test, a finite computation with the polynomial, that splits every case in two.
Either every such sum is simply N times the value of the polynomial at 0, which is rational for
trivial reasons; or rational sums become rare, and their share among all cycles of length N drops
exponentially fast as N grows. In the second case the sums also spread out evenly, in a precise sense.
The same holds on products of several copies of the dust.

Why it matters: sums along cycles are what physicists and mathematicians use to describe chaotic
systems (they enter the "zeta functions" of a map). The result says that, apart from one simple
exception that the test detects, these sums almost never land on a fraction.

## Technical summary

Let $`T(x)=\mu x(1-x)`$ with rational $`\mu>4`$. For a rational polynomial on a fixed finite product of the real repeller, we give an explicit polynomial test for a dichotomy. Either every period sum is the period times the value at zero, or the proportion of rational sums among the points fixed by the $`N`$th iterate decays exponentially. In the second case the suitably scaled sums also equidistribute modulo one. The argument uses a common denominator and changes of letters in a periodic code. It requires no transitivity of the arithmetic Galois action. We give a separate finite concentration estimate and an extension uniform over integer observables of small exponential height.

## Contents

```
paper/   main.tex, main.pdf
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Cite

```bibtex
@misc{Mohamed2026RationalPeriodicSums,
  author = {Sameh Mohamed},
  title  = {Rational periodic sums on products of quadratic repellers},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25507169},
  url    = {https://github.com/Ruwad-io/papers/tree/main/rational-periodic-sums}
}
```

## Licence

Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
