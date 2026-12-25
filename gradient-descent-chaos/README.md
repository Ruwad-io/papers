# Gradient descent that neither converges nor diverges: a trapping region and hyperbolic chaos, with computer-assisted proofs

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and a small Lean 4 file. Version 5. arXiv: *to be added*. DOI: [10.5281/zenodo.25507618](https://doi.org/10.5281/zenodo.25507618).

<!-- figure -->
![A gold box of starting points in the plane of the two squared outputs, the scattered points of a training run that never settles, and below, bars showing the loss at each step.](figure.png)

*Training with step size 0.95 and cosine 1/3 between the two inputs, seen through the two squared outputs. Gold box: starts covered by the theorem; from each, training stays forever in an explicit region. Vermilion: the first steps; the star marks the perfect fit. Below, the loss over the first 80 steps. Floating point, for illustration: the paper proves the trap, that almost every start never converges, and thin chaotic sets, not chaos for typical starts.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Training a neural network means repeating a simple step, gradient descent, that lowers an error
called the loss. With a large step size the loss does not always go down smoothly: it can jump up and
down. This paper studies the smallest network where two training examples interact. Its results are
of three kinds.

First, the jumps can be genuine chaos. Write 1 when the loss is above 0.445 and 0 when it is below.
For training inputs with labels 1 and 3/2, every step size from 1 to 6/5 (in normalised units) and
every angle between the two inputs with cosine between 0.30 and 0.37, for suitably chosen starting
weights, the record of 0s and 1s can follow any sequence of a large family, as rich as a random one
(entropy above 0.25 per step).

Second, training can stay bounded and never settle. Think of a ball that never leaves a bowl and
never comes to rest. For step sizes from 0.88 to 1.01 and the same angles (for step sizes above 0.97, only cosines from 0.30 to 0.33), every start in an explicit region stays in
that region forever, and almost every start in it never converges. For step sizes below 1 the loss
does not even tend to zero, except from a negligible set of starts.

Third, the bowl contains chaotic motion in which the network sends the two inputs to two different
directions (weights of rank two), where the first kind of chaos uses weights of rank at most one: for every step size
from 0.95 to 0.96 and every angle with cosine between 0.30 and 0.37, for networks of width at least two. This
chaotic motion is of the cleanest kind (hyperbolic): seen through the three numbers that summarise the
network and through every fifth step, each allowed two-sided pattern of visits (past and future) is
followed by exactly one orbit of these three numbers, and nearby orbits separate at a guaranteed rate
along one direction. This is a statement about those three numbers, not about the weights themselves.

Why it matters: people watch the loss curve to decide if training works. The result shows that
erratic loss curves can be genuine chaos (first and third results), and training can stay bounded
without ever settling over whole ranges of settings (second result); it is not a bug. The paper does not prove that a random start usually follows a chaotic path: the chaotic
sets found are negligible in size as soon as the inputs have three or more coordinates, and only
computer experiments suggest chaos for typical starts.

## Technical summary

Full-batch gradient descent on a quadratic-activation network trained on two nonorthogonal examples (unit inputs with inner product $`c`$, labels $`1`$ and $`3/2`$, normalized step size $`\alpha`$). Five statements are proved.

1. For every $`\alpha\in[1,6/5]`$ and $`c\in[3/10,37/100]`$ there is a compact invariant set of weights of rank at most one with topological entropy greater than $`0.2509`$ per update, on which the loss record read through the threshold $`0.445`$, with readout errors up to $`0.085`$, takes exactly the sequences of a subshift of finite type. Separately, on a five-parameter box of data and with the threshold $`1/2`$, every binary sequence with at least eight zeros between consecutive ones is realized.
2. For $`(\alpha,c)`$ in $`[22/25,97/100]\times[3/10,37/100]`$ or $`[97/100,101/100]\times[3/10,33/100]`$, at every width, every initialization with $`\|Ux_1\|^2\le 23/16`$ and $`\|Ux_2\|^2\le 21/8`$ lies in an explicit forward-invariant region.
3. On the same parameter set, the initializations whose trajectory converges form a null set.
4. For every $`\alpha\in[19/20,24/25]`$ and every $`c\in[3/10,37/100]`$, and every width at least two, that region contains a compact forward-invariant set of rank-two weights with entropy greater than $`0.027`$. For the fifth iterate of the three-dimensional Gram map, the full orbits that follow the symbolic itineraries are uniformly hyperbolic: every two-sided symbolic itinerary is followed by exactly one full orbit, every periodic itinerary gives a saddle periodic orbit, and along these orbits the tangent space splits into a line and a plane, expanded and contracted at uniform rates. The certificate is a tiling of the rectangle of parameters by 3871 witnesses, each a list of covering relations with one exit direction and of quadratic forms for the cone conditions.
5. For the parameters of 2 with $`\alpha<1`$, the loss tends to zero only from a null set of initializations (proof by hand).

Statements 1, 2 and 4 rest on finite certificates checked by four standalone Rust programs, in exact rational arithmetic or in integer arithmetic with outward rounding. Three elementary steps are also checked in Lean 4. The chaotic sets are null sets when the input dimension is at least three (the rank-one sets: when the network has more than two weights); otherwise this is expected but not proved. No positive Lyapunov exponent is proved for typical orbits, and the set of statement 4 is not shown to attract anything; floating-point experiments, reported as such, suggest chaos for typical starts. The rectangle of statement 4 covers the full range of cosines of statement 2 but only one thirteenth of its range of step sizes.

Versions: tag `v1` contained statement 1 only, under the title *Symbolic dynamics visible in the training loss of quadratic regression, over a range of step sizes*. Tags `v2` and `v3` (same mathematics, `v3` changes the layout) had statement 4 only for $`|c-1/3|\le10^{-6}`$, with entropy above $`0.0319`$ and without the hyperbolic structure. Tag `v4` has the present results under the earlier title *A trapping region, almost sure non-convergence, and rank-one and rank-two horseshoes for gradient descent on two nonorthogonal examples*; `v5` changes the title, abstract, introduction and conclusion only.

## Contents

```
paper/   main.tex, main.pdf
code/    checker/            five-parameter box (rational arithmetic)
         checker-rectangle/  rectangle of step sizes and cosines (rational arithmetic)
         checker-trap/       forward-invariant region (integers, outward rounding)
         checker-shoe/       hyperbolic rank-two horseshoe, 3871 witnesses (integers, outward rounding)
                             (`witnesses-grid/`; the folders `witnesses/` and `witnesses-interval/` are the
                             archives of versions 2 and 3, read by the program at tag `v3`)
         explore/            floating-point experiments quoted in the paper (not proofs)
lean/    three elementary lemmas (Lean 4, Mathlib)
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

The four checkers are standalone Rust programs with no private dependency. For the five-parameter box:

```bash
cd code/checker
cargo test --release --locked
cargo run --release --locked -- witness.json
```

For the rectangle of step sizes and cosines (about five minutes on one core):

```bash
cd code/checker-rectangle
cargo test --release
cargo run --release -- rectangle.json > actual.txt
diff verification.txt actual.txt
```

For the forward-invariant region (about half a minute) and for the rank-two horseshoe (about one minute),
run in `code/checker-trap` and then in `code/checker-shoe`:

```bash
cargo test --release
sh replay.sh > actual.txt
diff verification.txt actual.txt
```

In `code/checker-shoe`, `sh negative.sh` rebuilds the four files `negative-*.txt`, the outputs of the program on
four damaged copies of the archive of witnesses (each ends with FAIL).

For the Lean file (the first build downloads Mathlib):

```bash
cd lean && lake exe cache get && lake build && bash check_axioms.sh
```

## Cite

```bibtex
@misc{Mohamed2026GradientDescentChaos,
  author = {Sameh Mohamed},
  title  = {Gradient descent that neither converges nor diverges: a trapping region and hyperbolic chaos, with computer-assisted proofs},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25507618},
  url    = {https://github.com/Ruwad-io/papers/tree/main/gradient-descent-chaos}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
