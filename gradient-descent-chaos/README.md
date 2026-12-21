# Symbolic dynamics visible in the training loss of quadratic regression, over a range of step sizes

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25507619](https://doi.org/10.5281/zenodo.25507619).

## In plain words

Training a neural network means repeating a simple step, gradient descent, that lowers an error
called the loss. With a large step size the loss does not always go down smoothly: it can jump up and
down. This paper shows that even the smallest network, with two training examples, can produce every
pattern of jumps of a given kind.

Write 1 when the loss is above 0.445 and 0 when it is below. For training inputs with labels 1 and
3/2, every step size in a whole range (from 1 to 6/5 in normalised units) and every angle between the
two inputs in a range (cosine between 0.30 and 0.37), the record of 0s and 1s behaves like a random
sequence, with entropy above 0.25 per step. Reading errors up to 0.085 on the loss do not change the
code. A second example realises every 0/1 sequence with at least eight 0s between two 1s, at every
network width.

Why it matters: people watch the loss curve to decide if training works. The result shows that
erratic loss curves can be genuine chaos, over a whole range of settings, and not a bug. The paper
does not claim that random starts usually lead there.

## Technical summary

Two nonorthogonal examples suffice for gradient descent to realize a subshift of finite type through a single threshold on the total training loss. First, on an explicit five-parameter box of data and step sizes, every binary sequence with at least eight zeros between consecutive ones is realized, at every positive network width. Second, and uniformly over a two-dimensional family, for unit inputs with labels $`1`$ and $`3/2`$, *every* normalized step size $`\alpha\in[1,6/5]`$ and *every* cosine $`c\in[3/10,37/100]`$ between the two inputs give a compact invariant set of rank-one weights on which gradient descent has topological entropy greater than $`0.2509`$ per update. On that whole rectangle the loss record read through the fixed threshold $`0.445`$, with arbitrary readout errors up to $`0.085`$, codes the dynamics exactly. A scaling symmetry transports the rectangle to every label scale. All finite inequalities are checked in exact rational arithmetic by two standalone programs with no private dependency. The invariant sets lie in a plane of weight space, so they have measure zero as soon as the network has more than two weights. We make no assertion about the prevalence of chaos under random initialization.

## Contents

```
paper/   main.tex, main.pdf
code/    the two exact checkers (Rust, rational arithmetic) and their expected outputs
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Both checkers are standalone Rust programs in exact rational arithmetic (no search engine, no private
dependency). For the five-parameter box:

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

## Cite

```bibtex
@misc{Mohamed2026GradientDescentChaos,
  author = {Sameh Mohamed},
  title  = {Symbolic dynamics visible in the training loss of quadratic regression, over a range of step sizes},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25507619},
  url    = {https://github.com/Ruwad-io/paper-gradient-descent-chaos}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
