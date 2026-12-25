# Chaos on a basin boundary in exponential multiplicative weights

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25507442](https://doi.org/10.5281/zenodo.25507442).

<!-- figure -->
![A square of starting habits split into two coloured regions by one thin rising line.](figure.png)

*Each small square is a starting habit: across, how often driver one takes road A; up, the same for driver two. Vermilion starts end with driver one on A; blue starts with driver two on A. They meet along one rising line, where the learning can be chaotic. Computed with the paper’s central game.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Two drivers choose each morning between two roads. Each prefers the road the other does not take.
Each day they adjust their habits with a simple, widely used learning rule called "multiplicative
weights": a road that was slow becomes a little less likely tomorrow. Usually the two drivers end up
splitting the roads, one on each, in one of two ways.

This paper shows that the starting habits that lead to neither split form a single curve, and that on
this curve the learning can be chaotic: for an explicit choice of costs and learning speeds, it
behaves like a random sequence of symbols (the entropy is log ρ, where ρ⁴ = ρ³ + 1, about 0.32 per step).
The chaotic set is thin (dimension below 1/2). Watching only whether one driver uses road A more than
half the time is enough to see all of this chaos. If the starting habit is blurred by a small random
error δ, the outcome becomes a fair coin toss between the two splits, and the amount of observable
randomness grows like the logarithm of 1/δ.

Why it matters: multiplicative weights run inside many algorithms, from online advertising to machine
learning. The result shows that even two players with two choices can learn in a chaotic way.

## Technical summary

For simultaneous exponential multiplicative weights in every strict two-player, two-action anti-coordination game, at arbitrary positive constant learning rates, the profiles avoiding both strict pure equilibria in the limit form the graph of an increasing homeomorphism. For an explicit box of costs and unequal rates, this curve contains a compact set conjugate to a one-sided shift of entropy $`\log\rho`$, where $`\rho^4=\rho^3+1`$ and $`\rho>1`$. The set and its basin of approach have Hausdorff dimension less than $`1/2`$. Observing only whether one player's probability exceeds $`1/2`$ retains the entire entropy of the associated Markov law. A single uniform initial perturbation of the other player's probability gives either pure limit with equal probability. The total observable entropy then grows as $`\Theta(\log(1/\delta))`$ with inverse noise amplitude, while the asymptotic rate is zero at each fixed small amplitude. Only five planar covering tests require interval computation.

## Contents

```
paper/   main.tex, main.pdf
code/    the witness of Lemma 3, its independent Arb verifier and the expected output
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

The five covering tests are checked by an independent verifier in ball arithmetic (Arb, through
`python-flint`). Python 3.10 or later:

```bash
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
PYTHON="$PWD/.venv/bin/python" sh code/run_all.sh
```

The script checks the SHA-256 sums of the witness and of the verifier, then requires all five edges to pass
at period one and the charts to be disjoint. The expected output is `code/replay.txt` (`PROVED`, then `ALL CHECKED`). The same covering was also checked with the
Rust command `learning_cover` of the open-source library dynacert (https://github.com/Ruwad-io/dynacert).

## Cite

```bibtex
@misc{Mohamed2026MultiplicativeWeightsChaos,
  author = {Sameh Mohamed},
  title  = {Chaos on a basin boundary in exponential multiplicative weights},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25507442},
  url    = {https://github.com/Ruwad-io/papers/tree/main/multiplicative-weights-chaos}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
