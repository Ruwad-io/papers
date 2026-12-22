# Information and proof for invariant averages: an exact minimax law with coupled transverse dynamics

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25543753](https://doi.org/10.5281/zenodo.25543753).

<!-- figure -->
![Sketch: a closed loop with a few measured points as stars, a circle around each, and in vermilion the point of the loop farthest from every measurement.](figure.png)

*4 measured points (stars) on a cycle. Every state lies within the dashed radius of some measurement; the vermilion point is the farthest. This radius is the first term of the exact loss. Sketch.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

A machine runs a known process, but you can only measure a quantity at a few points, with a small
error, like a thermometer that is accurate to 0.1 degree. You want to prove a lower bound on the long-run
average of this quantity, for every quantity consistent with your measurements. How much do you lose
by not knowing the quantity everywhere?

This paper answers exactly. The loss is the covering radius of the measured points (how far any state
can be from a measured one), plus twice the measurement error, plus a phase term, plus a term that
comes from the "transverse" motion away from the main cycle. That last term vanishes exactly when the
process has a simple energy-like function with small enough slope; for a sheared example it changes
from 1 to 1 + k with the strength k of the shear. Exact rational replays check the phase, shear and
product formulas on finite models.

Why it matters: in practice we always measure a few points with noise. The result says how many
measurements, and how precise, are needed to certify a long-run average.

## Technical summary

A known dynamical system is observed through noisy point values of an unknown Lipschitz observable. We ask for a lower bound on its minimum invariant average together with one Lipschitz potential of prescribed slope that proves the bound for every observable compatible with the data. For an arbitrary bounded system and a fixed design, the worst loss is an explicit transport quantity: an optimal transport cost through the measured sites, minus the slope times the jumps of cyclic lists. Under adaptation the loss is pinched between the sampling cost of invariant laws and the full-information cost of the proof. On a cyclic section with an arbitrary compact parameter space and arbitrary transverse dynamics whose only invariant law is the zero state, nonlinear and cross-coupled modes included, we compute the adaptive minimax loss exactly. It is the covering radius, plus twice the noise level, plus a phase penalty, plus an intrinsic transverse penalty $`T_G(L)`$. This penalty equals the full-information loss of the observable $`-\|z\|`$ and vanishes exactly beyond the least slope of a Lipschitz Lyapunov function. A nilpotent shear shows that coupling changes this threshold from one to $`1+k`$, and contracting rotations show that single-point tests can underestimate it. Exact rational replays check the phase, shear and product formulas on finite models.

## Contents

```
paper/   main.tex, main.pdf
code/    exact rational replays of Section 7 (Rust) and the exploratory linear program
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

The exact replays of Section 7 are a Rust program in rational arithmetic, with no dependency outside
the Rust toolchain.

```bash
cd code/calculs/rejeu
cargo run --release --locked > /tmp/rejeu.txt
diff ../rejeu_sortie.txt /tmp/rejeu.txt
```

`code/calculs/shear_lp.py` is an exploratory linear program (it calls a floating-point solver) and is not part
of any proof; its output is `code/calculs/shear_lp_sortie.txt`.

## Cite

```bibtex
@misc{Mohamed2026InvariantAveragesMinimax,
  author = {Sameh Mohamed},
  title  = {Information and proof for invariant averages: an exact minimax law with coupled transverse dynamics},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25543753},
  url    = {https://github.com/Ruwad-io/paper-invariant-averages-minimax}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
