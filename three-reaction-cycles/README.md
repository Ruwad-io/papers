# Global classification of limit cycles in planar three-reaction quadratic mass-action systems

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25506517](https://doi.org/10.5281/zenodo.25506517).

<!-- figure -->
![Four nested closed loops in the plane of the two amounts, one for each ratio of speeds, and a path that spirals out onto one of them.](figure.png)

*Amounts of X (across) and Y (up), on log scales. Each closed loop is the rhythm for one ratio λ of the first two speeds: 1.6 (vermilion), 2 (gold), 2.5 (blue), 2.9 (black); the stars are the resting states. As λ grows to 3 the loop shrinks onto its star. The ink path starts next to the resting state at λ = 2 and spirals out onto the gold loop. Integrated numerically, for illustration.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Some chemical mixtures oscillate: the amounts of two substances rise and fall again and again,
like a clock. Take three reactions between two substances X and Y: two molecules of X make four of X
and one Y, X meets Y and the X disappears, and Y turns back into X. Each reaction has a speed. Call
λ the speed of the second reaction divided by the speed of the first. This paper shows that the
mixture keeps oscillating exactly when λ is strictly between 1 and 3, whatever the speed of the third
reaction. At λ = 3 the oscillation shrinks to a steady state; as λ comes down to 1 it grows without
limit.

The same picture holds for every network of this kind: two substances, three reactions, at most two
molecules going into each reaction. For each network there is one window of speeds with exactly one
oscillation, and the paper gives the two ends of the window (one end is implicit for one family, but
it can be computed). Outside the window, and for the networks that fail a simple test, no oscillation
is possible at all. This answers a question left open by Banaji, Boros and Hofbauer; the "no oscillation"
part was also proved, independently and earlier (October 2026), in a public AI-generated repository.

Why it matters: chemical clocks drive rhythms in living cells. Knowing exactly which small networks
can oscillate, and for which reaction speeds, tells a chemist or a biologist what to look for. The
single network above was treated earlier by another method (Alchemica no. 122); this paper treats
all networks of the family at once.

## Technical summary

Banaji, Boros and Hofbauer classified the planar three-reaction networks with at most bimolecular reactants that admit a nondegenerate Hopf bifurcation. They asked whether the remaining networks in their last two source configurations could have a limit cycle. A negative answer was given in a public, unrefereed repository in October 2026; we give an independent proof and determine the complete picture at fixed rates. For every two-species network that does admit such a bifurcation, the ratio of the first two rate constants, in a specified order, ranges over a single bounded open interval of oscillation. Throughout that interval the positive periodic orbit is unique, hyperbolic and attracting. Its maximum in a normalized concentration coordinate and its normalized period diverge at the lower endpoint. We give explicit endpoints except in one subfamily, where the lower endpoint is a computable real for rational shape parameters. There it is constant up to a critical shape and then decreases strictly. On the decreasing branch, neither the critical trajectory nor the graph of the threshold is algebraic. A comparison of divergence integrals, a modified energy and polynomial barriers give the proofs. No upper bound on product molecularity is imposed. Exact equality to the implicit threshold for rational inputs remains an open decision problem.

## Contents

```
paper/   main.tex, main.pdf
code/    the four exact witnesses of Section 9 and their replay script
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Section 9 of the paper prints every control, and each example can be checked by hand with polynomial
multiplication and differentiation over the rationals. The four JSON files in `code/` store the same witnesses
for an optional replay with the exact judge `dynacert-shooting` of the open-source library dynacert
(https://github.com/Ruwad-io/dynacert, tag `v0.1.0`, commit `4e24aa0`). The script needs a POSIX shell and `jq`.

```bash
git clone --branch v0.1.0 https://github.com/Ruwad-io/dynacert.git
(cd dynacert && cargo build --release -p dynacert --bin dynacert-shooting)
export DYNACERT_SHOOTING="$PWD/dynacert/target/release/dynacert-shooting"
sh code/run_all.sh
```

Expected output: `lower-fine below cycles=0`, `upper-fine above cycles=1`, `equal-plateau equal cycles=0`,
`above-plateau above cycles=1`. No theorem about the dynamics depends on numerical optimisation.

## Cite

```bibtex
@misc{Mohamed2026ThreeReactionCycles,
  author = {Sameh Mohamed},
  title  = {Global classification of limit cycles in planar three-reaction quadratic mass-action systems},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25506517},
  url    = {https://github.com/Ruwad-io/papers/tree/main/three-reaction-cycles}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
