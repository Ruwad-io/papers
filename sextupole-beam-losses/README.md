# A sextupole provably increases noise-driven beam losses in a four-dimensional Hénon map

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25627474](https://doi.org/10.5281/zenodo.25627474).

Preprint, not peer reviewed.

<!-- figure -->
![A closed path of dots between two dark blocks, the collimators. A lens enlarges the left contact: the red path, with the sextupole, enters the block and the grey circle does not. Below, 79 dark dots and 99 red dots show the proved losses per million.](figure.png)

*Position and momentum of a proton, turn after turn, between two collimators (dark blocks). Red: with the sextupole. Grey: without it, at the same action. In the lens, the red path enters the block and the grey one does not. Below: losses proved for 400 million turns with noise.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

In a particle collider such as the LHC, protons go around the ring about 11,000 times per second, for hours. Magnets keep them close to the centre of the tube. At every turn, small random disturbances push them a little. A proton that drifts too far from the centre hits a protective block, called a collimator, and is lost.

Some magnets, called sextupoles, do not push in proportion to the distance from the centre. Do they make the protons drift out faster? Engineers answer with simulations and approximate formulas. But for rare losses a simulation is not a proof: if one proton in 100,000 is lost after ten hours, one has to follow millions of protons for hundreds of millions of turns.

We study a simplified ring with a single sextupole and with random noise at every turn. In one precise case we prove that the sextupole increases the losses by at least 31 % after 340 million turns. For example, after 400 million turns, about ten hours in the LHC, at least 99 protons in a million are lost with the sextupole, and at most 79 in a million without it. The reason is visible in Figure 1: the sextupole bends the paths of the protons, so they touch the collimator earlier.

This is a model and not the LHC: only the number of turns and the tunes, two numbers that describe the oscillations of the protons, are taken from the real machine.

## Technical summary

Particles stored in a circular accelerator are slowly pushed towards the collimators by noise, and the nonlinear magnets change the rate at which they are lost. We study this effect in a standard model: the four-dimensional symplectic Hénon map, which describes a ring with one sextupole magnet, with Gaussian noise added at every turn. We give computer-assisted proofs of bounds on the probability that a particle is lost during hundreds of millions of turns, the number of turns made in several hours in the Large Hadron Collider. Our main result compares the map with the same map without the sextupole. For one choice of parameters, with a horizontal collimator, the sextupole increases the loss probability by at least $`31\%`$ after $`3.4\cdot10^8`$ turns and by at least $`26\%`$ after $`4\cdot10^8`$ turns. For a second choice of parameters we prove upper bounds on the losses, down to $`1.3\cdot10^{-10}`$. The proof combines polynomials that are almost invariant under the map, with an error close to $`10^{-16}`$ per turn, with approximate solutions of a diffusion equation whose errors are all bounded. The model is much simpler than a real accelerator, and the bounds do not apply to a real machine.

## Contents

```
paper/   main.tex, main.pdf, fig1.pdf
code/    programs of the proofs, separate checks, simulation, figure (C++ and Python)
data/    coefficients of the polynomials, proved bounds and outputs of the programs
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Linux on x86-64 with g++ (OpenMP, libquadmath) and Python 3 with the packages of `requirements.txt` (numpy, scipy, python-flint, mpmath, matplotlib).

```bash
pip install -r requirements.txt
bash code/run_quick.sh    # last step of the proof of Theorem 2.1 from the data in data/, about 5 minutes on 4 cores
bash code/run_all.sh      # everything from the beginning, about 1 hour on 4 cores, 8 GB of memory
```

Section 6 of the paper says which program proves which statement. Programs named `check_*` and `simulate` are separate checks and are not used in the proofs.

The order of the parallel sums changes `cor.txt` by about 1e-30 from one run to the next, and so its fingerprint. This does not change the proof: every run bounds the errors of the coefficients that it has itself written. The files in `data/` come from one complete run.

## Cite

```bibtex
@misc{Mohamed2026SextupoleLosses,
  author = {Sameh Mohamed},
  title  = {A sextupole provably increases noise-driven beam losses in a four-dimensional Hénon map},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25627474},
  url    = {https://github.com/Ruwad-io/papers/tree/main/sextupole-beam-losses}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
