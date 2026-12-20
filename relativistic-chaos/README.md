# Certified chaos in two relativistic systems: a Hořava–Lifshitz Mixmaster universe and a charged particle around a magnetised black hole

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25458202](https://doi.org/10.5281/zenodo.25458202).

## In plain words

Chaos means that a tiny change today makes a huge difference later, like a pinball whose
path you cannot predict after a few bounces. In Einstein's theory of gravity, chaos is
believed to occur in many places, but it was mostly seen in computer simulations, not
proved.

This paper proves chaos, with exact computer-checked arguments, in two cases. The first is
a model of the very early universe (the "Mixmaster" universe), which stretches and
squeezes in three directions in an irregular way; it is studied here in a variant of
gravity called Hořava–Lifshitz. The second is an electrically charged particle orbiting a
black hole that sits in a magnetic field. In both cases, the proof shows infinitely many
repeating paths and a positive "entropy", a measure of how fast predictions get lost. The
certificate files can be re-checked in about a minute.

Why it matters: it turns a belief based on simulations into a proof, at explicit values of
the parameters.

## Technical summary

Chaos in general relativity is mostly known from numerical experiments or from perturbative Melnikov arguments with no explicit threshold. We prove it, with computer assistance and at explicit parameters, in two systems. (A) For the spatially homogeneous Bianchi IX cosmology of Hořava–Lifshitz gravity with parameter $`v=0`$, at fixed volume $`N_1N_2N_3=c`$ with $`\Delta=3c^{2/3}\in\{1,3\}`$, the return map reduced by the symmetry group $`D_3`$ realises every admissible sequence of a graph on four sets; the flow has infinitely many periodic orbits and positive topological entropy on a compact invariant set. (B) For a charged particle around a Schwarzschild black hole of mass $`1`$ in Wald's uniform magnetic field, with $`qB/2=1`$, angular momentum $`L=10`$ and energy $`E^2=31/50`$, the first-return map to the equatorial plane has a periodic point, its ninth iterate has chaotic dynamics on two symbols, and the topological entropy of the return map on a compact invariant set is at least $`(\log 2)/9`$. Both proofs use covering relations along a homoclinic orbit, checked by rigorous integration with the CAPD library. The certificate files re-run in about a minute.

## Contents

```
paper/   main.tex, main.pdf, figs/
code/    computer checks and certificates cited in the paper
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install numpy`.

Both proofs use the CAPD library (C++, https://github.com/CAPDGroup/CAPD). The verifiers, drivers and
certificates are in `code/mixmaster/` and `code/black-hole/`; the section "Certificates and how to re-run them"
of the paper gives the build commands. They re-run in about a minute.

File names cited in the paper are relative to `code/`.

## Use of AI

The author used generative AI tools in the preparation of this work, including for proofs
and code, and takes full responsibility for its content.

## Cite

```bibtex
@misc{Mohamed2026RelativisticChaos,
  author = {Sameh Mohamed},
  title  = {Certified chaos in two relativistic systems: a Hořava–Lifshitz Mixmaster universe and a charged particle around a magnetised black hole},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25458202},
  url    = {https://github.com/Ruwad-io/paper-relativistic-chaos}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
