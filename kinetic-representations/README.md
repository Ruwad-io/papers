# Kinetic realizations of polynomial vector fields on polytopes: a three-level classification, and its cost in degree

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25446109](https://doi.org/10.5281/zenodo.25446109).

## In plain words

Chemists describe how substances turn into one another with reaction rules such as
"A + B → C", where speeds depend on how much of each substance is present. Many other
systems, like populations or a computer's internal state, can be rewritten as such fake
chemistry. A useful bonus: chemistry never makes an amount negative, so it can prove that
a system stays inside a safe region.

Take a region bounded by flat walls, like a box or a pyramid, and a motion that never
leaves it. This paper answers exactly when the motion can be rewritten as reactions between
the "distances to the walls", in three levels: with the simplest reactions only for
boxes-like shapes; without extra substances when the walls meet in a clean way, even
outside the region; and with one extra substance for every region whose corners are clean.
It also measures the cost: for some four-sided shapes, the reactions need a size that grows
exponentially, while one extra substance brings it down to 3.

Why it matters: it tells when a safety guarantee can be written as simple chemistry, and
at what price.

## Technical summary

Let $`P=\{x\in\mathbb{R}^n: g(x)=b+Gx\ge0\}`$ be a rational polytope with $`m`$ facets and let $`F`$ be a polynomial vector field that passes the natural local test on each facet. When can the slack dynamics $`\dot y=GF`$ be written as a mass-action (kinetic) system in the $`m`$ slacks whose every reaction conserves *all* linear relations among the slacks? We prove a three-level answer. Every admissible field has such a realization (i) by catalysed single-species conversions iff $`P`$ is affinely a product of simplices; (ii) without auxiliary species iff the arrangement of facet hyperplanes is simple, intersections outside $`P`$ included; (iii) with auxiliary species iff $`P`$ is a simple polytope, and then one auxiliary species suffices. We also measure the cost: the degree of a realization without auxiliary species is bounded below by the inverse distance of a nearby exterior intersection of facet hyperplanes, and above by a sum of such inverse distances. On a family of trapezoids it is exactly $`N+1`$, exponential in the bit size, while one auxiliary species brings it down to $`3`$. As an application, the invariant region of a known trap of the Ercsey-Ravasz–Toroczkai SAT solver is a conversion network with $`22`$ channels on $`16`$ slacks, and (ii) explains why this certificate is specific to the field.

## Contents

```
paper/   main.tex, main.pdf
code/    computer checks and certificates cited in the paper
lean/    Lean 4 project KineticRepresentations: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install numpy scipy sympy`.

```bash
cd code && bash run_all.sh
```

File names cited in the paper are relative to `code/`.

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

## Use of AI

The author used generative AI tools in the preparation of this work, including for proofs
and code, and takes full responsibility for its content.

## Cite

```bibtex
@misc{Mohamed2026KineticRepresentations,
  author = {Sameh Mohamed},
  title  = {Kinetic realizations of polynomial vector fields on polytopes: a three-level classification, and its cost in degree},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25446109},
  url    = {https://github.com/Ruwad-io/paper-kinetic-representations}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
