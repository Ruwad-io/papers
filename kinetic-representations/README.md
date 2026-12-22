# Kinetic realizations on polytopes and stoichiometric classes: a three-level classification, its cost in degree, and its recognition

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25508665](https://doi.org/10.5281/zenodo.25508665).

<!-- figure -->
![Sketch of a motion that circles inside a triangle without ever crossing its walls; dashed lines show the distances to the walls.](figure.png)

*A motion that never leaves a triangle. Rewritten as reactions between the three distances to the walls (dashed), it can never make a distance negative. Sketch.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Chemists describe how substances turn into one another with reaction rules such as
"A + B → C", where speeds depend on how much of each substance is present. Many other
systems, like populations or a computer's internal state, can be rewritten as such fake
chemistry. A useful bonus: chemistry never makes an amount negative, so it can prove that
a system stays inside a safe region.

Take a region bounded by flat walls, like a box or a pyramid, and a motion that never
leaves it. This paper answers exactly when the motion can be rewritten as reactions between
the "distances to the walls", in three levels: with the simplest reactions only for
box-like shapes; without extra substances when the walls meet in a clean way, even
outside the region; and with one extra substance for every region whose corners are clean.
For real chemistry the answer is simple: when the conserved totals (for example the total
amount of an enzyme, free or bound) are generic, every motion that respects the region is
already a chemical system with the same substances.

It also measures the cost. For an enzyme E acting on a substrate S, with total enzyme e
smaller than total substrate s, the reactions need a size of about e/(s − e), which can be
huge when e is close to s, while one extra substance brings it down to 3. Deciding the
middle level is hard in general (coNP-complete) but fast when the number of conserved totals
is fixed.

Why it matters: it tells when a safety guarantee can be written as simple chemistry, and
at what price.

## Technical summary

Let $`P=\{x\in\mathbb{R}^n: g(x)=b+Gx\ge0\}`$ be a rational polytope with $`m`$ facets and let $`F`$ be a polynomial vector field that passes the natural local test on each facet. When can the slack dynamics $`\dot y=GF`$ be written as a mass-action (kinetic) system in the $`m`$ slacks whose every reaction conserves *all* linear relations among the slacks? We prove a three-level answer. Every admissible field has such a realization (i) by catalysed single-species conversions iff $`P`$ is affinely a product of simplices; (ii) without auxiliary species iff the arrangement of facet hyperplanes is simple, intersections outside $`P`$ included; (iii) with auxiliary species iff $`P`$ is a simple polytope, and then one auxiliary species suffices. For a stoichiometric compatibility class $`\{y\ge0:\Omega y=\omega\}`$ of a reaction network, condition (ii) says that no elementary (support-minimal) conservation law has total $`0`$. So on every class with generic totals, every dynamics that respects the boundary of the class is a mass-action system on the same species with the same conservation laws, and when all elementary laws are sign-definite its molecularity is at most $`d+\delta_0`$ on every class, where $`d`$ is the number of laws and $`\delta_0`$ the degree of the boundary certificates. We also measure the cost. The degree of a realization without auxiliary species is bounded below by the inverse distance of a nearby exterior intersection of facet hyperplanes, and above by a sum of inverse totals of mixed elementary laws. On the Michaelis–Menten class with totals $`e<s`$ the least degree for a simple relaxation of the product is between $`1+e/(s-e)`$ and $`\lceil e/(s-e)\rceil+3`$, and exactly $`1+e/(s-e)`$ for integer ratios at least $`2`$, while one auxiliary species brings it down to $`3`$. Recognizing level (i) is polynomial; recognizing level (ii) is coNP-complete for general descriptions by inequalities, and polynomial for a fixed number of conservation laws. As an application, the invariant region of a known trap of the Ercsey-Ravasz–Toroczkai SAT solver is a conversion network with $`22`$ channels on $`16`$ slacks, and (ii) explains why this certificate is specific to the field.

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

Version 2 adds `code/kinlevel/` (Rust, exact rational arithmetic, no solver), which decides the three levels
on the examples of the paper and checks the reduction used for coNP-hardness:

```bash
cd code/kinlevel && cargo build --release && for f in examples/*.txt; do ./target/release/kinlevel "$f"; done; ./target/release/reduction_check
```

Expected output: `code/kinlevel/examples_output.txt`.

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

## Cite

```bibtex
@misc{Mohamed2026KineticRepresentations,
  author = {Sameh Mohamed},
  title  = {Kinetic realizations on polytopes and stoichiometric classes: a three-level classification, its cost in degree, and its recognition},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25508665},
  url    = {https://github.com/Ruwad-io/paper-kinetic-representations}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
