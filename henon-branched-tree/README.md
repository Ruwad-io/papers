# A branched tree model for the classical Hénon map

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean proofs. arXiv: *to be added*. DOI: [10.5281/zenodo.25602505](https://doi.org/10.5281/zenodo.25602505).

Preprint, not peer reviewed.

<!-- figure -->
![A four-sided region holds the thin folded curve of the Hénon attractor. Stable curves cut it into pieces; three of them, A on the left, C on the right and K at the top, are tinted. Below, a fork with three branches ends at A, C and K.](figure.png)

*Dots: Hénon’s attractor. Curves: points whose orbits tend to the same fixed point, traced back 3 steps. They cut the region into pieces, and none of the pieces A, C and K lies between the other two. So once each curve is glued to a point, a fork remains (below).* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Take a point in the plane and apply the same simple rule again and again: from (x, y), go to (1 - 1.4 x² + y, 0.3 x). In 1976 Michel Hénon saw the points draw a thin, folded curve that never seems to repeat. Nobody has proved that this picture is really chaotic: the orbit could still settle, after a very long time, into a cycle.

One way to simplify the picture is to glue together the points that have the same future. For example, two points on the same stable curve get closer and closer, so we treat them as a single point. What remains is one-dimensional. One might hope for a simple segment, as for the well-known logistic map. We prove that, for suitable choices, what remains is a tree with forks: at least five forks for a natural family of measures. For some values extremely close to 1.4 (closer than 10^-100) the tree has infinitely many forks.

This does not tell us whether Hénon's picture is chaotic. That question remains open.

## Technical summary

We study one-dimensional models of the Hénon map at the classical parameters $`a=1.4`$, $`b=0.3`$. By work of Crovisier and Pujals, and of Correa and Flores, an ergodic measure whose stable manifolds leave a trapping disc defines a semiconjugacy to a continuous map of a dendrite; for Hénon maps a positive exponent larger than $`\log(4|b|)`$ is sufficient. At the classical parameters, for a suitable disc and every ergodic measure of entropy larger than $`\frac12\log2`$, we prove with computer assistance that the dendrite has a branch point. For the non-periodic ergodic measures of exponent larger than $`\log1.2`$ that are homoclinically related to the fixed point, the dendrite is always the same, has at least five branch points, and carries a map of entropy larger than $`0.4189`$. We also prove that no semiconjugacy with connected, non-separating fibres sends the classical map to a unimodal map of entropy larger than $`0.4141`$. We then relate the number of branch points to tangencies between stable and unstable manifolds, and prove that for $`b=0.3`$ there is a generic homoclinic tangency at some $`a_*`$ within $`10^{-100}`$ of $`1.4`$. With known theorems on homoclinic tangencies, this gives parameters at this distance for which the number of branch points is infinite, and a set of positive measure of parameters for which there is an SRB measure on a strange attractor that the dendrite sees as a periodic orbit. Whether the classical attractor is chaotic remains open.

## Contents

```
paper/   main.tex, main.pdf, fig1.pdf
code/    programs used in the proofs, and the figure (Python)
lean/    Lean 4 project, library HenonTree
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3 with the packages of `requirements.txt` (numpy, scipy, sympy, python-flint, matplotlib).

```bash
pip install -r requirements.txt
sh code/run_all.sh    # about two minutes
```

The section "Code" of the paper says which program is used for which statement. `code/figure.py` draws Figure 1 and is not used in the proofs.

## Check the Lean proofs

Lean 4.37.0 and Mathlib v4.37.0 (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```bash
cd lean
lake exe cache get      # downloads the compiled Mathlib
sh check_axioms.sh      # builds, then prints the axioms: only propext, Classical.choice, Quot.sound
```

No `sorry` and no `axiom`. Lean proves that the facts (a)-(d) of Section 7 of the paper imply the conclusion of Theorem 6.2.
These facts are proved by hand in the paper. The other results are not formalized. See `lean/README.md`.

## Cite

```bibtex
@misc{Mohamed2026HenonTree,
  author = {Sameh Mohamed},
  title  = {A branched tree model for the classical Hénon map},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25602505},
  url    = {https://github.com/Ruwad-io/papers/tree/main/henon-branched-tree}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
