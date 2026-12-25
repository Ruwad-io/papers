# Spanning trees are exponentially hard for tropical circuits with scalar gates

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25435816](https://doi.org/10.5281/zenodo.25435816).

<!-- figure -->
![Star chart of fourteen towns joined by possible roads; the most valuable spanning tree is drawn in gold.](figure.png)

*Fourteen towns, the possible roads and their values. In gold, the most valuable tree: total 79.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Imagine 100 towns and a list of possible roads between them, each with a value. A
*spanning tree* is a set of roads that links every town to every other, with no loop. A
classic question asks for the spanning tree of largest total value.

Now take a very simple calculator: it can only add numbers, take the larger of two
numbers, and multiply by a positive constant. This is exactly a kind of neural network
studied by Hertrich and Stargalla, who asked whether such a calculator can find the value
of the best spanning tree with a reasonable number of steps. This paper answers no: the
number of additions must grow exponentially with the number of towns. Each time you add a
fixed number of towns, the calculator must at least double in size.

The paper also says which road maps are easy and which are hard. Maps that look like a
tree are easy. Maps that contain a large grid, like the streets of Manhattan, are hard, and
the difficulty is measured by the size of the largest grid hidden in the map.

Why it matters: it shows a precise limit of what this family of neural networks can
compute, for one of the most basic problems of network design.

## Technical summary

A scalar tropical circuit uses the gates $`\max`$, $`+`$ and multiplication by positive real constants; it is the model of monotone neural networks of Hertrich and Stargalla, who proved exponential lower bounds for directed spanning trees and perfect matchings and asked about undirected spanning trees. We answer their question: every scalar tropical circuit that computes the maximum weight of a spanning tree of $`K_n`$, even only on $`0/1`$ inputs, has $`2^{\Omega(n)}`$ addition gates. The proof never uses integrality. It only looks at the values of the circuit on single edges, triangles and Hamiltonian paths, and it is an instance of a general criterion for matroids. For an arbitrary graph $`G`$ the answer is governed by grid minors: the $`k\times k`$ grid needs $`2^{\Theta(k)}`$ additions, a minor-closed class of graphs either has bounded treewidth and linear-size circuits or contains all grids, which need $`2^{\Omega(\sqrt m)}`$ additions on $`m`$ edges, and on classes that exclude a minor the complexity is $`2^{\Omega(\operatorname{tw}(G))}`$, while $`2^{O(\operatorname{tw}(G)\log\operatorname{tw}(G))}|V(G)|`$ gates suffice. Companion papers treat matroids of bounded branch-width and approximation.

## Contents

```
paper/   main.tex, main.pdf
lean/    Lean 4 project TropicalSpanningTrees: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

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
@misc{Mohamed2026TropicalSpanningTrees,
  author = {Sameh Mohamed},
  title  = {Spanning trees are exponentially hard for tropical circuits with scalar gates},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25435816},
  url    = {https://github.com/Ruwad-io/papers/tree/main/tropical-spanning-trees}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
