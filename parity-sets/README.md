# Vertex sets with prescribed induced-degree parities: the optimal lower bound 2^(n/2)

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25435431](https://doi.org/10.5281/zenodo.25435431).

## In plain words

At a party of 20 people, some pairs are friends, and everyone has at least one friend.
Each guest also has a wish: "even" or "odd". You want to pick a group of guests so that
each chosen guest has, inside the group, an even or odd number of friends, as they wished.
The empty group always works. How many good groups are there, at least?

This paper proves that there are always at least 1,024 good groups for 20 guests, and in
general at least 2 to the power of half the number of guests (a slightly different formula
holds for an odd number of guests). This is the best possible: some parties, such as one
person friends with everybody else, or guests paired off two by two, with suitable wishes,
have exactly that
many. It improves an earlier bound of Gutin, Hao and Zhou (2026), and gives a fast method to
find a good group that is not in a given list.

Why it matters: odd/even rules on networks appear in error-correcting codes and in puzzles
such as "Lights Out". The paper gives the exact minimum and the shapes that reach it.

## Technical summary

Let $`G`$ be a graph on $`n`$ vertices without isolated vertices and let $`\ell\colon V(G)\to\{0,1\}`$ prescribe a parity at every vertex. A set $`S\subseteq V(G)`$ is $`\ell`$-admissible if every $`v\in S`$ has $`\deg_{G[S]}(v)\equiv\ell(v)\pmod 2`$. We prove that the number $`N_\ell(G)`$ of $`\ell`$-admissible sets (the empty set included) is at least $`2^{n/2}`$ for even $`n`$ and $`3\cdot2^{(n-3)/2}`$ for odd $`n`$, for every $`\ell`$. The bound is attained by stars and by perfect matchings, improves the bound $`3^{n/4}`$ of Gutin, Hao and Zhou (2026), and is optimal. The proof is a three-term recursion (deletion, local complementation, pivot); it also characterises the extremal pairs $`(G,\ell)`$ recursively and gives a polynomial-time algorithm that outputs an admissible set outside any given list of fewer than $`2^{n/2}`$ sets. We also show $`N_\ell(G)\le2^{n-1}+1`$, that the multiset $`\{N_\ell(G)\}_\ell`$ is invariant under local complementation, and, through a cut-rank formula for $`N_\ell(G)`$, that the Aigner–van der Holst interlace polynomial satisfies $`\min Q(G;4)=(2+o(1)) 3^n`$ over graphs on $`n`$ vertices.

## Contents

```
paper/   main.tex, main.pdf
code/    computer checks and certificates cited in the paper
lean/    Lean 4 project ParitySets: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install networkx`.

```bash
cd code && bash run_all.sh
```

The C tests also need a C compiler and the graph generator `geng` of nauty
(`brew install nauty` or `apt install nauty`); set `GENG` if it is not on the PATH.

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
@misc{Mohamed2026ParitySets,
  author = {Sameh Mohamed},
  title  = {Vertex sets with prescribed induced-degree parities: the optimal lower bound 2^(n/2)},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25435431},
  url    = {https://github.com/Ruwad-io/paper-parity-sets}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
