# Exponential lower bounds for circuits of unions and XOR-sums, and a bound for Sidon sets that survives resets

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25506886](https://doi.org/10.5281/zenodo.25506886).

<!-- figure -->
![Eight rooks on a patterned board, one in each row and column.](figure.png)

*One of the 40,320 ways to place 8 rooks with none attacking another: one per row and per column.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Picture a chessboard of size 10 × 10 and 10 rooks placed so that no two attack each other:
one rook in each row and in each column. There are 3,628,800 such placements. Now imagine
a machine that builds big lists of such pictures from small ones, using only two
operations: "put two lists together", and "combine every picture of one list with every
picture of another by a light-switch rule (on + on = off)".

This paper proves that any such machine that builds exactly the list of all rook
placements needs a number of parts that grows exponentially with the size of the board,
while 10,340 parts suffice for a 10 × 10 board. It proves similar results for other
lists, and finds the exact cost for a special family called Sidon sets. Some of these
results break if the machine is allowed tiny extra moves, such as swapping two squares;
the Sidon result survives.

Why it matters: such machines are a way to store all solutions of a puzzle in compressed
form, as done in some AI and verification tools. The paper shows what they cannot
compress.

## Technical summary

We study circuits whose gates take unions and XOR-sums $`A\oplus B=\{a\oplus b\}`$ of sets of binary words, starting from affine subspaces of $`\mathbb{F}_2^n`$: Minkowski circuits over the group $`\mathbb{F}_2^n`$, or monotone circuits modulo $`x_i^2=1`$. The model simulates DNNFs with linear overhead and gets every linear code at unit cost. Our main result is an analogue over $`\mathbb{F}_2`$ of the theorem of Jerrum and Snir on the permanent: every such circuit producing the $`n\times n`$ permutation matrices has $`2^{\Omega(n)}`$ nodes, while $`n2^n+n^2`$ suffice. We prove similar bounds for independent sets of bounded-degree expanders, and show that the smallest circuit producing a Sidon set $`T`$ has exactly $`2\lceil|T|/2\rceil-1`$ nodes. The first two bounds are fragile: exchanging two coordinates on wires, or resetting one coordinate to zero, gives polynomial size. The bound for Sidon sets survives resets and yields explicit satisfiable $`3`$-CNFs whose model sets need $`2^{\Omega(n^{\log_32})}`$ nodes with unions, sums and resets instead of $`2^{\Omega(\sqrt n)}`$. It also survives the free rewriting of a fixed constant fraction of the coordinates, and arbitrary affine maps on wires whose modifications of the output span fewer than $`\frac12\log_2|T|`$ dimensions; for the cubic parabola, $`\log_2|T|`$ dimensions suffice to make it easy. With arbitrary affine maps on wires these sets become easy, and whether every satisfiable $`3`$-CNF then has polynomial-size circuits is open; we give a reformulation in terms of range avoidance and partial results.

## Contents

```
paper/   main.tex, main.pdf
code/    computer checks and certificates cited in the paper
lean/    Lean 4 project XorUnionCircuits: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install numpy`.

```bash
cd code && bash run_all.sh
```

File names cited in the paper are relative to `code/`.

Version 2 adds `code/rust-checks/` (Rust, exact integer arithmetic): the table of Justesen distances, the gate
counts of the short circuit for m = 6, 18, …, 1458, and the exhaustive tests of the confined bound.

```bash
sh code/rust-checks/run_all.sh    # compares with the archived outputs out-*.txt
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
@misc{Mohamed2026XorUnionCircuits,
  author = {Sameh Mohamed},
  title  = {Exponential lower bounds for circuits of unions and XOR-sums, and a bound for Sidon sets that survives resets},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25506886},
  url    = {https://github.com/Ruwad-io/paper-xor-union-circuits}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
