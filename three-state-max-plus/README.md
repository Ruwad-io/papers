# Positivity of max-plus automata is undecidable with three states

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean proofs. arXiv: *to be added*. DOI: [10.5281/zenodo.25535621](https://doi.org/10.5281/zenodo.25535621).

<!-- figure -->
![Three rows of circles, one row per state, with the best scores written inside. A thick line follows the best run from left to right and ends at a star with the final score, minus one.](figure.png)

*A machine with three states reads a word of three letters. Each circle holds the best score so far in one state, and the thick line is the best run. This word encodes a computation that halts, and its score is −1. Change one letter: the score is at least 0. Among the 399 words of at most three letters, it is the only one with a negative score. Computed with the matrices of the paper, before the initial and final weights are removed; the reset letter takes away 1.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Take a machine with three counters. Each instruction moves points between the counters, and at each step the
machine may choose the best of several moves. The final score of a list of instructions is the best score that
the machine can reach. This is a *max-plus automaton* with three states.

A simple question: does every list of instructions give a score of at least zero? For example, if one short list gives
-1, the answer is no, and that list proves it. If the answer is yes, no finite test can prove it, because there are
infinitely many lists.

This paper shows that no computer program can answer this question for all such machines, even with only three
states and a fixed set of instruction names. The best earlier result needed 553 states. A recent preprint says that with
two states a program can always decide, so three would be the exact limit.

The same construction works with ordinary numbers. Take a finite set of 3 by 3 tables of nonnegative numbers and multiply
them in the order you like. Can you make the product shrink to zero exponentially fast? No program can answer this in all cases.

Why it matters: these machines describe schedules, costs and the running time of programs. The result shows that a
fully automatic check is impossible even for very small ones. The three main theorems are checked by
computer in the proof assistant Lean.

## Technical summary

We prove that it is undecidable whether a max-plus automaton with three states gives a nonnegative value to every nonempty word. The alphabet is fixed, the weights lie in $`\mathbb Z\cup\{-\infty\}`$, and all states are initial and final with zero weight. The best previous bound was 553 states, and 554 when all states are initial and final, due to Daviaud, Guillon and Merlet, who asked what happens between 2 and 552 states. Only one letter depends on the instance, and its matrix is a tropical outer product. For our instances the tropical joint spectral radius is $`-1/(L+1)`$, where $`L`$ is the length of a shortest encoding of a halting computation. It follows that its sign is undecidable for finite sets of $`3\times3`$ matrices, and that the shortest word of negative value has no computable length bound. The same matrices, read in ordinary arithmetic, show that it is undecidable whether the lower spectral radius of a finite set of nonnegative dyadic $`3\times 3`$ matrices is less than one. These three theorems are formalized in Lean 4.

## Contents

```
paper/   main.tex, main.pdf
code/    independent test of the identities of the paper on random signed graphs (Python)
lean/    Lean 4 project, library ThreeStateMaxPlus
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

The script compares the scores with a direct decoding of the words, in exact arithmetic. It is a test, not a proof.
Python 3.9 or later, standard library only.

```bash
sh code/run_all.sh    # about 25 seconds
```

## Check the Lean proofs

Lean 4.37.0 and Mathlib v4.37.0 (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```bash
cd lean
lake exe cache get      # downloads the compiled Mathlib
lake build
bash check_axioms.sh    # every constant uses only propext, Classical.choice, Quot.sound
```

No `sorry` and no `axiom`. `lean/ETAT.md` lists the statements of the paper checked in Lean.

## Cite

```bibtex
@misc{Mohamed2026ThreeStateMaxPlus,
  author = {Sameh Mohamed},
  title  = {Positivity of max-plus automata is undecidable with three states},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25535621},
  url    = {https://github.com/Ruwad-io/paper-three-state-max-plus}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
