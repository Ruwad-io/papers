# Three colours suffice for long proofs of Paris–Harrington instances

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean proofs. arXiv: *to be added*. DOI: [10.5281/zenodo.25545501](https://doi.org/10.5281/zenodo.25545501).

<!-- figure -->
![Twelve numbered stars on a circle, with a line in one of three colours between every two. Thick lines of a single colour join a few stars.](figure.png)

*The simplest case: every pair of numbers from 1 to 12 gets one of three colours, at random. The thick lines join 2, 6, 7, 10: all their pairs are blue, and the set has 4 members, at least as many as its smallest number, 2. The paper studies the same question for larger groups than pairs.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

At any party of six people, three of them all know each other, or three of them are all strangers. Order appears when a
group is large enough. The Paris–Harrington principle is a stronger statement of this kind. It is true, but the usual
rules of arithmetic, called Peano arithmetic, cannot prove it in general.

Each single case can be proved, for example "groups of 10, with three labels, some size N is enough". But how long is
the shortest proof? In 2017 Anton Freund showed that some cases have only absurdly long proofs when the number of labels
grows. He asked if this is still true with a fixed number of labels, for example eight.

This paper answers yes, and three labels are enough. In a natural weaker part of arithmetic, the proofs become longer
than the values of any function that Peano arithmetic can prove to be computable. With two labels the situation is different:
a simple procedure writes down a proof in the same weaker part of arithmetic.

Why it matters: a true and simple statement can have a proof that nobody could ever write in a given system, although a
slightly stronger system proves it easily. The paper finds the exact number of labels where this happens. The counting part is
checked by computer in the proof assistant Lean. The step from counting to proofs of arithmetic is checked too, for one
standard way of writing such proofs. No expert has reviewed the paper yet.

## Technical summary

Freund asked whether the Paris–Harrington instances of arity $`n`$, minimum size $`n+1`$ and a constant number of colours still have only very long proofs in $`\mathrm{I}\Sigma_{n-2}`$, in particular with eight colours. We answer yes, and show that three colours suffice. For any fixed number of colours at least three, the codes of all proofs eventually exceed $`J(F_{\varepsilon_0}(n-3))`$ for every function $`J`$ provably total in Peano arithmetic. Two colours do not suffice: for every minimum size, proofs in the same fragment can then be constructed primitive recursively. The lower bound combines a descending sequence of ordinals with a local Ramsey argument that keeps the arity and reduces the palette to three colours. The bounds on witnesses are verified in Lean, for two and for three colours. The bound on codes is verified too, for a coded one-sided calculus with all axioms of $`\mathrm{I}\Sigma_{n-2}`$ and any true $`\Pi_1`$ axioms, and for a prenex form of the statement.

## Contents

```
paper/   main.tex, main.pdf
code/    independent tests of three combinatorial steps (Python)
lean/    Lean 4 project, library ThreeColourProofs
lean-arithmetic/    Lean 4 project, bound on codes of arithmetical proofs
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

The script tests the gluing colouring on all lists of block sizes up to arity 14, and two other steps on random
colourings. These are tests, not proofs. Python 3.9 or later, standard library only.

```bash
sh code/run_all.sh    # about one second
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

The bound on codes of arithmetical proofs is in a second project, which downloads the AlphaCentauri library
(revision `639affd0`, Apache License 2.0). The first build compiles that library and takes much longer.

```bash
cd lean-arithmetic
lake exe cache get
lake build
bash check_axioms.sh
```

AlphaCentauri states some results from the literature as Lean axioms. `check_axioms.sh` checks that no declaration of this
project depends on them.

The main statement is `GPalette.genuine_price` in `ArithmeticProofs/Sentence.lean`.

## Cite

```bibtex
@misc{Mohamed2026ThreeColourProofs,
  author = {Sameh Mohamed},
  title  = {Three colours suffice for long proofs of Paris–Harrington instances},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25545501},
  url    = {https://github.com/Ruwad-io/papers/tree/main/three-colour-paris-harrington}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
