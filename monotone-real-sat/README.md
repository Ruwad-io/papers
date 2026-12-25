# Monotone real circuits for unique 3-SAT: bounds in the number of variables

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25446129](https://doi.org/10.5281/zenodo.25446129).

<!-- figure -->
![Nine unknowns on a circle, each rule drawn as a triangle joining three of them.](figure.png)

*15 rules on 9 unknowns, each drawn as a triangle. Exactly one assignment obeys them all.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Take a logic puzzle on n yes/no unknowns, written as many small rules of three unknowns
each. A machine receives, for each possible rule, one bit: "this rule is in the puzzle" or
"this rule is deleted". It must say "yes" when the remaining puzzle has exactly one
solution and "no" when it has none. The machine is *monotone*: deleting more rules can
never turn a "yes" into a "no". Its parts may be any increasing functions of real numbers,
and it may even flip coins.

This paper proves that such a machine needs a number of parts that grows faster than any
polynomial: like 2 to the power of n^(3/4), up to smaller factors. It also shows where this
method of proof stops. These results do not bear on the P versus NP question.

Why it matters: monotone machines are one of the few settings where mathematicians can
prove that a task is truly expensive. This paper extends such proofs to a natural question
about logic puzzles.

## Technical summary

Give a monotone circuit one input bit for each strict $`3`$-clause on $`n`$ variables, telling whether the clause is deleted. The circuit must answer $`1`$ when the remaining formula has exactly one model and $`0`$ when it has none. Gates may compute arbitrary non-decreasing real functions of at most $`r`$ arguments, and the circuit may be randomised. Our main result is that $`2^{\Omega_r(n^{3/4}/\log n)}`$ gates are needed, and $`2^{\Omega_r(\sqrt n/\log n)}`$ when every variable occurs at most five times. The proof transfers the robust-sunflower bound of Cavalar, Kumar and Rossman to monotone real circuits by an ordered closure, and encodes Reed–Solomon graphs into $`3`$-CNFs with $`O(q^{4/3})`$ variables. We show that the exponent $`3/4`$ is the limit of such encodings, that $`1/2`$ cannot be improved in the bounded-occurrence case without a new record for explicit monotone real circuit lower bounds, and that for monotone Boolean formulas the answer is $`2^{\Theta(n)}`$. None of this bears on P versus NP.

## Contents

```
paper/   main.tex, main.pdf
code/    computer checks and certificates cited in the paper
lean/    Lean 4 project MonotoneRealSat: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install numpy scipy`.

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

## Cite

```bibtex
@misc{Mohamed2026MonotoneRealSat,
  author = {Sameh Mohamed},
  title  = {Monotone real circuits for unique 3-SAT: bounds in the number of variables},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25446129},
  url    = {https://github.com/Ruwad-io/papers/tree/main/monotone-real-sat}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
Third-party code is listed in `NOTICE`.
