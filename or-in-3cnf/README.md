# How many auxiliary variables does a 3-CNF need to express a long disjunction?

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25435858](https://doi.org/10.5281/zenodo.25435858).

<!-- figure -->
![One hundred detectors on a ring; fifteen helper switches inside, each detector tied to a pair of helpers.](figure.png)

*100 detectors on the ring, 15 helper switches inside. Fifteen helpers have 105 pairs, enough to give each detector its own pair: that is why about √(2n) can work, and why fewer than 15 cannot.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Imagine a building with 100 smoke detectors and one rule: "the alarm rings if at least one
detector sees smoke". A computer that checks rules like this (a "SAT solver") is very
picky: it only reads short rules, each about at most three detectors. So we must cut the
long rule into many short ones, and glue them together with extra "helper" switches.

The usual way is like a relay race: detector 1 passes the message to detector 2, which
passes it to detector 3, and so on. It needs almost one helper per detector: 97 helpers for
100 detectors, 999,997 for a million.

This paper finds a much shorter way, and proves that nobody can do much better. For a
million detectors, at least 1,415 helpers are always needed, and the new way uses close to
that number, instead of almost a million.

Why it matters: SAT solvers check computer chips, plan schedules and test software. They
are fed with millions of short rules like these. Fewer helpers means a smaller puzzle for
the computer to solve. A computer search confirms the exact numbers for small buildings,
and the key steps are checked by a proof assistant (Lean), a program that checks every
step of a proof.

## Technical summary

For $`n\ge4`$, the textbook way to write the clause $`x_1\vee\dots\vee x_n`$ in $`3`$-CNF uses $`n-3`$ auxiliary variables. Let $`H_3(n)`$ be the least number of auxiliary variables $`y`$ of a $`3`$-CNF $`F(x,y)`$ such that, for every $`x\in\{0,1\}^n`$, $`\exists y F(x,y)`$ holds exactly when $`x\neq0`$. We show 
```math
\tfrac12+\sqrt{2n+\tfrac14}\ \le\ H_3(n)\ \le\ \sqrt{2n}+4(2n)^{1/4}+O(n^{1/8})\qquad(n\ge 17),
```
and the upper bound is achieved by an encoding in which every nonzero $`x`$ has *exactly one* extension. The lower bound comes from an exact formula: $`H_d(n)`$ is the least $`h`$ for which some minimally unsatisfiable CNF on $`h`$ variables with clauses of length at most $`d`$ has total "slack" $`\sum_C(d-|C|)\ge n`$, and a weighted form of Bollobás's set-pairs inequality, supplemented by a separate argument for $`h=7,8`$, bounds the slack by $`\binom h2`$ for $`d=3`$ and $`h\ge7`$. For fixed $`d\ge3`$, we prove $`H_d(n)=((d-1)! n)^{1/(d-1)}+O_d(n^{1/(d-1)^2})`$. Any $`d`$-CNF representation of a Boolean function of CNF width $`w`$ needs at least $`H_d(w)`$ auxiliary variables. This lower bound can be strict. We give exact values for small $`n`$ and prove that, for $`n\ge4`$, a $`3`$-CNF representation of the disjunction with unique extensions needs at least $`2n-4`$ clauses. For thresholds in $`3`$-CNF we obtain $`\Theta(\sqrt n)`$ auxiliary variables for $`\mathrm{Th}^n_k`$ with $`k`$ fixed, $`\Theta(n)`$ for $`\mathrm{Th}^n_{\lceil\alpha n\rceil}`$ with $`0.0624<\alpha<0.7930`$, as for parity. The second-order term of $`H_3(n)`$ is open.

## Contents

```
paper/   main.tex, main.pdf
code/    computer checks and certificates cited in the paper
lean/    Lean 4 project OrIn3CNF: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install ortools python-sat`.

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
@misc{Mohamed2026OrIn3CNF,
  author = {Sameh Mohamed},
  title  = {How many auxiliary variables does a 3-CNF need to express a long disjunction?},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25435858},
  url    = {https://github.com/Ruwad-io/papers/tree/main/or-in-3cnf}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
