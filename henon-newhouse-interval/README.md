# The classical Hénon parameter lies inside a Newhouse interval

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean proofs. arXiv: *to be added*. DOI: [10.5281/zenodo.25791176](https://doi.org/10.5281/zenodo.25791176).

<!-- figure -->
![Above, the folded curve of the Hénon attractor in a four-sided region, with a gold strip where the folds are and a circled point at the right end. Below, an enlarged sketch: many vertical blue lines with narrow gaps, and four red curves with rounded noses; gold stars mark the noses that touch a blue line.](figure.png)

*Above: Hénon’s attractor; all folds used in the proof are in the gold strip. Below: the idea near the circled point. The blue curves form a set whose gaps are very narrow. The red curves turn back at their noses. When the parameter moves, the noses move, but they are never all in gaps: a star marks each contact. Sketch.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Take a point (x, y) in the plane and apply the same rule again and again: go to (1 - a x² + y, 0.3 x). With a = 1.4, the point (0, 0) goes to (1, 0), then to (-0.4, 0.3), then to (1.076, -0.12). In 1976 Michel Hénon saw such points draw a thin, folded curve that never seems to repeat.

Two families of curves organise the motion. Two points on the same curve of the first family come closer and closer. Two points on the same curve of the second family move apart. Most of the time, curves of the two families cross. Sometimes they only touch, like a circle and a tangent line. Such a contact is fragile: after a tiny change of a, the two curves miss each other or cross twice. But it matters: for some values of a very close to it, a cycle attracts all the points around it.

In the 1970s Sheldon Newhouse discovered that contacts can be impossible to get rid of: when one pair of curves separates, another pair touches. We prove that this happens at Hénon's value. There is a small interval around a = 1.4 such that, for every a in it, a curve of the first family touches a curve of the second.

So values of a with infinitely many attracting cycles, and values with a strange attractor, both exist as close as you want to 1.4. The theorem does not say what happens at exactly a = 1.4: whether Hénon's picture is chaotic is still an open question. The interval given by the proof is also extremely small, about 10^-33 at most.

## Technical summary

The Hénon map $`F_a(x,y)=(1-ax^2+y, \frac{3}{10}x)`$ with $`a=\frac75`$ is the standard example of a strange attractor in the plane. We prove that $`\frac75`$ is an interior point of a Newhouse interval. There is an open interval $`J`$ around $`\frac75`$ such that, for every $`a\in J`$, an unstable leaf of a horseshoe is tangent to the stable manifold of a point whose orbit avoids narrow bands around the folds. The parameters for which the fixed point of the attractor has a quadratic homoclinic tangency are dense in $`J`$. It follows that the chain recurrent set of the classical map is not hyperbolic, that sinks exist for an open and dense set of $`a\in J`$, and that infinitely many sinks coexist for a residual set of $`a\in J`$. The proof is Newhouse's comparison of a thin and a thick Cantor set, but here both sets are explicit. It is computer-assisted: twelve lists of inequalities are verified in interval arithmetic, and a part of the arguments that use them is also checked in Lean 4. The theorem does not decide whether the classical attractor is chaotic.

## Contents

```
paper/   main.tex, main.pdf, fig-attractor.pdf
code/    programs that verify the facts (C1)-(C12), with tests and reference outputs (Rust, Python)
lean/    Lean 4 project, library HenonNewhouse
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

You need `rustc` 1.86 or later, a C++17 compiler (for one test), and Python 3.10 or later with the packages of `requirements.txt` (python-flint, mpmath, numpy).

```bash
pip install -r requirements.txt
bash code/run_quick.sh /tmp/quick    # about 2 minutes with 8 threads
bash code/run_all.sh /tmp/full       # about 40 minutes with 9 threads
```

Times are for a MacBook Pro with an M4 Max processor. The complete run verifies all twelve facts, repeats the tests and compares the results with `code/reference/`. The quick run verifies only a part of the cases for (C5) to (C11), so it does not prove these facts. See `code/README.md`, and `code/PROGRAMS.md` for the program behind each statement.

## Check the Lean proofs

Lean 4.37.0 and Mathlib v4.37.0 (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```bash
cd lean
lake exe cache get      # downloads the compiled Mathlib
lake build
bash check_axioms.sh    # prints the axioms: only propext, Classical.choice, Quot.sound
```

No `sorry` and no `axiom`. Lean checks a part of the arguments that are done by hand: the logic of the induction on arcs (Section 5 of the paper), most of the constants of the distortion estimate, the gap argument, and the last steps of Theorem 1.2(3),(4) under stated hypotheses. The facts (C1)-(C12) are hypotheses there: they are verified by the programs in `code/`, not by Lean. See `lean/README.md` for the exact list, and for what is not formalized.

## Cite

```bibtex
@misc{Mohamed2026HenonNewhouse,
  author = {Sameh Mohamed},
  title  = {The classical Hénon parameter lies inside a Newhouse interval},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25791176},
  url    = {https://github.com/Ruwad-io/papers/tree/main/henon-newhouse-interval}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
