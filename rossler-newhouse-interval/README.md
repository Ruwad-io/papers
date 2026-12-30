# The classical parameter of the Rössler system lies inside a Newhouse interval

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean proofs. arXiv: *to be added*. DOI: [10.5281/zenodo.25796103](https://doi.org/10.5281/zenodo.25796103).

<!-- figure -->
![Above, the Rössler attractor seen from above: many thin loops around an empty centre, with a short red segment that they all cross. Below, two zigzag curves over time, a blue one and a red one with dots; they coincide in a pale gold area at the left and then separate at a gold star. A thin gold strip marks the place of the fold.](figure.png)

*Above: Rössler’s attractor, seen from above; it crosses the red segment once per turn. Below: the place of the crossing, turn after turn. The band is folded in the gold strip. Blue: the orbit of the fold. Red: an orbit that passes at distance 0.01 from the fold. They stay together for 13 turns (star). Sketch.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

In 1976 Otto Rössler wrote three short equations for a point (x, y, z) that moves in space: x' = -y - z, y' = x + 0.2 y, z' = 0.2 + z (x - c). With c = 5.7 the point turns around a centre, about once every six units of time, and draws a thin band. At each turn the band is stretched and one side of it is folded over the other. The motion never seems to repeat. Chaotic orbits are known to exist in this system. But they could be exceptional: nobody has proved that a typical motion does not settle, after a very long time, into a cycle.

Two families of curves organise the motion on a cross-section of the band. Two points on the same curve of the first family come closer and closer. Two points on the same curve of the second family move apart. Most of the time, curves of the two families cross. Sometimes they only touch, like a circle and a tangent line. Such a contact is fragile: after a tiny change of c, the two curves miss each other or cross twice. But it matters: for some values of c very close to it, a cycle attracts all the points around it.

In the 1970s Sheldon Newhouse discovered that contacts can be impossible to get rid of: when one pair of curves separates, another pair touches. We prove that this happens at Rössler's value. There is a small interval around c = 5.7 such that, for every c in it, a curve of the first family touches a curve of the second.

So values of c with infinitely many attracting cycles exist as close as you want to 5.7. The theorem does not say what happens at exactly c = 5.7: whether Rössler's picture is chaotic is still an open question. The interval given by the proof is also extremely small.

## Technical summary

The Rössler system $`x'=-y-z`$, $`y'=x+\frac15y`$, $`z'=\frac15+z(x-c)`$ with $`c=5.7`$ is a standard example of a chaotic flow. We prove that $`5.7`$ is an interior point of a Newhouse interval. There is an open interval $`J`$ around $`5.7`$ such that, for every $`c\in J`$, an unstable leaf of a horseshoe of the second iterate of the return map is tangent to a limit of arcs of the stable manifold of the periodic orbit that turns once. The parameters for which this periodic orbit has a quadratic homoclinic tangency are dense in $`J`$. It follows that the chain recurrent set of the return map is not hyperbolic for $`c=5.7`$, that attracting periodic orbits exist for an open and dense set of $`c\in J`$, and that infinitely many of them coexist for a residual set of $`c\in J`$. The proof is Newhouse's comparison of a thin and a thick Cantor set. The strong contraction of the flow makes the first set extremely thin. The same contraction allows us to make the second set extremely thick. The two thicknesses are about $`10^{-28}`$ and $`10^{32}`$, and the method works because their product is larger than 1. The proof is computer-assisted: eleven lists of inequalities are verified in interval arithmetic, and a part of the arguments that use them is also checked in Lean 4. The theorem does not decide whether the classical attractor is chaotic.

## Contents

```
paper/   main.tex, main.pdf, fig-attractor.pdf, fig-passage.pdf
code/    programs that verify the facts (F1)-(F11), with tests and reference outputs (C++ with CAPD, Rust, Python)
lean/    Lean 4 project, library RosslerNewhouse
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

The quick run needs Rust with `cargo` (1.86 or later) and Python 3.9 or later. It starts from the stored tables in `code/data/` and verifies all eleven facts and all the numerical inequalities of the text.

```bash
bash code/run_quick.sh                                       # about 1 minute
```

The full run computes the tables again from zero. It also needs a C++17 compiler, the library [CAPD](https://github.com/CAPDGroup/CAPD) 6.1.0, two Rust crates that `cargo` downloads, and the Python packages of `requirements.txt` (gmpy2, numpy).

```bash
pip install -r requirements.txt
CAPD_PREFIX=/path/to/capd N=5 bash code/run_all.sh           # 34 minutes
```

Times are for a MacBook Pro with an M4 Max processor. Both runs also give false statements and wrong data to the programs, which have to refuse them, and compare the outputs with `code/reference/`. See `code/README.md` for the installation of CAPD, and `code/PROGRAMS.md` for the program and the test behind each statement.

## Check the Lean proofs

Lean 4.37.0 and Mathlib v4.37.0 (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```bash
cd lean
lake exe cache get      # downloads the compiled Mathlib
lake build
bash check_axioms.sh    # prints the axioms: only propext, Classical.choice, Quot.sound
```

No `sorry` and no `axiom`. Lean checks a part of the arguments that are done by hand, under stated hypotheses: the density of the holes, the distortion estimate, the formulas for the stable directions, the final comparison of the thin and the thick set, the change of sign of the trace that gives the sinks, and the proof of Theorem 1.2(3),(4). The return map of the Rössler system is not defined in Lean. The facts (F1)-(F11) are hypotheses there: they are verified by the programs in `code/`, not by Lean. See `lean/README.md` for the exact list, and for what is not formalized.

## Cite

```bibtex
@misc{Mohamed2026RosslerNewhouse,
  author = {Sameh Mohamed},
  title  = {The classical parameter of the Rössler system lies inside a Newhouse interval},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25796103},
  url    = {https://github.com/Ruwad-io/papers/tree/main/rossler-newhouse-interval}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
