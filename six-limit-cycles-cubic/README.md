# Six limit cycles in a box of planar cubic vector fields: a global bound, prescribed multiplicities and a nominal fold

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25520912](https://doi.org/10.5281/zenodo.25520912).

<!-- figure -->
![Sketch: six nested closed loops around a central point, attracting loops in gold and repelling loops dashed in vermilion.](figure.png)

*5 loops at chosen positions, gold attracting, dashed vermilion repelling. The paper shows that any choice of up to six small positions is realized in its box, with no other loop anywhere, and that a seventh is impossible. Sketch.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

A limit cycle is a closed loop that a moving point keeps following, like the steady beat of a heart or
of a pendulum clock. Hilbert asked in 1900 how many such loops a planar system given by polynomials of
a given degree can have. The question is still open even for degree two.

This paper looks at a small explicit box of planar systems of degree three, around one rational
example. It proves that every system in the box has at most six limit cycles in the whole plane,
counted with multiplicity, and that six is reached: any choice of up to six small positions for the
loops can be produced by some system of the box, with no other loop anywhere. For the central family
without perturbation it also finds the exact parameter where two loops merge and vanish, between
1.96443 × 10⁻¹⁹ and 1.96446 × 10⁻¹⁹.

Why it matters: exact global counts of limit cycles are rare, even for one family. The proof combines
pen-and-paper arguments with computer checks in interval arithmetic, and lists every computer check
separately so that anyone can replay it.

## Technical summary

We give a computer-assisted proof of a sharp upper bound of six limit cycles, counted with multiplicity in the entire real plane, in explicit coefficient boxes around a rational cubic field. A signed return map pairs the two sections of each inner cycle. A positive thirteenth derivative bounds their total multiplicity. Interpolation excludes an additional outer cycle in the saturated case. On a six-parameter slice we prescribe any sufficiently small multiset of up to six positive section coordinates, including collisions, with no further cycles. The unperturbed radial family has a unique fold at a parameter between $`1.96443`$ and $`1.96446`$ times $`10^{-19}`$. The numerical hypotheses are listed separately from the mathematical arguments that use them.

## Contents

```
paper/   main.tex, main.pdf
code/    inputs and archived reports of the 39 computer checks, and their replay script
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Section 7 of the paper lists every numerical obligation. `code/cases.txt` gives, for each, the command, the
input and the archived report; `code/inputs-results.sha256` fixes all of them. The commands are those of the
open-source library dynacert (https://github.com/Ruwad-io/dynacert), commit `59c6add`.

```bash
git clone https://github.com/Ruwad-io/dynacert.git && (cd dynacert && git checkout 59c6add && cargo build --locked --release -p dynacert --bin dynacert-call)
export PATH="$PWD/dynacert/target/release:$PATH"
sh code/run_all.sh
```

On the author's machine, 27 reports were byte-identical and 12 equal after removing only the timing field
(`code/replay.txt`). The `return_count` run takes the longest. The zero-counting and prescription arguments
are proved on paper.

## Cite

```bibtex
@misc{Mohamed2026SixLimitCyclesCubic,
  author = {Sameh Mohamed},
  title  = {Six limit cycles in a box of planar cubic vector fields: a global bound, prescribed multiplicities and a nominal fold},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25520912},
  url    = {https://github.com/Ruwad-io/paper-six-limit-cycles-cubic}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
