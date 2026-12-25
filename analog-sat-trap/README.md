# Rigorous traps for parity formulas in the analog SAT solver of Ercsey-Ravasz and Toroczkai

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25458765](https://doi.org/10.5281/zenodo.25458765).

<!-- figure -->
![Sketch of a flow in a square in which a region of paths spirals into the centre.](figure.png)

*The square of spin values; corners are answers. Paths starting in the vermilion region turn into the centre and never reach a corner. Sketch.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Some researchers build computers that solve logic puzzles not step by step, but like a
physical system: each unknown is a dial between −1 and +1, and the dials slide smoothly,
like a ball rolling downhill, until they show a solution. A famous design of this kind,
by Ercsey-Ravasz and Toroczkai (2012), was said to find a solution from almost every
starting position.

Take the simplest puzzle where this can go wrong: three lights, and the rule "an odd
number of them is on". This paper proves that there are starting positions from which all
the dials slowly drift to the middle position 0, while internal weights grow without end.
The dials never point to a solution, so the machine never answers. This had been seen in
computer simulations by Pershin and Nguyen; here it is proved, with exact computer-checked
arithmetic.

These starting positions form a nonempty open set. That is enough to rule
out the claim that the solver succeeds from almost every starting position.
The size of the full trapping region remains unknown.

## Technical summary

The continuous-time SAT solver of Ercsey-Ravasz and Toroczkai evolves spins $`s\in[-1,1]^N`$ and positive clause weights $`a`$. It was stated in 2012 to find a solution of every satisfiable formula from almost all initial conditions, and Pershin and Nguyen observed numerically that on $`3`$-XORSAT instances all spins may tend to $`0`$. We prove this phenomenon. Our main result: for the four clauses of $`x_1\oplus x_2\oplus x_3=1`$ there are explicit open sets of initial data from which the spins tend to $`0`$ while the weights diverge, and the sign pattern of the spins is never a solution. In any system of such parity equations in which each variable occurs at least once, the spins tend to $`0`$ from a small explicit ball when $`a_m(0)=1`$ for every clause. For the connected $`16`$-clause formula encoding four equations on $`\{1,2,3,4\}`$, again with unit initial weights, there is a non-empty open set of initial spins from which the unique solution is never read. The last result follows from a general theorem whose hypotheses are checked in exact rational and interval arithmetic; we also certify four explicit boxes of initial data with spins up to $`0.6`$. For all four weight laws in use, a spectral condition gives return to the centre from an open set. The trap sets are small, and their measure is not determined.

## Contents

```
paper/   main.tex, main.pdf
code/    computer checks and certificates cited in the paper
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install numpy scipy sympy mpmath networkx python-flint`.

```bash
cd code && bash run_all.sh
```

File names cited in the paper are relative to `code/`.

## Cite

```bibtex
@misc{Mohamed2026AnalogSatTrap,
  author = {Sameh Mohamed},
  title  = {Rigorous traps for parity formulas in the analog SAT solver of Ercsey-Ravasz and Toroczkai},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25458765},
  url    = {https://github.com/Ruwad-io/papers/tree/main/analog-sat-trap}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
