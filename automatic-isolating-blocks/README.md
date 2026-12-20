# Isolating blocks by linear programming: a periodic orbit of the Lorenz system from four polynomial faces and three slices

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25458172](https://doi.org/10.5281/zenodo.25458172).

## In plain words

The Lorenz equations are a tiny weather model, famous for chaos: tiny changes grow fast.
Yet they also have motions that repeat exactly. To *prove* that such a repeating motion
exists, one builds a box around it whose walls the motion crosses in a controlled way, a
so-called isolating block. Building this box is usually the hard part: a 2004 proof used
3,200 slices.

This paper makes the walls computable. Each wall is found by solving a linear program, a
standard optimisation problem, and every inequality is then checked with exact fractions.
For the Lorenz model this gives a box made of only four curved walls and three slices,
which proves a repeating motion. The same tools prove a sharper bound for the van der Pol
oscillator, an old model of radio circuits and heartbeats: its swing never exceeds 2.0598,
for all parameter values between 1 and 10, close to the conjectured 2.0235.

Why it matters: computer-assisted proofs become smaller, easier to check and more
automatic.

## Technical summary

Conley index methods prove periodic orbits from a compact set, an *isolating block*, whose boundary the flow crosses in a controlled way; building the block is the hard part. We show that the faces of a block can be *computed*: each face is the unknown of one linear program, Bernstein coefficients turn the differential inequalities into finitely many linear constraints, and a Lefschetz criterion (index $`\pm1`$) turns a loop of such blocks into a periodic orbit. For the Lorenz system at $`(\sigma,\beta,r)=(10,8/3,18)`$ this gives a block bounded by four polynomial surfaces (degrees $`3,3,4,4`$; 110 coefficients) and cut by three planar slices, against 3 200 slices in the construction of Mrozek, Srzednicki and Wanner. Every inequality is checked in exact rational arithmetic, and the block contains a periodic orbit of saddle type. In the plane the same tools certify the van der Pol cycle and prove that its amplitude is at most $`2.0598`$ for every $`\mu\in[1,10]`$, closer to Odani's conjectured $`2.0235`$ than the best published proved bound.

## Contents

```
paper/   main.tex, main.pdf, figs/
code/    computer checks and certificates cited in the paper
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install numpy scipy`.

The Lorenz proof is in `code/blocs/lorenz-preuve-s10/` (about ten minutes on four cores) and the van der Pol
amplitude in `code/blocs/vdp-amplitude/`; each folder's `README.md` gives the order of the runs.
Appendix A of the paper lists every certificate file.

File names cited in the paper are relative to `code/`.

## Use of AI

The author used generative AI tools in the preparation of this work, including for proofs
and code, and takes full responsibility for its content.

## Cite

```bibtex
@misc{Mohamed2026AutomaticIsolatingBlocks,
  author = {Sameh Mohamed},
  title  = {Isolating blocks by linear programming: a periodic orbit of the Lorenz system from four polynomial faces and three slices},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25458172},
  url    = {https://github.com/Ruwad-io/paper-automatic-isolating-blocks}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
