# Isolating blocks by linear programming: a periodic orbit of the Lorenz system from four polynomial faces and three slices

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25459461](https://doi.org/10.5281/zenodo.25459461).

## In plain words

A numerical simulation suggests a repeating motion in the Lorenz equations at a parameter
value of 18. How can we prove that a motion really repeats? We build a tube with four curved
walls and three planar slices. Each wall comes from a linear program. Exact arithmetic checks
how trajectories cross the walls, using a mesh of 15,000 tetrahedra.

The proof guarantees that at least one orbit winds once around the tube and closes.
Whether this orbit is unique or has the stability properties suggested by the simulation
remains open for this certificate. For the van der Pol oscillator the method also bounds
the amplitude by 2.0598 when the parameter ranges from 1 to 10.

## Technical summary

An *isolating block* is a compact set whose boundary the flow crosses in a controlled way. We compute its faces by solving one linear program per face. Bernstein coefficients turn differential inequalities into finitely many linear constraints, and a Lefschetz criterion forces a periodic orbit in a loop of isolating segments. For the Lorenz system at $`(\sigma,\beta,r)=(10,8/3,18)`$ this gives a block bounded by four polynomial surfaces (degrees $`3,3,4,4`$ with 110 coefficients) and cut by three planar slices, against 3,200 slices in the construction of Mrozek, Srzednicki and Wanner. Exact rational checks and a Lefschetz number of $`-1`$ prove the existence of a periodic orbit winding once around the block. Its uniqueness and Floquet multipliers remain uncertified. In the plane the same tools prove that the van der Pol cycle has amplitude at most $`2.0598`$ for every $`\mu\in[1,10]`$.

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

## Cite

```bibtex
@misc{Mohamed2026AutomaticIsolatingBlocks,
  author = {Sameh Mohamed},
  title  = {Isolating blocks by linear programming: a periodic orbit of the Lorenz system from four polynomial faces and three slices},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25459461},
  url    = {https://github.com/Ruwad-io/paper-automatic-isolating-blocks}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
