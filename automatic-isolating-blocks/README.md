# Isolating blocks by linear programming: a periodic orbit of the Lorenz system from four polynomial faces and three slices

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25508167](https://doi.org/10.5281/zenodo.25508167).

<!-- figure -->
![Side view of the Lorenz system: a gold band around a closed loop, three short vermilion cuts across it, a star at the resting point the loop winds around, and thin paths started near the loop that drift away.](figure.png)

*Lorenz system at r = 18, side view (x across, height z up). Gold band: the block around the loop; vermilion: the three cuts; star: the resting point the loop winds around; thin lines: paths started near the loop, which drift away. The loop itself is computed numerically, for illustration.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

A numerical simulation suggests a repeating motion in the Lorenz equations at a parameter
value of 18. How can we prove that a motion really repeats? We build a tube with four curved
walls and three planar slices. Each wall comes from a linear program. Exact arithmetic checks
how trajectories cross the walls, using a mesh of 15,000 tetrahedra.

The proof guarantees that at least one orbit winds once around the tube and closes. Two
tubes that move with the parameter extend this to every value between 17.5 and 19.5.
Whether this orbit is unique or has the stability properties suggested by the simulation
remains open for this certificate. For the van der Pol oscillator the method also bounds
the amplitude by 2.0598 when the parameter ranges from 1 to 10. This is a test of the method:
a preprint of December 2026 by Yan announces the sharper bound 2.0235 for all positive values.

## Technical summary

An *isolating block* is a compact set whose boundary the flow crosses in a controlled way. We compute its faces by solving one linear program per face. Bernstein coefficients turn differential inequalities into finitely many linear constraints, and a Lefschetz criterion forces a periodic orbit in a loop of isolating segments. For the Lorenz system at $`(\sigma,\beta,r)=(10,8/3,18)`$ this gives a block bounded by four polynomial surfaces (degrees $`3,3,4,4`$ with 110 coefficients) and cut by three planar slices. In the block of Mrozek, Srzednicki and Wanner, which proves more (symbolic dynamics), each tube is also cut along three slices, but its faces are assembled from $`3 200`$ slabs. Exact rational checks and a Lefschetz number of $`-1`$ prove the existence of a periodic orbit winding once around the block. Two blocks that move with the parameter, each with faces affine in $`r`$ and checked with Bernstein coefficients in $`r`$, extend the conclusion to every $`r\in[17.5,19.5]`$. Uniqueness and Floquet multipliers remain uncertified. As a planar test, the same tools bound the amplitude of the van der Pol cycle by $`2.0598`$ for $`\mu\in[1,10]`$; a recent preprint of Yan announces the sharper bound $`2.0235`$ for all $`\mu>0`$.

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

Version 3: the moving-tube checkers of `code/continuation-conley/` load pinned integer data
(`code/tube-review/pinned/`, SHA-256 checked) and run no floating-point integration; the paths to
`code/blocs/lorenz-preuve-s10/` are corrected. Replay one centre with `bash code/tube-review/run.sh 18` (or `19`),
about 25 minutes each; see `code/tube-review/README.md`.

## Cite

```bibtex
@misc{Mohamed2026AutomaticIsolatingBlocks,
  author = {Sameh Mohamed},
  title  = {Isolating blocks by linear programming: a periodic orbit of the Lorenz system from four polynomial faces and three slices},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25508167},
  url    = {https://github.com/Ruwad-io/paper-automatic-isolating-blocks}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
