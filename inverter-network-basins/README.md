# Explicit basins of attraction for lossy networks of grid-forming inverters

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean proofs. arXiv: *to be added*. DOI: [10.5281/zenodo.25577968](https://doi.org/10.5281/zenodo.25577968).

<!-- figure -->
![A network of 39 dots and ten stars, each with a needle. Pale needles point in many directions, dark needles all point up. Below, a curve falls from 96 degrees to almost zero.](figure.png)

*A standard test network: 39 buses (dots) and ten inverters (stars). Pale needles: a random start. Dark needles: 2 seconds later, all nearly in step. The curve is the widest gap between needles, corrected by the speeds of the inverters. It starts at 96° and only goes down. Computed with the paper’s model with fixed voltages.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

When a solar or wind plant feeds the grid, a power converter, called an inverter, decides at every instant how fast its voltage
turns. A grid made of many inverters works only if they all turn together. After a short circuit they drift apart for a moment.
Will they fall back into step?

This paper proves that they do, as long as they have not drifted too far, and it says how far is too far. The key is a single
number: the gap between the most advanced and the most delayed inverter, corrected by their speeds. The paper shows that this
gap can only shrink. For example, if the largest angle across a line is 30 degrees, every start with a gap below 120 degrees
returns to step, whether the network has ten nodes or ten thousand. Each inverter can check alone the only other condition.

The result is checked on standard test networks, the largest with 13,634 nodes and 4,092 inverters. When the inverters also
limit their current, as real ones do, the safe gap is smaller, and small matrix tests certify it case by case.

Why it matters: grids with little rotating machinery need guarantees, not only simulations. The model is simplified, and it has
not been compared with measurements or with detailed electrical simulations.

## Technical summary

After a fault, does a power grid run by inverters return to a common frequency? We give proofs, with explicit regions, for networks of droop-controlled grid-forming inverters on lossy lines of arbitrary topology. With fixed voltage magnitudes, a synchronous state whose coupling angles are at most $`\alpha<\pi/2`$ attracts every state whose angle spread, in suitable coordinates, is less than $`\pi-2\alpha`$. The only other hypothesis can be checked by each inverter alone, and the radius does not depend on the size of the network. The proof is a maximum principle: the deviation from the synchronous solution obeys a cooperative linear system. We extend the result to voltage dynamics, to fault clearing times, and to circular current limiters that act after the fault while bus voltages are free; this last case is reduced to small matrix inequalities. Certificates checked in exact, ball or error-bounded arithmetic cover twenty standard networks with fixed voltages, up to $`13 634`$ buses and $`4 092`$ inverters, networks of up to $`780`$ states with voltage dynamics, and $`248`$ cases of up to $`54`$ inverters with current limiters and free voltages, where the certified spread goes from $`110^\circ`$ on small networks down to $`10^\circ`$ on the largest.

## Contents

```
paper/   main.tex, main.pdf, fig1.pdf
code/    certificates, independent checkers and simulations (Python)
lean/    Lean 4 project, library InverterBasin
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.11 or later with numpy, scipy, matplotlib and python-flint. The network data are downloaded from PyPI (package `matpower`).
`lmi_check.py` needs an 80-bit or 128-bit long double, for example x86-64 Linux; it stops on other machines.

```bash
bash code/run_all.sh quick   # small networks and the stored certificates, a few minutes
bash code/run_all.sh         # everything, several hours on four cores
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

## Cite

```bibtex
@misc{Mohamed2026InverterBasin,
  author = {Sameh Mohamed},
  title  = {Explicit basins of attraction for lossy networks of grid-forming inverters},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25577968},
  url    = {https://github.com/Ruwad-io/papers/tree/main/inverter-network-basins}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
