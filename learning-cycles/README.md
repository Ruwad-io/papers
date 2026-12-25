# Two players need not take turns: certified cycles of learning in games

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25458189](https://doi.org/10.5281/zenodo.25458189).

<!-- figure -->
![A three-by-three board of move pairs; a seven-step loop joins seven squares, with two consecutive steps by the same player drawn in gold.](figure.png)

*Vermilion steps: player one changes row. Blue steps: player two changes column. In gold, player two moves twice in a row. Each tour takes about 21.5 times longer than the last (slowed down here).* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

In a two-player game, can one player switch strategies twice in a row during a stable cycle?
In this three-by-three game the answer is yes. After seven switches the same sequence begins
again, with the time between corresponding switches growing by a factor of about 21.5 per tour.

A second example involves three players who both compete and cooperate. On a square of
symmetric starting positions, sufficiently strong coordination gives two pure outcomes that
attract open sets. Some starting positions still lead to mixed outcomes. A third example
proves chaos for a particular rock–paper–scissors learning rule, on a specified energy level.

## Technical summary

When players learn by best response or by the replicator dynamics, play often settles into a cycle of pure profiles. Biggar and Papadimitriou characterised the stable cycles through a Poincaré matrix and conjectured that, in two-player games, every stable cycle alternates between the players. We exhibit a $`3\times3`$ game with integer payoffs with a stable seven-cycle in which the column player deviates twice in a row. The limiting ratio of successive tour durations is $`\lambda\approx21.51`$, the largest root of $`4\lambda^3-85\lambda^2-22\lambda-4`$. The proof is an exact certificate based on a rational cone that one tour of the dynamics maps strictly into itself. We also analyse the zero-sum/coordination triangle of Nagarajan, Mohamed and Piliouras. On the invariant square of the symmetric game, every interior replicator orbit except the equilibrium approaches the heteroclinic boundary cycle for $`0<k\le1`$. For $`k>1`$ two pure equilibria each attract an open set, while some interior orbits approach mixed boundary equilibria. We certify stable six-cycles for explicit perturbations and nearby parameters. Finally, we prove that the learning dynamics of Sato, Akiyama and Farmer has a topological horseshoe. For zero-sum rock–paper–scissors with tie payoffs $`\frac12`$ and $`-\frac12`$, the first-return map on an energy level is semi-conjugate on a compact invariant set to a subshift of finite type. Covering relations give a lower bound of $`0.193`$ on the topological entropy of this return map and periodic orbits of every minimal period $`n\ge9`$.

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

Python 3.10 or later, with `pip install sympy mpmath`.

```bash
cd code && bash run_all.sh
```

The horseshoe of Section 6 is checked with the CAPD library (C++, https://github.com/CAPDGroup/CAPD):
`code/certificates/saf/` holds the verifier `couvre_saf.cpp`, its driver `lancer_verif.py` and the outputs.
The paper gives the build command.

File names cited in the paper are relative to `code/`.

## Cite

```bibtex
@misc{Mohamed2026LearningCycles,
  author = {Sameh Mohamed},
  title  = {Two players need not take turns: certified cycles of learning in games},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25458189},
  url    = {https://github.com/Ruwad-io/papers/tree/main/learning-cycles}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
