# Two players need not take turns: certified cycles of learning in games

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25458190](https://doi.org/10.5281/zenodo.25458190).

## In plain words

Two children play rock–paper–scissors many times, and each one keeps switching to what
would have beaten the other's last move. Play then goes round in circles. Researchers
(Biggar and Papadimitriou) conjectured that, in games with two players, such stable cycles
always alternate: I change, then you change, then I change.

This paper gives a counterexample: a small game with 3 moves per player in which a stable
cycle of length seven has one player changing twice in a row. Each time round, the play
slows down by a factor of about 21.5. The proof is an exact certificate checked by
computer. The paper also settles cycles of a game mixing competition and cooperation, seen
before only in simulations, and proves that a classic learning rule of Sato, Akiyama and
Farmer is truly chaotic in rock–paper–scissors: it has repeating patterns of every length
from 9 on.

Why it matters: learning programs that play against each other, in markets or in AI
training, may never settle down. The paper proves what their cycles can look like.

## Technical summary

When players learn by best response or by the replicator dynamics, play often settles into a cycle of pure profiles. Biggar and Papadimitriou characterised the stable cycles through a Poincaré matrix and conjectured that, in two-player games, every stable cycle alternates between the players. We exhibit a $`3\times3`$ game with integer payoffs in which a cycle of length seven, where the column player deviates twice in a row, is stable; play slows down by a factor $`\lambda\approx21.51`$ per tour, the largest root of $`4\lambda^3-85\lambda^2-22\lambda-4`$. The proof is an exact certificate: a rational cone that one tour of the dynamics maps strictly into itself. The same certificates settle the zero-sum/coordination triangle of Nagarajan, Mohamed and Piliouras, whose cycles were observed only in simulation: in the invariant plane of the symmetric game, every orbit is drawn to a heteroclinic cycle on the boundary when the coordination weight satisfies $`0<k\le1`$, and to a pure equilibrium when $`k>1`$; generic perturbations carry stable six-cycles of the boundary. Finally, we prove that the learning dynamics of Sato, Akiyama and Farmer, the founding example of chaos in learning a two-person game, has a topological horseshoe: for the zero-sum rock–paper–scissors game with tie payoff $`\frac12`$, the first-return map on an energy level is semi-conjugate on a compact invariant set to a subshift of finite type, with topological entropy at least $`0.193`$ and periodic orbits of every period $`n\ge9`$. This is a computer-assisted proof by covering relations along a homoclinic orbit.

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

## Use of AI

The author used generative AI tools in the preparation of this work, including for proofs
and code, and takes full responsibility for its content.

## Cite

```bibtex
@misc{Mohamed2026LearningCycles,
  author = {Sameh Mohamed},
  title  = {Two players need not take turns: certified cycles of learning in games},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25458190},
  url    = {https://github.com/Ruwad-io/paper-learning-cycles}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
