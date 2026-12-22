# Certified chaos in two relativistic systems: a Hořava–Lifshitz Mixmaster universe and a charged particle around a magnetised black hole

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25508676](https://doi.org/10.5281/zenodo.25508676).

<!-- figure -->
![Side view of a black hole as a dark disc on a night-blue ground, faint vertical lines of a magnetic field, and the tangled path of a charged particle swinging around it.](figure.png)

*The black hole (dark disc), the lines of the magnetic field (faint gold) and the path of a charged particle at the paper’s values (L = 10, E² = 31/50), seen slightly from above; the part behind the hole is fainter. Integrated numerically, for illustration.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Imagine recording the successive crossings of a surface. In the Mixmaster model, a
trajectory can follow a short loop of two crossings or a long loop of 28. Any prescribed
order of these choices occurs. Repeating a pattern gives a periodic trajectory. Counting
the patterns by the number of crossings gives a lower bound on topological entropy.

The second model describes a charged particle near a magnetised black hole. Here the
particle can either return at once to the same crossing point, or follow a loop of nine
upward crossings of the equatorial plane, in any order. This gives an entropy bound of
0.19321 per crossing, 2.5 times the earlier bound of this paper. The proof follows the radial
and polar motion. A periodic pattern in these variables can still precess in azimuth.

## Technical summary

We prove positive topological entropy at explicit parameter values in two relativistic models. For the Bianchi IX cosmology of Hořava–Lifshitz gravity at $`v=0`$, we fix $`N_1N_2N_3=c`$ with $`\Delta=3c^{2/3}\in\{1,3\}`$. Two loops of the symmetry-reduced return map take $`2`$ and $`28`$ returns. Their concatenations give an entropy lower bound of $`\log \rho`$ per return on a compact invariant set, where $`\rho>1`$ solves $`\rho^{-2}+\rho^{-28}=1`$. The flow has positive topological entropy and infinitely many periodic orbits. For a charged particle around a Schwarzschild black hole of mass $`1`$ in Wald's uniform magnetic field, we take $`qB/2=1`$, angular momentum $`L=10`$ and energy $`E^2=31/50`$. The reduced return map to the upward equatorial section has a fixed point and a loop of nine returns through it. Their concatenations give an entropy lower bound of $`\log\rho_9>0.19321`$ per return, where $`\rho_9>1`$ solves $`\rho^{-1}+\rho^{-9}=1`$; this is $`2.5`$ times the bound $`(\log2)/9`$ obtained from the ninth iterate alone. Both proofs use covering relations verified by interval integration with CAPD.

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

The supplied drivers use Python 3.10 or later. They require a C++17 compiler and CAPD 6
with a working `pkg-config` entry named `capd`. From the repository root, run

```bash
cd code/mixmaster
g++ -O2 -std=c++17 code/couvre.cpp -o couvre $(pkg-config --cflags --libs capd)
python3 code/verifier_chaine.py certificats/certif_c1 ./couvre
python3 code/verifier_chaine.py certificats/certif_delta1 ./couvre
cd ../black-hole
g++ -O2 -std=c++17 capd/wald_seg.cpp -o wald_seg $(pkg-config --cflags --libs capd)
python3 verif_chaine.py certificat/chaine_fp4.json ./wald_seg 20 c0
```

Check for `CHAINE PROUVEE` at the end of **each** Mixmaster run. That driver can report
a failed check with a zero exit status. The black-hole driver reports the ten relations
and the disjointness check. The archived results are in the two Mixmaster certificate
directories and in `code/black-hole/certificat/journal_o20_c0.json`.

Version 3 adds `code/bornes/` (Rust, exact arithmetic) for the root bound log ρ₉ > 0.19321, and
`code/replay-21dec/`, the logs of a replay of both CAPD proofs with the unchanged verifier sources.

```bash
cd code/bornes && cargo run --release --locked -- loops "1:1,9:9"
```

Expected output: `code/replay-21dec/bornes_bh.txt` (the two loops of lengths 1 and 9 of the proof of the black-hole theorem).

## Cite

```bibtex
@misc{Mohamed2026RelativisticChaos,
  author = {Sameh Mohamed},
  title  = {Certified chaos in two relativistic systems: a Hořava–Lifshitz Mixmaster universe and a charged particle around a magnetised black hole},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25508676},
  url    = {https://github.com/Ruwad-io/paper-relativistic-chaos}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
