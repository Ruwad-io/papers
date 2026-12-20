# Certified chaos in two relativistic systems: a Hořava–Lifshitz Mixmaster universe and a charged particle around a magnetised black hole

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25459508](https://doi.org/10.5281/zenodo.25459508).

## In plain words

Imagine recording the successive crossings of a surface. In the Mixmaster model, a
trajectory can follow a short loop of two crossings or a long loop of 28. Any prescribed
order of these choices occurs. Repeating a pattern gives a periodic trajectory. Counting
the patterns by the number of crossings gives a lower bound on topological entropy.

The second model describes a charged particle near a magnetised black hole. Here each
choice takes nine upward crossings of the equatorial plane. The proof follows the radial
and polar motion. A periodic pattern in these variables can still precess in azimuth.

## Technical summary

For Hořava–Lifshitz Bianchi IX at $`v=0`$, fix $`N_1N_2N_3=c`$ with
$`\Delta=3c^{2/3}\in\{1,3\}`$. The symmetry-reduced return map $`P`$ has two
loops based at the same set. Taking all intermediate iterates on both loops gives a compact
invariant set $`\widehat\Lambda`$. On it,

```math
h_{\mathrm{top}}(P|_{\widehat\Lambda}) \ge \log\rho \approx 0.07183,
\qquad \rho^{-2}+\rho^{-28}=1,\quad \rho>1.
```

The flow has positive topological entropy and infinitely many periodic orbits.
For the charged particle around a Schwarzschild black hole of mass 1 in Wald's field,
take $`qB/2=1`$, $`L=10`$ and $`E^2=31/50`$. The reduced equatorial return map has
a fixed point and its ninth iterate has the full two-shift as a factor on a compact
invariant set. The entropy per return is at least $`(\log 2)/9`$ on the union of its
first nine levels.

Both proofs use covering relations checked with CAPD interval arithmetic. The numerical
homoclinic candidates guide the placement of the sets. The verified coverings suffice
for the entropy bounds and leave the measure of the chaotic regions open.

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

## Cite

```bibtex
@misc{Mohamed2026RelativisticChaos,
  author = {Sameh Mohamed},
  title  = {Certified chaos in two relativistic systems: a Hořava–Lifshitz Mixmaster universe and a charged particle around a magnetised black hole},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25459508},
  url    = {https://github.com/Ruwad-io/paper-relativistic-chaos}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
