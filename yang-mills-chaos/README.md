# A lower bound for topological entropy in classical homogeneous SU(2) Yang–Mills mechanics

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25508212](https://doi.org/10.5281/zenodo.25508212).

<!-- figure -->
![A cross-shaped valley bounded by four gold curves, and the long path of a ball that bounces in the centre and dives into the arms.](figure.png)

*The valley x²y² seen from above, at one energy: the ball cannot cross the gold walls. It bounces in the centre and dives deep into the four arms, in an order that cannot be predicted. Integrated numerically, for illustration.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Yang–Mills theory describes the forces that hold atomic nuclei together. Its simplest classical
version, where the fields do not depend on position, reduces to a ball moving in a plane under the
potential x²y², a surface shaped like a cross-shaped valley. Long known to be chaotic in numerical
experiments, this motion is here proved chaotic with a guaranteed bound.

The paper shows that, at every energy E and coupling g, the motion contains a chaotic set whose
topological entropy is at least 0.060185 × (2g²E)^(1/4) per unit of time. For example, with
2g²E = 1 the number of distinguishable motions over a time t grows at least like e^(0.06 t). Nine
"covering relations" between boxes in a section of the motion are checked by two independent
programs (the CAPD library and the dynacert verifier). The bound also holds if one only records the
electric energy in one direction, and one noisy measurement per return is enough to recover the
whole sequence of symbols.

Why it matters: it turns a long-standing numerical observation into a theorem with an explicit
constant, 2.49 times larger than our first computation of this kind.

## Technical summary

For each positive energy $`E`$ and coupling $`g\ne0`$, the homogeneous classical SU(2) equations in temporal gauge admit a compact invariant set on the Gauss constraint surface with topological entropy at least $`0.060185 (2g^2E)^{1/4}`$. We certify nine covering relations for the planar quartic oscillator at one energy, around a homoclinic excursion and its time reversal. A symmetry preserving the oriented section doubles both. The resulting symbolic factor has entropy $`\log\rho\approx0.5587`$ per return, where $`\rho>1`$ solves $`\rho^4=\rho^3+4`$. Box-wise interval bounds on the first-return times and a pressure equation convert this into a bound per unit of physical time. Two independent implementations, the CAPD library and the dynacert verifier, certify all nine relations. The same bound holds on the quotient by global colour rotations and for the time record of the electric energy in one fixed spatial direction. A finite window of sufficiently frequent exact samples identifies the reduced state. Given the oriented return times, one noisy electric measurement per return recovers the entire symbolic itinerary with explicit error bounds.

## Contents

```
paper/   main.tex, main.pdf
code/    dynacert inputs and reports, the independent CAPD verifier, the exact bounds and the electric-field module
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Two independent programs certify the nine covering relations.

**dynacert** (open-source, https://github.com/Ruwad-io/dynacert, commit `37947cc`), plus the exact bound and
electric-field checks (Rust):

```bash
git clone https://github.com/Ruwad-io/dynacert.git && (cd dynacert && git checkout 37947cc && cargo build --locked --release -p dynacert --bin dynacert-call)
export PATH="$PWD/dynacert/target/release:$PATH"
bash code/run_all.sh
```

**CAPD** (C++, https://github.com/CAPDGroup/CAPD, version 6.1, x86-64 build with filib):

```bash
cd code/capd
CAPD_PREFIX=/path/to/capd bash build.sh
bash run_all.sh    # one log per source box; each ends with VERDICT PROVED (archived: box*.log)
```

The time bounds of Table 1, and hence the constant 0.060185, come from the CAPD run.
`code/run_all.sh` recomputes them exactly and compares with `code/bornes.txt`.

## Cite

```bibtex
@misc{Mohamed2026YangMillsChaos,
  author = {Sameh Mohamed},
  title  = {A lower bound for topological entropy in classical homogeneous SU(2) Yang–Mills mechanics},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25508212},
  url    = {https://github.com/Ruwad-io/papers/tree/main/yang-mills-chaos}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
