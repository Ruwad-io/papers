# Dimension and entropy in flow time for horseshoes of the Lorenz flow

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25506573](https://doi.org/10.5281/zenodo.25506573).

<!-- figure -->
![The Lorenz butterfly on a night-blue ground: a path that winds around two eyes, switching sides irregularly.](figure.png)

*The Lorenz system at r = 28, side view (x across, height z up). The path winds around two eyes and switches sides in an order that cannot be predicted. Integrated numerically, for illustration; the proof uses one rigorously checked region of this picture.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

The Lorenz equations, a simple model of convection in the air, are the classic example of chaos: the
"butterfly" attractor. This paper proves two numbers about the standard Lorenz system (parameter
r = 28), using one computer-checked "horseshoe", a region that the flow stretches and folds onto
itself twice.

First, an explicit piece of the attractor has positive size in a dimension slightly above 2, so
the attractor is thicker than a surface (dimension above 2 + 10/269, about 2.037; two public
AI-generated solutions of December 2026 give larger numbers, 2.0565 and 2.0605). Second, the flow is chaotic in
real time: its topological entropy is above 0.57696 per unit of time. Roughly, the number of
distinguishable behaviours over a time t grows at least like e^(0.57696 t). Earlier rigorous bounds
were per return to a section, not per unit of time. A second example, at r = 18 where chaos is only
transient, gives entropy above 0.296197 per unit of time.

Why it matters: these are guaranteed lower bounds, not estimates from simulations. Numerical
estimates (Galias and Tucker) suggest a value near 0.9; the bound proved here is a rigorous floor.

## Technical summary

For the classical Lorenz equations we draw two quantitative conclusions from one computer-assisted horseshoe with two induced return branches. A localized subset of the global attractor has positive Hausdorff measure in dimension $`2+s`$, where $`(976/10^9)^s+(23/10^{12})^s=1`$ and $`s>10/269`$. The bi-infinite itineraries of the same horseshoe sweep out a compact invariant set whose flow has topological entropy greater than $`0.57696`$ per unit of time. The entropy bound uses the flight-time enclosures of the same horseshoe, an Abramov-type argument for special flows, and a single exact integer inequality. The dimension bound persists under small $`C^1`$ perturbations of the field, even when they break the Lorenz symmetry. The resulting bound $`2+10/269`$ for the global attractor is weaker than bounds announced in December 2026, but it is attained on an explicit localized subset. As a consequence, membership in the global attractor is not semidecidable in the real field machine model. A second example, at $`r=18`$ in the regime of transient chaos, applies the same flow-clock principle to a graph of 85 polynomial tubes and gives entropy greater than $`0.296197`$ per unit time.

## Contents

```
paper/   main.tex, main.pdf
code/    CAPD horseshoe verifier (r = 28), exact entropy inequality (Rust), tube graph and pressure test (r = 18)
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

**r = 28, horseshoe.** `code/r28-horseshoe/horseshoe3.cpp` uses the CAPD library 6.1
(https://github.com/CAPDGroup/CAPD), built for x86-64. About 20 minutes on four cores.

```bash
cd code/r28-horseshoe
clang++ -O2 -std=c++17 horseshoe3.cpp -o horse $(capd-config --cflags --libs)
./horse params-dyadiques.txt 6 4 > actual.txt && cmp expected.txt actual.txt
```

**r = 28, entropy inequality of Theorem 3.** A dependency-free Rust program in exact rational arithmetic:

```bash
cd code/r28-entropy && cargo run --release --locked > /tmp/out.txt && diff expected.txt /tmp/out.txt
```

**r = 18 (Section 6).** The tube checks use the open-source library dynacert
(https://github.com/Ruwad-io/dynacert, commit `59c6add`); `code/r18-tubes/tubes.json.gz` is the graph of 85 tubes.
The integer pressure test can also be redone by hand from Table 2 of the paper.

```bash
sh code/r18-tubes/run.sh
```

## Cite

```bibtex
@misc{Mohamed2026LorenzDimensionEntropy,
  author = {Sameh Mohamed},
  title  = {Dimension and entropy in flow time for horseshoes of the Lorenz flow},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25506573},
  url    = {https://github.com/Ruwad-io/papers/tree/main/lorenz-dimension-entropy}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
