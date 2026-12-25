# Safety of one softmax attention layer: decidable with one head, undecidable with two

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean proofs. arXiv: *to be added*. DOI: [10.5281/zenodo.25586195](https://doi.org/10.5281/zenodo.25586195).

<!-- figure -->
![A square grid. Across, the number of letters a; up, the number of letters b. Two pale regions, proved correct, are separated by a thin band around the diagonal with red squares. A star marks the first red square.](figure.png)

*Does a text contain more a than b? A small trained transformer answers. Each square is one mix of letters, here with 5 neutral letters c. Red: a wrong answer (42 squares). Pale: proved correct. White: not covered by the proof. The star marks its shortest error: 24 a, 23 b and 5 c.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

A transformer reads texts of any length but is only tested on some. We ask whether a property of its output can be checked for
all texts at once. With one attention layer and one head, yes: we give an algorithm, which needs the transcendence of e. With two
heads, no algorithm can exist, and with eleven heads even the existence of one accepted text is undecidable. Margins help only
partly: a margin above an explicit Lipschitz bound restores decidability, smaller margins do not. We apply the method to a small
trained transformer and find its shortest error.

## Technical summary

We study transformers with one softmax attention layer, no positional encoding and rational parameters, read at an end marker on texts of unbounded length, and call such a transformer *safe* if its output is positive on every text. With one attention head, safety and the existence of an accepted text are decidable, which answers, for transformers without positional encoding or layer normalization, a question left open by Sälzer, Köcher, Kozachinskiy, Zetzsche and Lin (ICLR 2026). The algorithm is unconditional, using the transcendence of $`e`$ and an effective Kronecker argument over $`\mathbb{Q}(e^{1/\varrho})`$, and the problem is NP-complete for scores in unary. With two heads safety is undecidable, by an encoding verified in Lean 4, and with eleven heads acceptance is undecidable; acceptance with two or three heads remains open. A fixed margin restores decidability for every number of heads, and a margin $`\varepsilon/N`$ does so when $`\varepsilon`$ exceeds an explicit Lipschitz bound. Smaller margins do not: safety stays undecidable under every margin $`\varepsilon/N^{1+\delta}`$ with eleven heads, and acceptance with twelve. As an application, we certify a small trained transformer at every text length, also under floating-point rounding, and find its shortest error.

## Contents

```
paper/   main.tex, main.pdf, figure1.pdf
code/    algorithm, certificates, checks and their outputs (Python)
lean/    Lean 4 project, library OneLayerAttention
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3 with numpy, scipy, mpmath, python-flint (0.9) and matplotlib.

```bash
pip install numpy scipy mpmath python-flint matplotlib
sh code/run_all.sh    # about one minute; rewrites the *_output.txt files and the figure
```

The stored outputs in `code/` are those cited in the paper. The script ends with `ALL CHECKS PASSED`. The files `certificate.json` and `float_certificate.json`
can differ with the SciPy version; the printed results were the same in the two environments we tried.

## Check the Lean proofs

Lean 4.37.0 and Mathlib v4.37.0 (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```bash
cd lean
lake exe cache get      # downloads the compiled Mathlib
lake build
bash check_axioms.sh    # every constant uses only propext, Classical.choice, Quot.sound
```

No `sorry` and no `axiom`. `lean/README.md` lists what is checked in Lean and what is not; `lean/BUILD.log` is a build transcript.
The Lean proof covers the two-head encoding (Theorem 1.2) and the product gadget of Theorem 1.4, not the whole paper.

## Cite

```bibtex
@misc{Mohamed2026OneLayerAttention,
  author = {Sameh Mohamed},
  title  = {Safety of one softmax attention layer: decidable with one head, undecidable with two},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25586195},
  url    = {https://github.com/Ruwad-io/papers/tree/main/one-layer-attention-safety}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
