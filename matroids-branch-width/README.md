# Tropical circuits for matroids: branch-width decides, but the exponent is quadratic

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25435978](https://doi.org/10.5281/zenodo.25435978).

<!-- figure -->
![The Fano plane: seven numbered points on six straight lines and a circle; three points not on one line are joined in gold.](figure.png)

*The Fano plane: seven points, seven lines (the circle is a line too). A basis is three points not on one line. In gold, the heaviest basis for these weights: total 17.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Imagine a pile of arrows in space and a value on each arrow. You want to keep the most
valuable arrows such that no kept arrow can be built from the others. This is a
*matroid* problem, and it contains the "best spanning tree" problem of road networks as a
special case.

The question is how many operations a simple calculator needs to solve it, when it can
only add, take maxima and multiply by positive constants. For road networks the answer
was known: tree-like networks are cheap, grid-like networks are expensive, and the cost
grows like 2 to the power of the "width" of the network. This paper shows that for
matroids built from arrows over a finite number system, the same picture holds (tree-like
is cheap, grids are expensive), but the price grows faster: like 2 to the power of the
*square* of the width. For a width of 30, that is the difference between about 2^30 and
about 2^(200 or more) operations.

Why it matters: it shows that the jump from road networks to general matroids really
costs more, and pins down by how much.

## Technical summary

For a matroid $`\mathcal{M}`$ let $`f_{\mathcal{M}}(w)`$ be the maximum weight of a basis. For graphs, tropical circuits computing the maximum spanning tree have size $`2^{\Theta(\operatorname{tw})}`$ up to a logarithmic factor in the exponent. We show that for matroids representable over a finite field the qualitative picture is the same but the quantitative one is not. A minor-closed class either has bounded branch-width, and then a dynamic program over subspaces gives tropical circuits of linear size, or it contains all grids and needs $`2^{\Omega(\sqrt m)}`$ additions, even with scalar gates. But the exponent in the branch-width is quadratic, not linear: the binary projective geometry of rank $`r`$, of branch-width at most $`r`$, needs $`2^{2r^2/9-O(r)}`$ additions without scalar gates, while $`2^{r^2/2+O(r)}`$ suffice. The lower bound rests on a new inequality for families of pairwise complementary subspaces, $`|\mathcal S| |\mathcal T|<(q/(q-1))^2q^{de+\min(d,e)}`$, which is tight up to the last factor.

## Contents

```
paper/   main.tex, main.pdf
lean/    Lean 4 project MatroidsBranchWidth: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Check the Lean proofs

Lean 4.37.0 and Mathlib v4.37.0 (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```bash
cd lean
lake exe cache get      # downloads the compiled Mathlib
lake build
bash check_axioms.sh    # every constant uses only propext, Classical.choice, Quot.sound
```

No `sorry` and no `axiom`. Results cited from other works are explicit hypotheses of the
Lean theorems. `lean/ETAT.md` lists the statements of the paper checked in Lean.

## Cite

```bibtex
@misc{Mohamed2026MatroidsBranchWidth,
  author = {Sameh Mohamed},
  title  = {Tropical circuits for matroids: branch-width decides, but the exponent is quadratic},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25435978},
  url    = {https://github.com/Ruwad-io/papers/tree/main/matroids-branch-width}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
