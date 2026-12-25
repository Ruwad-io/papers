# Limit cycles in the whole plane near a line of quadratic double centers

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper and computer checks. arXiv: *to be added*. DOI: [10.5281/zenodo.25534570](https://doi.org/10.5281/zenodo.25534570).

<!-- figure -->
![Closed loops around two centres, one above and one below a horizontal line, inside a disc that shows the whole plane. Four loops in vermilion and blue survive a small change: three around the lower centre and a large one above that hugs the line and the edge.](figure.png)

*The whole plane squeezed into a disc, for P = 1.8. The black line is the invariant line y = 0; around the centre above it and the centre below it, every orbit is closed. After one small quadratic change, four limit cycles remain: three around the lower centre (vermilion) and a very large one above (blue), close to the boundary loop made of the line and the edge of the disc. The paper proves that four is the most for P ≥ 3/2. Integrated numerically, for illustration: the cycles are drawn at the positions computed by code/four_cycles.py.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Think of a marble rolling in a landscape where it can circle around two hollows. A limit cycle is a
loop the marble keeps following. In 1900 Hilbert asked how many such loops the simplest equations of
motion can have, and even the first case, quadratic equations, is still open.

This paper studies a family of very symmetric quadratic systems in which every path around both hollows
is a closed loop. Change the equations a little, in any way: almost all the loops break, and only a few
remain. The paper finds the largest possible number, counted in the whole plane: three for the first part of the
family, and four from a precise point on. The count includes loops that grow without limit as the
change gets smaller. It also says exactly when two loops of chosen sizes around one hollow can appear together with a very large loop around the other.

Why it matters: earlier results counted the loops near each hollow or far away separately. Here
everything is counted at once. The result is local: it concerns small changes of these systems only. One
inequality in the proof is checked by a computer with guaranteed error bounds.

## Technical summary

The quadratic fields with two centers that are both reversible and of Lotka–Volterra type form, up to symmetry, a one-parameter family $`X_P`$, $`0<P<2`$. For each of them we determine the largest number of limit cycles that a small quadratic perturbation can have in the whole plane, without restriction on the twelve coefficients and counting multiplicity. It is three for $`P<3/2`$ and four for $`P\ge3/2`$. The count covers at once the cycles near the two centers, the cycles of finite size and the cycles that escape to a hemicycle at infinity. If escaping cycles are excluded, the number is two for $`P\le1`$, three for $`1<P<3/2`$ and four for $`P\ge3/2`$. Hence for $`P\le1`$ a triple always contains an escaping cycle, and a quadruple never does. At the isochronous point $`P=1`$, which is the complex Riccati equation $`\dot z=i(z^2-1)/2`$, we also solve the inverse problem. Two cycles of any sizes bounded away from the equilibrium in one nest and a large cycle in the other can be prescribed if and only if the large one escapes fast enough, with an explicit threshold. We extend this law to every $`P`$ and to all quadratic perturbations: the threshold is then a power law whose exponent changes at $`P=1`$. The proof uses the asymptotic expansions of Marin and Villadelprat at the hemicycles, a total positivity argument for the two period annuli, and one inequality for an explicit function of two variables, which is verified by interval arithmetic.

## Contents

```
paper/   main.tex, main.pdf
code/    interval certificates for Section 7 (Python, python-flint) and numerical illustrations
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

The inequality of Section 7 is proved with ball arithmetic. Python 3.10 or later with `python-flint`.

```bash
sh code/run_all.sh    # both certificates, compared with the stored outputs, about 7 minutes on 4 cores
```

`code/prescribed.py`, `coefficients.py`, `random_scan.py`, `four_cycles.py` (`numpy`, `scipy`) and
`prescription_family.py` (also `numba`) are the
non-rigorous illustrations of Section 15. They are not part of any proof.

## Cite

```bibtex
@misc{Mohamed2026QuadraticDoubleCenters,
  author = {Sameh Mohamed},
  title  = {Limit cycles in the whole plane near a line of quadratic double centers},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25534570},
  url    = {https://github.com/Ruwad-io/papers/tree/main/quadratic-double-centers}
}
```

## Licence

Code: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
