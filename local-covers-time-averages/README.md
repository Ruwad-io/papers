# The optimal exponent of uniform local covers and finite certificates for time averages

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper. arXiv: *to be added*. DOI: [10.5281/zenodo.25507064](https://doi.org/10.5281/zenodo.25507064).

<!-- figure -->
![Sketch: a small disc, its image stretched into a curved ribbon, and the ribbon covered by small gold circles.](figure.png)

*A small ball (top left) and its image after one step of stretching, covered by 82 small gold balls. Stronger stretching needs more balls; the paper gives the best possible rate. Sketch.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

Imagine you watch a drop of ink in a stirred liquid. After one stir, a tiny ball of ink becomes a long
thin ribbon. How many smaller balls do you need to cover that ribbon? The smaller you want the new balls,
the more of them you need. This paper computes the best possible cost of this game, per unit of shrinking, from how fast
the stirring stretches small volumes in each number of directions. It works even in infinite
dimension, as for the equations of physics.

With such a cover in hand, the paper builds one finite graph whose cycles bound the long-time average
of any measured quantity from below, and from a cycle it rebuilds a true periodic motion of a slightly
changed system. As an example it treats the Allen–Cahn equation (a model of two mixing phases, like
oil and water) on a circle: one graph serves the equation and all its large enough approximations, and
the optimal local cost is exactly five when there is no forcing.

Why it matters: computers can only check finitely many things. This shows how many checks a
"finite certificate" for a long-time average must contain, and when a small graph is enough.

## Technical summary

How many smaller balls are needed to follow the image of every sufficiently small ball under a fixed iterate? On a bounded closed convex subset of a Hilbert space we express the optimal logarithmic cost per unit of radius reduction in terms of maximal exterior volume growth. The derivative may be noncompact. Given a finite initial cover after a transient, each exponent $`s`$ above this optimum yields a common graph with $`O(h^{-s})`$ vertices at resolution $`h`$. A minimum cycle mean gives a lower bound for perturbed trajectories and a periodic witness for a nearby autonomous map. We construct a common graph for a periodic Allen–Cahn equation and all sufficiently high Fourier truncations. The optimal local exponent is five for zero forcing. An infinite-dimensional polynomial example separates local covering cost, eventual state coverage and the number of observable samples needed for exact stationary minima.

## Contents

```
paper/   main.tex, main.pdf
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Cite

```bibtex
@misc{Mohamed2026LocalCoversTimeAverages,
  author = {Sameh Mohamed},
  title  = {The optimal exponent of uniform local covers and finite certificates for time averages},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25507064},
  url    = {https://github.com/Ruwad-io/papers/tree/main/local-covers-time-averages}
}
```

## Licence

Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
