# An effective Bautin theorem: an explicit radius for the local cyclicity of quadratic foci

**Sameh Mohamed** — Ruwad, Paris, France — abonur@ruwad.io

Paper, computer checks and Lean 4 formalisation. arXiv: *to be added*. DOI: [10.5281/zenodo.25458755](https://doi.org/10.5281/zenodo.25458755).

<!-- figure -->
![Sketch of a spiralling flow with three closed loops drawn in gold around a central point.](figure.png)

*Around a spinning point, paths spiral between three closed loops (gold and vermilion). The paper bounds how many can meet a disc of explicit size. Sketch.* Figure drawn for [ruwad.io/research](https://ruwad.io/research/).
<!-- /figure -->

## In plain words

A heartbeat, a clock pendulum with a spring, or a radio circuit can settle into a steady
rhythm that repeats forever. Mathematicians call such a rhythm a *limit cycle*. How many
rhythms can a simple system of equations have? This is part of Hilbert's 16th problem,
one of the famous open problems listed in 1900.

Bautin proved in 1952 that near a calm point of a quadratic system, at most three
rhythms can appear, but he did not say how near "near" is. This paper gives an explicit
answer: if the coefficients of the system are at most 1 in size, then at most three
rhythms (counted with multiplicity) can come within distance 1/360 ≈ 0.0028 of the calm
point. All constants are checked by computer in exact arithmetic. The paper also enlarges
the zone with cruder counts, and treats other families of equations.

Why it matters: a classic theorem with a hidden "small enough" becomes a guarantee with a
number you can use.

## Technical summary

Bautin's theorem (1952) says that at most three limit cycles can bifurcate from a focus or centre of a planar quadratic vector field, but the neighbourhood in which this holds is not explicit. We give a uniform explicit version. Write a quadratic focus as $`\dot z=(\lambda+i)z+Az^2+Bz\bar z+C\bar z^2`$ and let $`K=\max(|A|,|B|,2|C|)`$. Then the limit cycles meeting the disc $`|z|\le 1/(360K)`$ have total multiplicity at most three, with no hypothesis on the distance to the centre set; if three is attained, every other periodic orbit avoids the disc $`|z|\le 1/(120K)`$ and the coefficients lie near Żołądek's codimension-four centres. Bautin's count three cannot be improved in any disc. The proof combines Żołądek's description of the centre set, division operators of the Bautin ideal with explicit norm bounds, a symmetric displacement function and majorant series; all constants are certified in exact rational arithmetic. Extensions, certified in ball or exact arithmetic, enlarge the radius to $`1/(120K)`$, give cruder bounds up to $`|z|\le1/(58K)`$ (for instance at most $`16`$ cycles meet $`|z|\le1/(90K)`$), and treat foci with homogeneous cubic nonlinearities (at most five cycles meet $`|z|\le1/40`$) and classical Liénard systems (at most $`N`$ cycles meet an explicit disc).

## Contents

```
paper/   main.tex, main.pdf
code/    computer checks and certificates cited in the paper
lean/    Lean 4 project EffectiveBautin: statements of the paper checked in Lean
```

## Build the paper

```bash
cd paper && latexmk -pdf main.tex
```

## Run the computer checks

Python 3.10 or later, with `pip install numpy scipy sympy mpmath python-flint`.

```bash
cd code && bash run_all.sh
```

File names cited in the paper are relative to `code/`.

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
@misc{Mohamed2026EffectiveBautin,
  author = {Sameh Mohamed},
  title  = {An effective Bautin theorem: an explicit radius for the local cyclicity of quadratic foci},
  year   = {2026},
  note   = {arXiv: to be added},
  doi    = {10.5281/zenodo.25458755},
  url    = {https://github.com/Ruwad-io/papers/tree/main/effective-bautin}
}
```

## Licence

Code and Lean files: Apache License 2.0 (`LICENSE`).
Text and figures of the paper: CC BY 4.0 (`LICENSE-TEXT`).
Third-party code is listed in `NOTICE`.
