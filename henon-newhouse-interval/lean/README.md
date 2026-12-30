# Lean part of the proof

Lean 4.37.0 and Mathlib v4.37.0. To check everything:

```bash
lake exe cache get      # downloads the compiled Mathlib
lake build
bash check_axioms.sh    # only propext, Classical.choice, Quot.sound
```

There is no `sorry`, no `axiom` and no `native_decide`.

## What Lean checks, and what it does not check

Lean does **not** prove the main theorem. The facts (C1)-(C12) of the paper are verified by the programs in `../code`. In Lean
they are hypotheses. Lean checks a part of the arguments that are done by hand between these facts and the theorem.

| Files | Part of the paper |
|---|---|
| `HenonNewhouse/Arcs/` | Section 5 and Appendix B: the common induction for arcs without folds |
| `HenonNewhouse/Growth.lean` | first bound of Lemma 6.1, the count of Lemma 5.7, Lemma 9.1 for finite times |
| `HenonNewhouse/Parabola.lean`, `Distortion.lean`, `Recursion.lean` | Section 8: algebra of parabolas, estimates, Table 6, total 1.12 |
| `HenonNewhouse/Tangency.lean` | Propositions 9.3 and 9.4: thickness and gap argument |
| `HenonNewhouse/Sinks.lean`, `TwoAdic.lean` | Theorem 1.2(3),(4) and Lemma 10.5, for the Hénon map itself |
| `HenonNewhouse/Loop.lean` | Lemma A.1 |

- `ARCS-MODEL.md` describes the model used for Section 5: the data, the hypotheses with the sentence of the paper that each of
  them represents, and the two points in which the model is simpler than the paper.
- `STATUS-other.md` gives, for each statement of the other sections, the name of the Lean theorem, its hypotheses, and what is
  not formalized.
- `HenonNewhouse/Arcs/Witness.lean` shows that the hypotheses of the model are not contradictory.
