# Computer-assisted part of the proof

This folder contains the programs that verify the facts (C1) to (C12) of the article, for the Hénon map
F(x, y) = (1 − a x² + y, b x) with a = 7/5 and b = 3/10. Each fact is a finite list of strict inequalities. The programs
prove them in interval or ball arithmetic with outward rounding, on boxes that cover a compact set.

`PROGRAMS.md` says which program proves which statement.

## Run it

You need

- `rustc` 1.86 or later (the programs use no external crate) and a C++17 compiler (for one test);
- Python 3.10 or later with `python-flint`, `mpmath` and `numpy`: `python3 -m pip install python-flint mpmath numpy`.

```
./run_quick.sh /tmp/quick        # about 2 minutes with 8 threads
./run_all.sh /tmp/full           # about 40 minutes with 9 threads
```

The argument is a new folder, outside this one, where the programs are compiled and the outputs are written. `THREADS=8`,
`PYTHON=...`, `RUSTC=...`, `CXX=...` can be given in the environment. The scripts work with the old `bash` of macOS.

`run_all.sh` compiles the programs, computes everything in the order of the dependencies, runs the tests, and compares the
result with the folder `reference/`. The report ends with

```
ALL FACTS CERTIFIED
```

or with the list of what is not certified or not equal to the reference. The exit code is 0 if everything is certified and
equal, 3 if everything is certified but some printed numbers differ, 1 otherwise. A different processor or library can
change the last digits, because the table of cones is proposed by a floating-point computation, before its inequalities are
proved.

`run_quick.sh` verifies (C1), (C2), (C3), (C4), (C12) and the inequalities of the text completely. For (C5) to (C11) it
computes only one band out of some tens or hundreds, so it does not prove these facts. It shows that the programs work on
your machine, and its report ends with `NO FAILURE` instead of `ALL FACTS CERTIFIED`.

One folder can be run alone, for example `c9c11/run.sh /tmp/full`. The scripts start the folders that they need.

## What each folder proves

| Folder | Facts | Time | Needs |
|---|---|---|---|
| `c2c3` | (C2) growth outside the zone Z, (C3) growth in Z away from the folds | 40 s | |
| `c4c6` | (C4) list of the 63,181 lines that contain all folds, (C6) recovery after a fold | 4 min | `c2c3` |
| `c5` | (C5) lines prolonged beyond a tip, young tips | 5 min | `c2c3`, `c4c6` |
| `c7` | (C7) returns of the tips | 4 min | `c2c3`, `c4c6` |
| `c8` | (C8) growth after several arrivals near the folds | 11 min | `c2c3`, `c4c6` |
| `c9c11` | (C9) distortion, (C10) edges, (C11) stable manifold of p | 5 min | `c2c3`; `c4c6` for the test |
| `c1` | (C1) the thin Cantor set | 46 s | |
| `c12` | (C12) the starting segment, speed of the tangency | 12 s | `c2c3`, `c1/thickness.py` |
| `arcs-test` | nothing: a test of the statements of the text on true orbits | 9 min | `c2c3`, `c5`, `c8` |
| `.` | `budget.py`: the inequalities of the text that join the constants; `open_interval.py`: parameters near 7/5 | 3 s | outputs of the others |

Times are for `run_all.sh`, tests included, on an Apple M4 Max with 16 cores that was also doing other work, with 9 threads.

## How to read an output

A program covers a set by boxes. For each box it tries to prove the inequalities. If it cannot, it cuts the box and tries
again. A box that is still open at the least size, or after too many cuts, is counted as undecided. So

- **`undecided 0`** means that the inequalities are proved on every box, hence on the whole set. `not certified 0`,
  `failures 0` and `0 undecided` mean the same. This is the line that matters.
- The other numbers are the extreme values that were met on all boxes: `growth >= 1.2501` is a proved lower bound,
  `curvature <= 0.04165` a proved upper bound. They are rounded to the nearest printed digit. The article states weaker
  constants, and `compare.py` checks each of them against the printed number.
- A number that is exactly a constant of the article, like `growth >= 2.4600` or `<= 60.000`, is the threshold that was
  required on each box, not an extreme value.
- `9000000000`, `9.00000e99`, `999`, and `steps 999 to 0` are the starting values of a minimum: there was no case of
  this kind.
- Lines that begin with three spaces give examples, for instance the boxes where the least value was found.

Two runs leave undecided cells, each on one line only. `c9_0.txt` to `c9_3.txt` leave 20 cells of the line
x = −0.0689115342 at step 52; `c9_one_line.txt` repeats this line with bands that are ten times thinner, and leaves none.
`c10_1.txt` leaves the line x = −0.0071740166; `c10_one_line.txt` repeats it with the bound 4.2e-8 for the
half-width of the fold that it meets, which is 3.98e-8, as explained in (C10), and leaves none. `compare.py` accepts these cells only if the second run is complete.

In the Python programs each inequality is a line `yes ...` or `NO ...`, and the last line says `CERTIFIED` or `CLOSED`.

## Errors that are controlled

- Rounding: each operation on `f64` is widened by one floating-point number on each side (`c2c3/interval.rs`). The Python
  programs use the balls of Arb.
- Orbits near a fold are computed with pairs of doubles, and an absolute error 1e-28 is added at each step, which is more
  than the true error (`c9c11/engine.rs`).
- The direction of the unstable leaf and its curvature are not computed from an orbit. They are enclosed for all possible
  pasts, by the cones of (C2) and the shape of the leaves in (C4)(2).
- The direction E(q) of the reference stable leaf is enclosed by pulling back an arc of directions. The program verifies at
  each time that this arc is outside the cones, so the enclosure is valid for every direction that the definition allows.

The header of each program gives the exact statement, the method, the source of each error term, the arguments and the format
of the output.

## What the programs share

- `c2c3/interval.rs` is used by all Rust programs. An error there could affect (C2) to (C11).
- `c9c11/engine.rs` (past of a leaf, covering of the folds, images of an arc) is used by all programs for (C4) to (C11), and
  `c9c11/fold_arc.rs` by those for (C5) to (C10). An error there could affect all these facts at the same time.
- The table of cones of `c2c3/c2.rs` is used by all programs except those for (C1). How it was found does not matter: the
  program proves that the cones are mapped into the cones, and `check_table.py` proves it again in another way.
- (C1), (C12), `budget.py` and `open_interval.py` use neither `interval.rs` nor `engine.rs`.

## Tests

*Orbits.* For each fact except (C9) and (C11) a separate Python or C++ program computes true leaves, without intervals, and
compares them with the certified bounds. These programs do not use the Rust code. The output must contain
`contradictions 0`.

*False statements.* In each folder some constants are replaced by values for which the statement is false or cannot be proved,
or a part of the data is removed. The program has to refuse. The outputs are `tests/negative_*.txt`.

| Folder | Orbits | False statements |
|---|---|---|
| `c1` | `orbits_1..3`, 60 digits: periodic orbits, pairs of leaves | ratio 0.0084; \|x\| >= 0.17; logarithmic derivative <= 20 |
| `c2c3` | `orbits_1..3`, double precision, 3 × 8 million points; `formulas`, 80 digits; `table`, second program for (C2) | nine thresholds of (C3); 8 preimages instead of 12; derivative −2.9 x instead of −2.8 x; a zone Z that is too small; a cone made narrower |
| `c4c6` | `orbits_1..3` and `orbits_stops`, 50 digits: 1,050 folds, 1,000 starts that lead to a stop | eight thresholds of (C6), error 3 instead of 2e-4 in (C6)(8), four thresholds of (C4), margins of (C4)(3), 8 steps instead of 7 in (C2)(5) |
| `c5` | `orbits_1..4`, `neighbours_1..3`, 90 digits | start too close to the fold (3); v too close to the fold in (C5)(4); list without the steps 31 and 49; distances changed by 1 % |
| `c7` | `orbits_1..4`, `passage4_2..3`, `end1_4..6`, 90 digits | larger half-widths; one half-width for all folds; 5000 H'; three constants of (4) and (6) |
| `c8` | `orbits_1..4`, 90 digits: arrivals, edges, Y_k | one family removed; lower bounds × 1.3; edges removed (2) |
| `c9c11` | `orbits`, 60 digits: (C10) on eight folds | (C9): smaller variation, larger z; (C10): larger forbidden zones; (C11): 45 steps, larger distance |
| `c12` | `orbits_1..3`, 150 digits | S' too short; S⁺ too long; one sign of the past changed; future vector too long |
| `arcs-test` | `orbits_1..12`, 330 digits: 720 orbits of the starting segment | step 22 removed from the list of (C5) |
| `.` | | ten wrong constants for `budget.py` |

Two further outputs, `c4c6/tests/stronger_*.txt`, are ordinary runs with stronger bounds that are still true.

## Large files

The programs write some large files in the working folder. They are not part of this repository.

| File | Written by | Size | sha256 |
|---|---|---|---|
| `table.bin`, table of cones, 222,315 cells | `c2c3/c2.rs` | 9,781,896 bytes | `f59770544296c08679485b659ab70d06f750ac4f5251cbca80d407c35d2616f1` |
| `list.txt`, the 63,181 lines with their curvatures | `c4c6/c4.rs`, sorted | 13,901,575 bytes | `7899c87de82af44412c6f913ec90975e62321d99aaf8c3d80c36f58a1b2d285a` |
| `pairs.txt`, passages of (C5) | `c5/c5.rs` | about 1 MB | |
| `edges/`, possible first arrivals of (C8) | `c8/c8.rs` | about 13 MB | |

The hash of `table.bin` can be different on another system, since its numbers are proposed by the functions `atan` and `tan`
of the system.
