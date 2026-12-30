# Programs for "The classical parameter of the Rössler system lies inside a Newhouse interval"

The proof uses eleven facts (F1) to (F11) about the return map P of the Rössler system
x' = −(y+z), y' = x + y/5, z' = 1/5 + z(x − 57/10) on the half-plane {x = 0, x' > 0}. Each fact is a finite list of strict
inequalities. The programs of this folder prove them in interval arithmetic, or in integer arithmetic with error bounds.

The computation has three parts.

1. **Enclosures** (long). The programs `cells`, `det`, `lines` and `sep` integrate the differential equation and write tables.
   The tables are stored in `data/`.
2. **Facts** (some seconds). The programs `graph`, `passages`, `edges` and `thin` read the tables and check the facts.
   Every number that the article states in a fact is compared with the computed bound. If a comparison fails, the program
   prints `NOT PROVED`, the name of the statement and the two numbers, and stops with exit code 1.
3. **Inequalities of the text** (one second). The program `budget.py` checks the 254 inequalities between constants that the
   article derives from the facts by hand.

`PROGRAMS.md` says, for each fact, which program proves it, which line of the output shows it, and which test in the source
checks it.

## Run it

```
./run_quick.sh                                        # about 1 minute
CAPD_PREFIX=/path/to/capd N=8 ./run_all.sh            # about 2 hours of CPU time, on N processes
```

`run_quick.sh` starts from the tables in `data/`. It checks all the facts and the inequalities of the text, runs the 64 negative
tests, and compares the outputs with `reference/`. It needs only

- Rust with `cargo` (tested with 1.100.1). The crate `facts` has no dependencies.
- Python 3.9 or later, standard library only.

`run_all.sh` computes the tables again from zero, then does the same, then runs the independent checks, and compares the new
tables with `data/`. It needs in addition

- a C++17 compiler (tested with Apple clang 21) and the library CAPD, version 6.1.0, see below;
- the Rust crates `rug` (needs Rust 1.85) and `rayon`. `cargo` downloads them; the versions are fixed in `orbits/Cargo.lock`. `rug` compiles
  GMP and MPFR once, which takes some minutes and needs `make` and `m4`;
- the Python packages `gmpy2` and `numpy` for the independent checks (tested with Python 3.12, gmpy2 2.3.2, numpy 2.3.5).

The scripts work with the old `bash` 3.2 of macOS. Environment variables:

| Name | Meaning | Default |
|---|---|---|
| `N` | number of processes | 4 |
| `WORK` | working folder, for programs, tables and outputs | a new folder in the temporary folder of the system |
| `CAPD_PREFIX` | installation prefix of CAPD, only for `run_all.sh` | none |
| `PYTHON`, `CXX` | interpreter and compiler | `python3`, `g++` |

On an Apple M4 Max the quick run took 35 to 50 seconds, and the full run 34 minutes with 5 processes (2 hours of CPU time). With the versions
given above, all the outputs and all the tables were identical to `reference/` and `data/`, byte for byte.

If `run_all.sh` is stopped, it can be started again with the same `WORK`. The finished parts of the tables of cells are kept.

A successful run ends with

```
QUICK RUN PASSED: the facts (F1) to (F11) follow from the tables in data/, the inequalities of the text hold, and ...
FULL RUN PASSED: the facts (F1) to (F11) are verified from zero, and the inequalities of the text hold
```

The exit code is 0 in this case, and not 0 if a fact is not proved, if a false statement is accepted, if an independent check
fails, or if an output differs from `reference/`. The comparison accepts a relative difference up to 1e-6, because another
compiler or another mathematical library can change the last digits. It says `identical` or `close` for each output.

### CAPD

CAPD 6.1.0 is at <https://github.com/CAPDGroup/CAPD>. It is used as a static library with the default options, without
multiple precision. `CAPD_PREFIX` is the folder that contains `include/capd/capdlib.h`, `lib/libcapd.a` and `lib/libfilib.a`:

```
cmake -S CAPD -B build -DCMAKE_OSX_ARCHITECTURES=x86_64 -DCMAKE_BUILD_TYPE=Release -DCMAKE_INSTALL_PREFIX=/path/to/capd
cmake --build build -j 4 && cmake --install build
```

The option `CMAKE_OSX_ARCHITECTURES` is only for macOS. The interval arithmetic of CAPD is the library filib, which needs an
x86_64 processor. On a Mac with Apple silicon CAPD and the three programs are built for x86_64 and run under Rosetta 2. The
tables in `data/` were computed in this way. The programs have not been tested on Linux.
`capd/build.sh` does this for the three programs, with the compiler flags that CAPD requires.

## Files

| File | Content |
|---|---|
| `run_quick.sh`, `run_all.sh` | the two runs |
| `negative_tests.sh` | 42 false statements or wrong inputs, which must be refused; it also calls `budget/budget_tests.sh` |
| `budget/budget.py` | the inequalities between constants in the text of the article |
| `budget/budget_tests.sh` | 22 changes of a constant, which must make an inequality false |
| `run_checks.sh`, `checks/` | independent checks (i) to (vii), in Python |
| `compare.py`, `reference/` | comparison of the outputs with those of the article |
| `common.sh` | functions of the scripts, and the parameters of the article |
| `capd/cells.cpp` | P and its derivatives up to order 2 on 15,360 cells |
| `capd/det.cpp` | det DP and the derivative of P with respect to c on the same cells |
| `capd/sep.cpp` | the distance F of two branches, for (F10) |
| `capd/zeta0.h` | the function zeta0 and the cells |
| `orbits/src/lib.rs` | validated integrator with 384 binary digits |
| `orbits/src/bin/lines.rs` | the 40 critical orbits |
| `facts/src/interval.rs`, `table.rs`, `orbit.rs` | intervals; reading and use of the tables |
| `facts/src/claims.rs` | the comparison of a bound with a constant of the article |
| `facts/src/bin/graph.rs`, `passages.rs`, `edges.rs`, `thin.rs` | the facts |
| `data/cells.tgz` | output of `cells` and `det`, 15,360 lines each |
| `data/lines.tgz` | output of `lines`, one file per word |
| `data/sep.txt` | output of `sep`, 600 lines |
| `data/starts.txt` | input of `lines`: approximate abscissas of the 40 start points (first two columns) |

The header of each program gives the statement, the method, the arithmetic, the input and the output.

## Arithmetic, and what is assumed

- `cells`, `det`, `sep`: intervals of CAPD with ends in double precision (binary64) and outward rounding.
- `facts`: intervals with binary64 ends. Each operation is rounded to nearest, and then each end is moved outwards by one
  floating-point number. Some final bounds are computed without intervals. They are multiplied by a factor like 1.0001 or
  1 + 1e-13 that is larger than the rounding errors.
- `lines`: a number is an integer divided by 2^384. The errors are bounded in binary64, with the factor 1 + 1e-9 after each
  group of operations.
- We assume that the operations of binary64 are rounded correctly, and that `exp` and `ln` of the system library have a
  relative error less than 5e-16. The programs enlarge the results of these two functions by 1e-15.
- Decimal constants that are not binary64 numbers (−10.58, the number C, the coefficients of zeta0) stand for the nearest
  binary64 numbers. The parameters 1/5 and 57/10 are enclosed in intervals.

## Tests

*Negative tests.* `negative_tests.sh` gives wrong inputs to the programs (a missing cell, a missing word, a value changed by
3e-6, a wrong sign, ...), impossible parameters (a smaller H, a smaller zone Z) and statements that are false or too strong. Each
one has to be refused with the expected message. `budget/budget_tests.sh` changes one constant of the article at a time, and an
inequality in the expected lemma must become false. The results are in `reference/negative.txt` and `reference/budget_tests.txt`.

*Independent checks.* They are not part of the proof. They use other integrators, in Python, and share only the coefficients of
zeta0 with the other programs. The random numbers have fixed seeds. The results are in `reference/checks/`.

| Check | Program | What is compared |
|---|---|---|
| (i) | `check_cells.py` | 84 random points: the 15 quantities of the tables, with 260-bit numbers and finite differences |
| (ii) | `check_orbit.py` | 3 critical orbits up to the age 430, 2 up to the end of the table, with 460-bit numbers |
| (iii) | `check_steps.py` | each step of the 40 orbits against the tables of `cells` and `det` |
| (iv) | `negative_tests.sh` | see above |
| (v) | `check_multipliers.py` | the multipliers of the fixed point p with 36 digits |
| (vi) | `check_speed.py` | the speed of the tangency, from two values of c |
| (vii) | `check_simulation.py` | 1.6 million returns: the words, and the growth of tangent vectors |
| | `check_zeta0.py` | a proof, with rational numbers, of two bounds for zeta0 that `lines` uses |
