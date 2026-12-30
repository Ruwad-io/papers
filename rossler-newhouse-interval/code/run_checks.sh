#!/usr/bin/env bash
# The independent checks (i) to (vii) of the article. They are not part of the proof. They are written in Python with gmpy2 and
# numpy and have their own integrators. The random numbers have fixed seeds, so the outputs can be compared with reference/checks/.
# About 12 minutes of CPU time, on N processes.
#
#   WORK=folder ./run_checks.sh       after run_quick.sh or run_all.sh has filled WORK
#
# Output: WORK/out/checks/*.txt. Exit code 1 if one of the checks fails.
. "$(dirname "$0")/common.sh"
"$PYTHON" -c 'import gmpy2, numpy' || { echo "the checks need the Python packages gmpy2 and numpy" >&2; exit 2; }
cd "$WORK"
T=$WORK/checks
rm -rf "$T"
mkdir -p "$T"

# start PART COMMAND...     one check in the background, at most N at the same time; its output goes to T/PART
start() {
  while [ "$(jobs -rp | wc -l)" -ge "$N" ]; do sleep 0.2; done
  check "$@" &
}
check() {
  local o=$T/$1
  shift
  "$PYTHON" "$CODE/checks/$1.py" "${@:2}" > "$o" 2>&1 || { echo "FAILED: $1" >> "$T/failed"; }
}

# the long ones first
for seed in 1 2 3 4; do
  start simulation.$seed check_simulation cells det lines out/words.txt $seed 4000 100 "$T/words.$seed"
done
# three orbits up to the age 430 (438 returns), and two up to the end of the table
start orbits.1 check_orbit lines/LLLLLLL.txt 460 84 0.03125 438
start orbits.2 check_orbit lines/LRLRLLL.txt 460 84 0.03125 438
start orbits.3 check_orbit lines/LLLLRLR.txt 460 84 0.03125 438
start orbits.4 check_orbit lines/RLLRLRL.txt 460 84 0.03125 500
start orbits.5 check_orbit lines/RLRRLRL.txt 460 84 0.03125 500
for seed in 1 2 3 4; do start cells.$seed check_cells cells det $seed 21; done
start speed check_speed lines
start multipliers check_multipliers
start steps check_steps cells det lines
start zeta0 check_zeta0
wait

mkdir -p "$OUT/checks"
cat "$T"/cells.? > "$OUT/checks/cells.txt"                  # (i)
cat "$T"/orbits.? > "$OUT/checks/orbits.txt"                # (ii)
cp "$T/steps" "$OUT/checks/steps.txt"                       # (iii);  (iv) is negative_tests.sh
cp "$T/multipliers" "$OUT/checks/multipliers.txt"           # (v)
cp "$T/speed" "$OUT/checks/speed.txt"                       # (vi)
cat "$T"/simulation.? > "$OUT/checks/simulation.txt"        # (vii)
echo "words that occur in the simulation: $(cat "$T"/words.? | sort -u | wc -l | tr -d ' ')" >> "$OUT/checks/simulation.txt"
cp "$T/zeta0" "$OUT/checks/zeta0.txt"                       # bounds of zeta0' and zeta0'' used by the program `lines`
for f in cells orbits steps multipliers speed simulation zeta0; do
  echo "   $f:"
  sed 's/^/      /' "$OUT/checks/$f.txt"
done
if [ -e "$T/failed" ]; then cat "$T/failed" >&2; exit 1; fi
if [ "$(cat "$T"/words.? | sort -u | wc -l)" -ne 40 ]; then echo "FAILED: some words do not occur" >&2; exit 1; fi
echo "   all checks passed"
