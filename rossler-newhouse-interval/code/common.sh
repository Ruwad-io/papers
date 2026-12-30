# Functions for the scripts of this folder. This file is read with "." and is not run by itself.
#
# Environment:
#   WORK         working folder (default: a new folder in TMPDIR or /tmp); it is not deleted
#   N            number of processes (default: 4)
#   PYTHON       Python 3.9 or later, with gmpy2 and numpy for the independent checks (default: python3)
#   CAPD_PREFIX  installation prefix of CAPD 6.1; only run_all.sh needs it, see capd/build.sh
# The outputs that are compared with reference/ are in WORK/out.
set -euo pipefail
CODE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
N=${N:-4}
PYTHON=${PYTHON:-python3}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/rossler.XXXXXX")}
mkdir -p "$WORK/out/checks" "$WORK/bin"
WORK=$(cd "$WORK" && pwd)
OUT=$WORK/out
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1

# The parameters of the article: half-width of Z, H, rho, and log10 of the growth at the start (F8).
ZONE=0.1
H=1e-39
RHO=0.01
GROWTH=48

# rust CRATE    compiles facts/ or orbits/; the programs are then in WORK/target/release
rust() {
  (cd "$CODE/$1" && CARGO_TARGET_DIR=$WORK/target cargo build --release --locked --quiet)
}

# run FILE COMMAND...   writes the output of COMMAND to WORK/out/FILE; stops the script if COMMAND fails
run() {
  local o=$OUT/$1 t=$SECONDS
  shift
  if ! "$@" > "$o" 2> "$o.err"; then
    echo "FAILED: $(basename "$1") -> ${o#"$WORK/"}" >&2
    tail -n 5 "$o" "$o.err" >&2
    exit 1
  fi
  rm -f "$o.err"
  printf '   %-22s %5d s\n' "${o#"$OUT/"}" $((SECONDS - t))
}

# facts_programs   the final programs, on the tables in WORK. They check all the statements (F1) to (F11). Then budget.py checks
# the inequalities that the text of the article derives from the facts, and compares the facts with the four outputs.
facts_programs() {
  local bin=$WORK/target/release
  cd "$WORK"
  run graph.txt "$bin/graph" cells det $ZONE out/words.txt
  run passages.txt "$bin/passages" cells det $ZONE out/words.txt lines $H $RHO
  run edges.txt "$bin/edges" cells det out/words.txt lines $H $RHO $GROWTH
  run thin.txt "$bin/thin" check cells det sep.txt
  cat "$OUT"/{graph,passages,edges,thin}.txt > programs.txt
  run budget.txt "$PYTHON" -I "$CODE/budget/budget.py" log=programs.txt
  tail -n 2 "$OUT/budget.txt" | sed 's/^/      /'
}
