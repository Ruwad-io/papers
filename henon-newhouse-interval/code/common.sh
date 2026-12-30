# Functions for the scripts run.sh of the folders. This file is read with "." and is not run by itself.
#
# Environment:  THREADS  number of threads (default: all processors)
#               PYTHON   Python 3 with python-flint, mpmath and numpy (default: python3)
#               RUSTC, CXX  compilers (default: rustc, c++)
# Every script run.sh takes one argument, the working folder. It writes
#   bin/              compiled programs
#   table.bin ...     large intermediate files
#   output/FOLDER/    the outputs, with the names of reference/FOLDER/; tests are in output/FOLDER/tests/
set -eu
if [ $# -lt 1 ]; then echo "usage: $0 working_folder" >&2; exit 2; fi
HERE=$(cd "$(dirname "$0")" && pwd)
CODE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$1"
WORK=$(cd "$1" && pwd)
NAME=$(basename "$HERE")
case $WORK/ in "$CODE"/*) echo "the working folder must be outside $CODE" >&2; exit 2;; esac
BIN=$WORK/bin
OUT=$WORK/output/$NAME
if [ "$HERE" = "$CODE" ]; then OUT=$WORK/output; fi
TESTS=$OUT/tests
TABLE=$WORK/table.bin          # cones, written by c2c3/c2.rs
LIST=$WORK/list.txt            # the 63181 bands with their curvatures, written by c4c6/c4.rs
PAIRS=$WORK/pairs.txt          # passages of (C5), written by c5/c5.rs
WIDTHS_FILE=$CODE/c9c11/reduced_widths.txt
mkdir -p "$BIN" "$OUT" "$TESTS"
PYTHON=${PYTHON:-python3}
RUSTC=${RUSTC:-rustc}
CXX=${CXX:-c++}
THREADS=${THREADS:-$( (nproc || sysctl -n hw.ncpu) 2>/dev/null || echo 4)}
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
if [ "$HERE" != "$CODE" ]; then echo "== $NAME (threads: $THREADS)"; fi

# rust PROGRAM...        compiles FOLDER/PROGRAM.rs into bin/PROGRAM; PROGRAM is a name here or a path like c4c6/c6
rust() {
  local p s b
  for p in "$@"; do
    case $p in */*) s=$CODE/$p.rs;; *) s=$HERE/$p.rs;; esac
    b=$BIN/$(basename "$p")
    if [ ! -x "$b" ]; then "$RUSTC" -O --edition 2021 -o "$b" "$s"; fi
  done
}

# run FILE COMMAND...    writes the output of COMMAND to FILE; stops the script if COMMAND fails
run() {
  local o=$OUT/$1 t=$SECONDS
  shift
  if ! "$@" > "$o"; then echo "FAILED: $*" >&2; tail -3 "$o" >&2; exit 1; fi
  printf '   %-34s %5d s   %s\n' "${o#"$OUT/"}" $((SECONDS - t)) "$(tail -n 1 "$o" | cut -c1-90)"
}

# refused FILE COMMAND...   negative test: the statement is false or too strong, so the program must not accept it.
#                           Only the output counts; compare.py checks that it contains a refusal.
refused() {
  local o=$TESTS/negative_$1 t=$SECONDS
  shift
  "$@" 2>&1 | sed "s|$CODE/||g;s|$WORK/||g" > "$o" || true      # an error message can contain a path
  printf '   %-34s %5d s\n' "tests/$(basename "$o")" $((SECONDS - t))
}

# together COMMAND...    starts COMMAND in the background; at most THREADS commands at the same time. End with finish.
JOBS=""
together() {
  while [ "$(jobs -rp | wc -l)" -ge "$THREADS" ]; do sleep 0.2; done
  "$@" &
  JOBS="$JOBS $!"
}
finish() {
  local j bad=0
  for j in $JOBS; do wait "$j" || bad=1; done
  JOBS=""
  if [ $bad != 0 ]; then echo "FAILED: a command of $NAME" >&2; exit 1; fi
}

# need FILE FOLDER       runs FOLDER/run.sh if FILE does not exist yet
need() {
  if [ ! -s "$1" ]; then bash "$CODE/$2/run.sh" "$WORK"; echo "== $NAME (continued)"; fi
}
