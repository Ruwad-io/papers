#!/bin/bash
# Replays every exact check of the moving tubes (Remark 6.3) for one centre rc (18 or 19), h = 1/2,
# on the pinned integer data of code/tube-review/pinned/ (SHA-256 checked; no floating-point integration).
# About 25 minutes per centre on one machine. Outputs go to code/tube-review/logs/run_rc<rc>/.
set -u
rc=${1:?usage: run.sh 18|19}
here=$(cd "$(dirname "$0")" && pwd)
out="$here/logs/run_rc$rc"; mkdir -p "$out"
cd "$here/../continuation-conley"
run(){ n=$1; shift; python3 "$@" > "$out/$n.txt" 2>&1; echo "$n rc=$rc exit=$?"; }
run inj injectivite_tube.py "$rc" 1 2 16
run orient verif_tube_geom.py orient "$rc" 1 2 16
run theta verif_tube_geom.py theta "$rc" 1 2 16
run tranches verif_tube_geom.py tranches "$rc" 1 2 16
for f in "u+ 4" "u- 4" "s+ 3" "s- 3"; do set -- $f; run "geomface_$1" verif_tube_geom.py face "$rc" 1 2 "$1" "$2" 16; done
for f in "u+ 4" "u- 4" "s+ 3" "s- 3"; do set -- $f; run "exact_$1" verif_tube_faces.py "$1" "$2" "$rc" 1 2 16; done
