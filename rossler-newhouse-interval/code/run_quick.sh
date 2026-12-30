#!/usr/bin/env bash
# Quick run, about one minute: checks the facts (F1) to (F11) from the tables in data/, then the negative tests.
# It needs only a Rust compiler and Python 3 (standard library). It does not need CAPD.
#
#   ./run_quick.sh            environment: see common.sh
#
# Exit code 0 if every program accepts, every false statement is refused, and every output agrees with reference/.
. "$(dirname "$0")/common.sh"
echo "working folder: $WORK"
echo "== build"
rust facts
echo "== tables from data/"
tar xzf "$CODE/data/cells.tgz" -C "$WORK"
tar xzf "$CODE/data/lines.tgz" -C "$WORK"
cp "$CODE/data/sep.txt" "$WORK/sep.txt"
echo "== facts"
facts_programs
echo "== negative tests"
WORK=$WORK "$CODE/negative_tests.sh"
echo "== comparison with reference/"
"$PYTHON" -I "$CODE/compare.py" quick "$OUT" "$CODE"
echo "QUICK RUN PASSED: the facts (F1) to (F11) follow from the tables in data/, the inequalities of the text hold, and the false statements are refused"
