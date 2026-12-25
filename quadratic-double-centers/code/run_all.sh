#!/bin/sh
# Runs the interval certificates used in Section 7 and compares them with the stored outputs.
# Needs Python 3 with python-flint. Certificate A takes about 7 minutes on 4 cores.
set -e
cd "$(dirname "$0")"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
{ python3 certificate_B.py 1 56 7; python3 certificate_B.py 2 40 7; python3 certificate_B.py 3 30 7; } > "$OUT/B.txt"
diff certificate_B.txt "$OUT/B.txt"
python3 certificate_A.py > "$OUT/A.txt"
sed 's/ seconds.*//' certificate_A.txt > "$OUT/A0.txt"
sed 's/ seconds.*//' "$OUT/A.txt" | diff "$OUT/A0.txt" -
echo "all checks passed"
