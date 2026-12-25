#!/bin/sh
# Replay the pinned witness with the independent Arb verifier.
set -eu
cd "$(dirname "$0")"
if command -v shasum >/dev/null 2>&1
then shasum -a 256 -c SHA256SUMS
else sha256sum -c SHA256SUMS
fi
answer=$("${PYTHON:-python3}" -B judge_arb.py witness.json)
printf '%s\n' "$answer"
printf '%s\n' "$answer" | grep -qF "PROVED tests ['M', 'M', 'M', 'M', 'M'] period 1 edges [True, True, True, True, True] disjoint True"
printf '%s\n' "$answer" | grep -qxF "ALL CHECKED (1 certificate(s))"
