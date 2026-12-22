#!/bin/sh
# Optional exact replays of the polynomial identities of the paper (ideal membership with cofactors).
# Needs dynacert-call from the open-source dynacert library on PATH (tag v0.1.0). See README.md.
set -eu
cd "$(dirname "$0")/checks"
for f in *.json; do
  printf '== %s\n' "$f"
  dynacert-call ideal_cofactors "$f"
done
