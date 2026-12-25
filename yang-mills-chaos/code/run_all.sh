#!/bin/bash
# Needs dynacert-call (open-source dynacert, commit 37947cc or tag v0.1.0) on PATH, cargo and jq. See README.md.
set -euo pipefail
cd "$(dirname "$0")"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
cargo run --locked --manifest-path electric/Cargo.toml
# Exact bounds: disjointness of the 13 boxes, then the entropy bounds from the CAPD times of Table 1
bornes() { cargo run --quiet --locked --manifest-path bornes/Cargo.toml -- "$@"; }
{
  echo "## 13-box disjointness"
  bornes ym-disjoint reversible.json
  echo "## nine relations and their reflections (4 excursions)"
  bornes loops "1:7.42506,2x4:40.07253,2x4:39.91105"
  echo "## five relations and their reflections (2 excursions)"
  bornes loops "1:7.42506,2x4:40.07253"
} > "$OUT/bornes.txt"
diff bornes.txt "$OUT/bornes.txt"
# Nine covering relations (Lemma 4): dynacert verifier
dynacert-call return_cover reversible.json > "$OUT/reversible.json"
jq -e '.proved and .report.proved and .report.disjoint and (.edges | length == 9) and
    (.report.flight_time_bound < 17.93751)' "$OUT/reversible.json"
# The preliminary five relations
printf '%s  %s\n' b01d6fd789b29abb81293d0cf07b83be4982b451fb26bd3fd9af24c70105641c symmetric.json | shasum -a 256 -c -
dynacert-call return_cover symmetric.json > "$OUT/symmetric.json"
jq -e '.proved and .report.proved and .report.disjoint and (.edges | length == 5)' "$OUT/symmetric.json"
echo "all checks passed"
