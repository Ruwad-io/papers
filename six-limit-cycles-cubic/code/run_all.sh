#!/bin/sh
# Replays the 39 archived computer checks of Section 7 with dynacert-call (open-source dynacert, commit 59c6add).
# Needs dynacert-call on PATH and jq. Reports are compared byte for byte, except the timing field of separatrix_loop.
set -eu
cd "$(dirname "$0")"
shasum -a 256 -c inputs-results.sha256
out=$(mktemp -d)
export RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-3}
while read -r cmd input expected; do
  dynacert-call "$cmd" "$input" > "$out/replay"
  if [ "$cmd" = separatrix_loop ]; then
    jq -cS 'del(.seconds)' "$out/replay" > "$out/current"
    jq -cS 'del(.seconds)' "$expected" > "$out/reference"
    cmp "$out/current" "$out/reference"
  else
    cmp "$out/replay" "$expected"
  fi
  echo "ok $cmd $input"
done < cases.txt
