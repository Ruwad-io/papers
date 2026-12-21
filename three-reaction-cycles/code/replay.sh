#!/bin/sh
# Replay the four printed witnesses with the exact dynacert judge.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
judge=${DYNACERT_SHOOTING:-$(command -v dynacert-shooting || true)}
if [ ! -x "$judge" ]; then
    echo "Set DYNACERT_SHOOTING to the dynacert-shooting executable." >&2
    exit 1
fi
command -v jq >/dev/null || { echo "Install jq to check the replies." >&2; exit 1; }
check_witness() {
    answer=$("$judge" "$here/$1.json")
    printf '%s\n' "$answer" | jq -e --arg side "$2" --argjson count "$3" \
      --slurpfile witness "$here/$1.json" \
      '(.position == $side) and (.cycles == $count) and
       (.proof.controls == $witness[0].proof.controls) and
       (.proof.margin == $witness[0].proof.margin) and
       (.proof.residual_degree == $witness[0].proof.residual_degree) and
       ((.proof.right_order // 0) == ($witness[0].proof.right_order // 0))' >/dev/null
    printf '%s  %s  cycles=%s\n' "$1" "$2" "$3"
}
check_witness lower-fine below 0
check_witness upper-fine above 1
check_witness equal-plateau equal 0
check_witness above-plateau above 1
