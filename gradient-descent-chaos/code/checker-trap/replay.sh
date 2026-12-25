#!/bin/sh
# Replays the proof of the trapping-region lemma. Output must equal verification.txt.
set -e
R=../checker-rectangle/rectangle.json
echo "== verify-all witnesses 1 101/100 3/10 33/100"
cargo run --release --quiet -- verify-all witnesses 1 101/100 3/10 33/100 $R
echo "== verify-all witnesses-b 97/100 1 3/10 33/100"
cargo run --release --quiet -- verify-all witnesses-b 97/100 1 3/10 33/100 $R
echo "== verify-all witnesses-c 22/25 97/100 3/10 37/100"
cargo run --release --quiet -- verify-all witnesses-c 22/25 97/100 3/10 37/100 $R
