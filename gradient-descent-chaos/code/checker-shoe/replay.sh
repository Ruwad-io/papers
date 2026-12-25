#!/bin/sh
# Replays the finite calculation of the rank-two horseshoe on the rectangle of parameters
# 19/20 <= alpha <= 24/25, 3/10 <= c <= 37/100. Output must equal verification.txt.
set -e
cargo run --release --quiet -- verify-grid witnesses-grid 19/20 24/25 3/10 37/100
