#!/bin/sh
# Replays the finite calculation of the rank-two horseshoe. Output must equal verification.txt.
set -e
cargo run --release --quiet -- verify-all witnesses-interval 19/20 24/25
