#!/bin/sh
# Replays the Rust checks of the paper and compares them with the archived outputs out-*.txt.
set -e
cd "$(dirname "$0")"
cargo build --release
./target/release/justesen_dist > /tmp/out-justesen_dist.txt
(for m in 6 18 54 162 486 1458; do ./target/release/cnf_build $m 300; echo; done) > /tmp/out-cnf_build.txt
./target/release/confined > /tmp/out-confined.txt
for f in justesen_dist cnf_build confined; do cmp out-$f.txt /tmp/out-$f.txt; done
echo ALL OK
