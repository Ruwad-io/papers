#!/bin/sh
# Rebuild and run kinlevel on every example; output archived in examples_output.txt
cd "$(dirname "$0")" && cargo build --release --offline -q && for f in examples/*.txt; do ./target/release/kinlevel "$f"; done
./target/release/reduction_check
