#!/bin/sh
# Runs every computer check of the paper. Rust (cargo) for gpsplit, python3 with numpy and sympy for the tests.
set -e
cd "$(dirname "$0")"
echo "== gpsplit (Rust, exact integers)"
(cd gpsplit && cargo run --release --locked -q > output.txt && diff output.txt expected_output.txt && echo "gpsplit: identical to expected_output.txt")
echo "== Part I tests"; bash tests-degree/run_all.sh
echo "== Part II tests"; sh tests-summands/run_all.sh
