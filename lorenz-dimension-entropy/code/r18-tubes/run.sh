#!/bin/sh
# Section 6 (r = 18): tube graph checks (dynacert, commit 59c6add) and the integer pressure test.
set -eu
cd "$(dirname "$0")"
cargo build --release --bins
gzip -dc tubes.json.gz > /tmp/lorenz18-tubes.json
./target/release/full < /tmp/lorenz18-tubes.json > /tmp/full.txt
./target/release/p5 < /tmp/lorenz18-tubes.json > /tmp/second.txt
./target/release/pressure < /tmp/lorenz18-tubes.json > /tmp/pressure.txt
grep -x 'G ok' /tmp/full.txt
cmp full.txt /tmp/full.txt && cmp second.txt /tmp/second.txt
sed -n '2,$p' pressure.txt > /tmp/expected-pressure; sed -n '2,$p' /tmp/pressure.txt > /tmp/actual-pressure
cmp /tmp/expected-pressure /tmp/actual-pressure && echo "r = 18: all checks reproduced"
