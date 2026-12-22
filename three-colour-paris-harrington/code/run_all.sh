#!/bin/bash
# Runs the independent tests and compares their output with expected_output.txt (about one second).
set -euo pipefail
cd "$(dirname "$0")"
python3 check.py | diff - expected_output.txt
echo "all checks passed"
