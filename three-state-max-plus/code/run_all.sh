#!/bin/bash
# Runs the independent test and compares its output with expected_output.txt (about 25 seconds).
set -euo pipefail
cd "$(dirname "$0")"
python3 check.py | diff - expected_output.txt
echo "all checks passed"
