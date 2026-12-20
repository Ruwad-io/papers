#!/bin/bash
# Runs every computer check cited in the paper; each output goes to <script>_output.txt.
set -e
cd "$(dirname "$0")"
echo "== tests/check_certificates.py"; python3 tests/check_certificates.py > tests/check_certificates_output.txt
