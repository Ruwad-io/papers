#!/bin/bash
# Runs every computer check cited in the paper.
set -e
cd "$(dirname "$0")/tests"
bash run_all.sh "$@"
