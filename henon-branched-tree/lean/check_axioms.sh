#!/bin/sh
# Builds the project and prints the axioms used by the main statements.
set -e
cd "$(dirname "$0")"
lake build
lake env lean Axioms.lean
