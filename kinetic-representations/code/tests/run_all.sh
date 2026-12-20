#!/bin/sh
# Runs every check and stores its output next to it (out_<name>.txt).
cd "$(dirname "$0")"
for t in test_trapezoid_degree test_edge_ratio_polygons test_hierarchy test_conversion test_aux_lift test_determinant trap_affine_certificate_362 trapezoid_constructions_367 test_upper_bound test_referee_checks; do
  echo "== $t"; python3 $t.py > out_$t.txt 2>&1 && echo ok || { echo FAILED; cat out_$t.txt; }
done
