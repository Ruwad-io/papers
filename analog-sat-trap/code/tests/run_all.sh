#!/bin/sh
# Runs every script of tests/ and certify.py from the paper folder; writes tests/OUTPUT.txt.
# Usage (from the paper folder):  sh tests/run_all.sh
# Total time about one hour.  numerics_general.py (last; exploratory, not used in the paper) is slow.
cd "$(dirname "$0")/.." || exit 1
OUT=tests/OUTPUT.txt
: > "$OUT"
for s in certify.py \
         tests/test_instance.py tests/test_field.py tests/test_bounds_thm1.py tests/test_bounds_thm2.py \
         tests/test_trajectories.py \
         tests/test_addendum_algebra.py tests/test_identities.py tests/interval_scalars.py \
         tests/certify_tetra.py tests/certify_direction.py tests/check_scope_numbers.py \
         tests/test_transit_law.py tests/test_general_section.py tests/numerics_tetra.py tests/numerics_never_read.py \
         tests/numerics_readout_events.py tests/numerics_readout_events_uniform.py \
         tests/explore_tetra.py tests/numerics_readout.py tests/numerics_general.py ; do
  echo "===== python3 $s =====" >> "$OUT"
  start=$(date +%s)
  python3 "$s" >> "$OUT" 2>&1
  code=$?
  end=$(date +%s)
  echo "----- exit code $code, $((end-start)) s -----" >> "$OUT"
  echo "$s: exit $code ($((end-start)) s)"
done
