#!/bin/sh
# Runs every test of paper I; output recorded in OUTPUT.txt
cd "$(dirname "$0")"
for t in test_ade.py test_closed_form.py test_fpt.py test_flip_lemma.py test_gadgets.py test_constants.py test_cospectral.py test_search_small.py test_referee.py test_extension.py; do
  echo "=== $t"
  python3 $t || echo "FAILED: $t"
done
