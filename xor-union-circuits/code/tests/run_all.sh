#!/bin/sh
# Runs every test script of the paper (Python 3; standard library only, except numpy in
# test_wm_perm_chain.py and in the test_avoid_* scripts) and writes the
# complete output to tests/OUTPUT.txt.  Usage, from the paper folder:  sh tests/run_all.sh
# Every script finishes in under five minutes (the slowest, test_wm_perm_chain, in about one).
cd "$(dirname "$0")/.." || exit 1
out=tests/OUTPUT.txt
: > "$out"
status=0
for t in test_local_lemmas test_situations test_covering test_end_to_end test_upper_bound \
         test_reset test_dnnf_and_demands test_constants \
         test_perm_rigidity test_perm_circuits test_2cnf_resets test_wiremaps \
         test_write_programs test_merge_checks \
         test_sidon_sets test_sidon_plain test_sidon_sum_elimination \
         test_sidon_elimination_exhaustive test_sidon_awp_recursion test_sidon_awp_planted \
         test_sidon_full_pipeline test_sidon_cnf_and_wiremaps \
         test_wm_counting test_wm_reformulation test_wm_chain_normal_form \
         test_wm_chain_controls test_wm_inverse test_wm_transvections test_wm_perm_chain \
         test_merge2_checks \
         test_rank_removal_lemma test_rank_one_sidon test_rank_parabola \
         test_avoid_nc0_to_chain test_avoid_encoding test_avoid_reduction \
         test_avoid_inner_product; do
    echo "===== tests/$t.py =====" >> "$out"
    if python3 "tests/$t.py" >> "$out" 2>&1; then r=ok; else r=FAILED; status=1; fi
    echo "===== tests/$t.py: exit $r =====" >> "$out"
    echo "$t: $r"
done
echo "===== overall: $( [ $status = 0 ] && echo ALL PASSED || echo SOME FAILED ) =====" >> "$out"
exit $status
