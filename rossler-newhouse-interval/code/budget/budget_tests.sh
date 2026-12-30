#!/usr/bin/env bash
# Tests of budget.py: each line replaces one constant, and then an inequality must be false in the lemma that is named.
#
#   ./budget_tests.sh [FILE]       FILE: outputs of graph, passages, edges and thin, for the last two tests
#
# Environment: PYTHON (default: python3). Exit code 0 if each change is refused with the expected exit code.
cd "$(dirname "$0")" || exit 2
PYTHON=${PYTHON:-python3}
budget() { "$PYTHON" -I budget.py quiet "$@" 2>&1; }
budget > /dev/null || { echo "budget.py fails without a change"; exit 2; }
accepted=0
count=0

# expect CODE TEXT CHANGE REASON [ARGUMENT]
expect() {
  local out code line
  count=$((count + 1))
  out=$(budget "$3" ${5:+"$5"})
  code=$?
  line=$(grep -F -m 1 -- "$2" <<< "$out")
  if [ $code -eq "$1" ] && [ -n "$line" ]; then
    printf 'refused   %-15s %s\n' "$3" "${line#NO  }"
  else
    printf 'ACCEPTED  %-15s expected: %s (%s)\n' "$3" "$2" "$4"
    accepted=$((accepted + 1))
  fi
}
# changed NAME=VALUE LEMMA REASON
changed() { expect 1 "NO  [$2]" "$1" "$3"; }

changed H=1e-38       le:dist      "bands ten times larger: the neighbour is not 3.8e32 times longer"
changed H=1e-41       le:pass      "bands 100 times smaller: V_4 is not negligible at the depth H"
changed w=2e-6        le:dist      "neighbours twice longer: distortion"
changed xe=4e-5       le:pass      "smaller displacement at the exit: (e)"
changed G=41          le:pass      "less growth between two arrivals"
changed E=0.1         le:pass      "larger distortion exponent"
changed S=2.75        le:pass      "larger sum of D_i/(|a_i| D_j)"
changed tau7=-93      le:strip     "less contraction over seven steps"
changed detmax=4e-6   le:cone      "less contraction: curvature at age 2"
changed D4=2.5        le:grow      "critical orbits that grow less"
changed amin=5.7e-3   le:pass      "critical orbits closer to the fold"
changed logD0=48      le:grow      "a start that grows less"
changed detZ=1e-16    le:grow      "less contraction in Z: step P^4"
changed V4=1e-49      le:pass      "a less accurate critical orbit"
changed ratio=6.75e-29 le:thin      "children of the horseshoe that are thinner by 0.3 per cent"
changed LipA=1e11     le:thin      "tau less regular over A_0"
changed LBlo=4.7e-55  pr:tang      "a thinner family of leaves"
changed vhi=-0.64     le:speed     "speed closer to 0"
changed dpre=0.1      le:cone      "a past closer to the fold: the word is not constant"
changed kCmin=1.57    le:M         "smaller second derivative at the fold"
if [ -n "${1:-}" ]; then
  # a fact that is stronger than the output of the programs
  expect 2 "LOG: xe = 0.000053" xe=5.3e-5 "a displacement at the exit that the program does not prove" "log=$1"
  expect 2 "LOG: D4 = 3.46" D4=3.46 "a growth of the critical orbits that the program does not prove" "log=$1"
fi
echo "$count changes, $((count - accepted)) refused, $accepted accepted"
[ $accepted -eq 0 ]
