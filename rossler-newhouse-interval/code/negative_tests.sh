#!/usr/bin/env bash
# Negative tests: false statements, false inputs and constants that are too strong. Every program must refuse, and for the right
# reason: the exit code must not be 0, and the message must contain the expected text.
#
#   WORK=folder ./negative_tests.sh       after run_quick.sh or run_all.sh has filled WORK; both call this script
#
# Arguments of the form name=value replace a constant of the article (see facts/src/claims.rs).
# Output: WORK/out/negative.txt with one line per test. Exit code 1 if one of the tests is not refused as expected.
. "$(dirname "$0")/common.sh"
bin=$WORK/target/release
T=$WORK/negative
rm -rf "$T"
mkdir -p "$T/results"
cd "$WORK"
count=0

# refused NAME EXPECTED COMMAND...    starts one test in the background, at most N at the same time
refused() {
  count=$((count + 1))
  local id; id=$(printf '%02d' $count)
  while [ "$(jobs -rp | wc -l)" -ge "$N" ]; do sleep 0.05; done
  verdict "$T/results/$id" "$@" &
}
verdict() {
  local file=$1 name=$2 expected=$3 code=0
  shift 3
  "$@" > "$file.log" 2>&1 || code=$?
  local line; line=$(grep -F -m 1 -- "$expected" "$file.log" || true)
  if [ "$code" -ne 0 ] && [ -n "$line" ]; then
    echo "refused      $name: ${line#NOT PROVED: }" > "$file"
  else
    echo "NOT REFUSED  $name (exit code $code, expected: $expected): $(tail -n 1 "$file.log")" > "$file"
  fi
}

# Changed copies of the inputs. link FOLDER: a folder in T with links to the files of WORK/FOLDER
link() { mkdir -p "$T/$2"; for f in "$WORK/$1"/*; do ln -sf "$f" "$T/$2/"; done; }
# change FILE COPY AWK-PROGRAM
change() { rm -f "$2"; awk "$3" "$1" > "$2"; }

graph() { local cells=$1 zone=$2; shift 2; "$bin/graph" "$cells" det "$zone" "$(mktemp "$T/words.XXXXXX")" "$@"; }
passages() { "$bin/passages" cells det $ZONE "$@"; }
edges() { "$bin/edges" cells det out/words.txt lines $H $RHO $GROWTH "$@"; }
thin() { local sep=$1; shift; "$bin/thin" check cells det "$sep" "$@"; }

echo "   inputs with one error"
# cell 8000 is in part 5
link cells cells-missing; change cells/part_5.txt "$T/cells-missing/part_5.txt" '$1!=8000'
refused "a cell is missing" "cell 8000 missing" graph "$T/cells-missing" $ZONE
link cells cells-twice; change cells/part_5.txt "$T/cells-twice/part_5.txt" '{print} $1==8000'
refused "a cell occurs twice" "cell 8000 twice" graph "$T/cells-twice" $ZONE
link cells cells-fail; change cells/part_5.txt "$T/cells-fail/part_5.txt" '$1==8000{print $1,"FAIL";next} {print}'
refused "the integration of a cell has failed" "bad line 8000 FAIL" graph "$T/cells-fail" $ZONE
link cells cells-shift; change cells/part_5.txt "$T/cells-shift/part_5.txt" '$1==8000{$7+=0.01;$8+=0.01} {print}'
refused "the enclosure of a on one cell is shifted by 0.01" "empty interval" graph "$T/cells-shift" $ZONE
cp out/words.txt.g "$T/words-missing.g"; change out/words.txt "$T/words-missing" 'NR!=17'
refused "a word is missing in the list" "(F3) list of the 40 words: 39 words" passages "$T/words-missing" lines $H $RHO
cp out/words.txt.g "$T/words-shift.g"; change out/words.txt "$T/words-shift" '$1=="LLLLRLL"{$2+=0.001;$3+=0.001} {print}'
refused "the interval I_W of one word is shifted" "(F5) LLLLRLL: s_W is in the interval I_W" passages "$T/words-shift" lines $H $RHO
link lines lines-missing; rm "$T/lines-missing/RLLRLRL.txt"
refused "the orbit of one word is missing" "RLLRLRL.txt: No such file" passages out/words.txt "$T/lines-missing" $H $RHO
link lines lines-row; change lines/RLLRLRL.txt "$T/lines-row/RLLRLRL.txt" '$1!=200'
refused "one row of an orbit is missing" "row 200 missing" passages out/words.txt "$T/lines-row" $H $RHO
link lines lines-value
change lines/RLLRLRL.txt "$T/lines-value/RLLRLRL.txt" '$1==200{$2=sprintf("%.17e",$2+3e-6)} {print}'
refused "one value of an orbit is changed by 3e-6" "RLLRLRL, step 199: y is not in the enclosure" \
  passages out/words.txt "$T/lines-value" $H $RHO
change sep.txt "$T/sep-missing" 'NR!=300'
refused "a line of the output of sep is missing" "(F10) the line of the output of sep belongs" thin "$T/sep-missing"
change sep.txt "$T/sep-short" 'NR!=600'
refused "the last line of the output of sep is missing" "(F10) one line for each piece" thin "$T/sep-short"
change sep.txt "$T/sep-sign" 'NR==300{t=$3;$3=-$4;$4=-t} {print}'
refused "the distance F changes its sign on one piece" "(F10) the distance has a constant sign" thin "$T/sep-sign"

echo "   parameters that are not possible"
# Z = {|y - C| <= t}. The numbers t differ from 0.1 by a multiple of the width of a cell.
refused "smaller zone, t = 0.0902" "(F2) |A| outside Z" graph cells 0.090234375
refused "zone t = 0.0512, with |A| >= 0.08 instead of 0.156" "(F4) growth to any time" graph cells 0.051171875 factor_outside=0.08
refused "H = 1e-41" "no exit age for the depth" passages out/words.txt lines 1e-41 $RHO
refused "rho = 0.05" "(F6)" passages out/words.txt lines $H 0.05

echo "   statements that are false or too strong"
refused "the sign of A is reversed" "(F2) A < 0 on the left of C" graph cells $ZONE side=-1
refused "(F1) with -10.57 instead of -10.5750" "(F1) abscissas of P(T)" graph cells $ZONE image_left=-10.57
refused "(F1) with 1.86 instead of 1.87" "(F1) |D^2 Y(v,v)| in the cone" graph cells $ZONE second_y=1.86
refused "(F1) with det DP > 1.05e-17" "(F1) ln det DP, lower bound" graph cells $ZONE det_min=1.05e-17
refused "(F2) with 2.2e-6 instead of 2.3e-6" "(F2) slope of an image" graph cells $ZONE slope=2.2e-6
refused "(F3) with 39 words" "(F3) there are 40 words" graph cells $ZONE words=39
refused "(F3) with 0.39 instead of 0.38" "(F3) distance of the preimages to C" graph cells $ZONE word_distance=0.39
refused "(F4) with 1.76 instead of 1.7575" "(F4) growth to the arrival" graph cells $ZONE growth_arrival=1.76
refused "(F4) with the rate 1.2 instead of 1.1501" "(F4) growth to any time" graph cells $ZONE rate=1.2
refused "(F5) with a fold at -6.738713871" "|y_W - C|" passages out/words.txt lines $H $RHO fold=-6.738713871
refused "(F5) with |a_j| >= 5.9e-3" "(F5) |a_j|" passages out/words.txt lines $H $RHO orbit_factor=5.9e-3
refused "(F6) with exit ages <= 430" "(F6) exit ages <= 431" passages out/words.txt lines $H $RHO exit_age=430
refused "(F6) with 43.4 instead of 43.39" "(F6) growth, with kappa in" passages out/words.txt lines $H $RHO growth_rounded=43.4
refused "(F6) with 2.6 instead of 2.62" "(F6) sum of D_i" passages out/words.txt lines $H $RHO sum=2.6
refused "(F7) with the depths [H, 1.05 H]" "(F7)" edges edge=1.05
refused "(F8) with the age 263" "(F8) j0 = 264" edges start_age=263
refused "(F8) with 0.38 instead of 0.4" "(F8) D_i / D_j0" edges start_quotient=0.38
refused "(F8) with e^0.039 instead of e^0.04" "(F8) exponent E at the age j0" edges start_exponent=0.039
refused "(F9) with lambda_s > -1.28e-14" "(F9) lambda_s" thin sep.txt lambda_s_min=-1.28e-14
refused "(F9) with lambda_u < -2.4039602" "(F9) lambda_u" thin sep.txt lambda_u_max=-2.4039602
refused "(F9) with 0.82 instead of 0.83" "(F9) cone of the stable direction" thin sep.txt stable_slope=0.82
refused "(F10) with A0 shifted by 0.02" "(F10) ends of A0" thin sep.txt shift=0.02
refused "(F10) with 6.81e-29 instead of 6.769e-29" "(F10) quotient child/gap" thin sep.txt quotient=6.81e-29
refused "(F11) with [-0.6990, -0.6575]" "(F11) speed" edges speed_min=-0.6990
refused "(F11) with the opposite sign" "(F11) speed" edges speed_min=0.6575 speed_max=0.6993
refused "(F11) with 2.5e-6 instead of 2.9e-6" "(F11) terms with n > 28" edges speed_tail=2.5e-6
wait

cat "$T"/results/?? | sed "s|$T/||g; s|$WORK/||g" > "$OUT/negative.txt"
sed 's/^/   /' "$OUT/negative.txt" | cut -c1-170
refusals=$(grep -c '^refused ' "$OUT/negative.txt" || true)
echo "   $refusals of $count false statements refused for the expected reason"
if [ "$refusals" -ne "$count" ]; then echo "NEGATIVE TESTS FAILED" >&2; exit 1; fi

echo "   changed constants in the inequalities of the text"
if ! "$CODE/budget/budget_tests.sh" "$WORK/programs.txt" > "$OUT/budget_tests.txt"; then
  grep -v '^refused' "$OUT/budget_tests.txt" >&2
  echo "NEGATIVE TESTS FAILED" >&2
  exit 1
fi
echo "   $(tail -n 1 "$OUT/budget_tests.txt")"
