#!/bin/bash
# Independent check with CAPD 6.1 of the nine covering relations (boxes_rev4.txt).
# All seven source boxes; each log must end with VERDICT PROVED.
set -euo pipefail
cd "$(dirname "$0")"
bash build.sh
for v in 0 1 2 3 4 5 6; do ./ym_cover $v 8 30 20 < boxes_rev4.txt > box$v.log & done
wait
grep -H VERDICT box*.log
