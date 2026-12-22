#!/bin/sh
# Four damaged copies of the archive of witnesses; each must end with FAIL (exit code 1).
# Outputs are archived in negative-removed.txt, negative-shortened.txt, negative-moved.txt and negative-cone.txt.
#   removed: one file is deleted (the boxes no longer tile the rectangle)
#   shortened: the alpha-interval of one file is shortened (same)
#   moved:   the centre of one set is moved by 2^-9 (a covering relation fails)
#   cone:    the quadratic form of one set is divided by four (a cone condition fails)
f=$(ls witnesses-grid | sed -n 2001p)
for c in removed shortened moved cone; do
  d=damaged-grid; mkdir "$d"; cp witnesses-grid/*.txt "$d"/
  case $c in
    removed) rm "$d/$f" ;;
    shortened) awk 'NR==3 { $3 = $2 + 10 } { print }' "witnesses-grid/$f" > "$d/$f" ;;
    moved) awk 'NR==FNR { if ($1 == "sets") n = NR + 4; next } FNR==n { $1 = $1 + 2147483648 } { print }' "witnesses-grid/$f" "witnesses-grid/$f" > "$d/$f" ;;
    cone) awk 'NR==FNR { if ($1 == "sets") n = NR + 1; next } FNR==n { $28 = int($28 / 4); $29 = int($29 / 4); $30 = int($30 / 4) } { print }' "witnesses-grid/$f" "witnesses-grid/$f" > "$d/$f" ;;
  esac
  echo "damaged file: $f ($c)" > negative-$c.txt
  if cargo run --release --quiet -- verify-grid "$d" 19/20 24/25 3/10 37/100 >> negative-$c.txt; then echo "exit code 0" >> negative-$c.txt; else echo "exit code 1" >> negative-$c.txt; fi
  rm -r "$d"
done
