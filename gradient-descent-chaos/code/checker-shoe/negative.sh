#!/bin/sh
# Three damaged copies of the chain of witnesses; each must end with FAIL (exit code 1).
# Outputs are archived in negative-removed.txt, negative-shortened.txt and negative-moved.txt.
f=$(ls witnesses-interval | sed -n 301p)
for c in removed shortened moved; do
  d=damaged-chain; mkdir "$d"; cp witnesses-interval/*.txt "$d"/
  case $c in
    removed) rm "$d/$f" ;;
    shortened) awk 'NR==3 { $3 = $2 + 10 } { print }' "witnesses-interval/$f" > "$d/$f" ;;
    moved) awk 'NR==FNR { if ($1 == "sets") n = NR + 21; next } FNR==n { $1 = $1 + 1073741824 } { print }' "witnesses-interval/$f" "witnesses-interval/$f" > "$d/$f" ;;
  esac
  echo "damaged file: $f ($c)" > negative-$c.txt
  if cargo run --release --quiet -- verify-all "$d" 19/20 24/25 >> negative-$c.txt; then echo "exit code 0" >> negative-$c.txt; else echo "exit code 1" >> negative-$c.txt; fi
  rm -r "$d"
done
