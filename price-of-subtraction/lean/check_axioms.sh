#!/bin/bash
# Checks that every constant of both libraries uses only propext, Classical.choice, Quot.sound
# (no sorry, no axiom). Imports each module that no other module of its library imports.
cd "$(dirname "$0")" || exit 1
tmp=$(mktemp -d); bad=0
for PKG in BoundedCoefficients MinkowskiSummands; do
mods=$(find $PKG -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
imported=$(grep -rhoE "^(public |meta |private )*import (all )?$PKG\.[A-Za-z0-9_.]+" $PKG | awk '{print $NF}' | sort -u)
for m in $(comm -23 <(echo "$mods") <(echo "$imported")); do
  cat > "$tmp/C.lean" <<LEAN
import Lean
import $m
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (nm, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? nm then
      if (\`$PKG).isPrefixOf env.header.moduleNames[idx.toNat]! then
        for a in (← liftCoreM (Lean.collectAxioms nm)) do
          unless a == \`\`propext || a == \`\`Classical.choice || a == \`\`Quot.sound do
            bad := bad.push nm
  if bad.isEmpty then logInfo m!"OK $m" else logError m!"BAD $m {bad.toList.eraseDups}"
LEAN
  out=$(lake env lean "$tmp/C.lean" 2>&1 | tail -1); echo "$out"
  case "$out" in *OK*) ;; *) bad=1;; esac
done
done
exit $bad
