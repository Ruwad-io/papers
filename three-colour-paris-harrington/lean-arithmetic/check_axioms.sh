#!/bin/bash
# Checks that every constant of the package uses only propext, Classical.choice, Quot.sound
# (no sorry, no axiom). Imports each module that no other module imports.
cd "$(dirname "$0")" || exit 1
PKG=ArithmeticProofs
tmp=$(mktemp -d); bad=0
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
      if (\`$PKG).isPrefixOf (env.header.moduleNames.getD idx.toNat .anonymous) then
        for a in (← liftCoreM (Lean.collectAxioms nm)) do
          unless a == \`\`propext || a == \`\`Classical.choice || a == \`\`Quot.sound do
            bad := bad.push nm
  if bad.isEmpty then logInfo m!"OK $m" else logError m!"BAD $m {bad.toList.eraseDups}"
LEAN
  out=$(lake env lean "$tmp/C.lean" 2>&1 | tail -1); echo "$out"
  case "$out" in *OK*) ;; *) bad=1;; esac
done
exit $bad
