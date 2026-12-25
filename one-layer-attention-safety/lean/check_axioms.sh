#!/bin/bash
# Checks that every constant of the package uses only propext, Classical.choice, Quot.sound
# (no sorry, no axiom).
cd "$(dirname "$0")" || exit 1
PKG=OneLayerAttention
tmp=$(mktemp -d); bad=0
mods="OneLayerAttention.Basic OneLayerAttention.Gadget"
for m in $mods; do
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
exit $bad
