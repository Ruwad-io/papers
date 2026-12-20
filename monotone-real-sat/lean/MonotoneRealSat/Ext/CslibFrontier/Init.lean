-- Ported from cslib-community/cslib-frontier, file `CslibFrontier/Init.lean`, commit `5c3fc421770550bd9898842685614968cb1199e8`.
-- License: Apache License 2.0 (see MonotoneRealSat/Ext/LICENSE-cslib-frontier-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `Cslib.`/`CslibFrontier.` -> `MonotoneRealSat.Ext.Cslib.`/`MonotoneRealSat.Ext.CslibFrontier.`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module  -- shake: keep-downstream, shake: keep-all
-- upstream: local-only (project root; every other module imports `Cslib.Init` through it)

public import MonotoneRealSat.Ext.Cslib.Init

/-!
# CslibFrontier.Init

Every module of this library transitively imports this file, which in turn publicly imports
`Cslib.Init`. This keeps the library under cslib's invariant that all modules publicly import
`Cslib.Init`, so that any module can be moved upstream unchanged (after rewriting the import
prefix `CslibFrontier.` to `Cslib.`).
-/
