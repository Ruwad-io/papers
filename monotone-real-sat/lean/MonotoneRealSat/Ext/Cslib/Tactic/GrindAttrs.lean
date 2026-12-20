-- Ported from leanprover/cslib, file `Cslib/Tactic/GrindAttrs.lean`, commit `8279282593a9c0903f6632ff173309b06808747f`.
-- License: Apache License 2.0 (see MonotoneRealSat/Ext/LICENSE-cslib-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `Cslib.`/`CslibFrontier.` -> `MonotoneRealSat.Ext.Cslib.`/`MonotoneRealSat.Ext.CslibFrontier.`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
/-
Copyright (c) 2026 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/

module

public import Lean.Meta.Tactic.Grind.RegisterCommand

/-! # CSLib grind sets

This module registers custom grind sets in CSLib.
-/

@[expose] public section

namespace Cslib.Logic.Modal

/--
The `modal` grind set is designed to quickly resolve goals that can be derived from modal reasoning
without unfolding the underlying Lean semantics of satisfaction for modalities. Use this in
combination with modal axioms for more powerful proof search. -/
register_grind_attr modal

end Cslib.Logic.Modal
