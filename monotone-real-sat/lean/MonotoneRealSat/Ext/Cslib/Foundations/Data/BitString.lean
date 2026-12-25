-- Ported from leanprover/cslib, file `Cslib/Foundations/Data/BitString.lean`, commit `8279282593a9c0903f6632ff173309b06808747f`.
-- License: Apache License 2.0 (see MonotoneRealSat/Ext/LICENSE-cslib-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `Cslib.`/`CslibFrontier.` -> `MonotoneRealSat.Ext.Cslib.`/`MonotoneRealSat.Ext.CslibFrontier.`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

public import MonotoneRealSat.Ext.Cslib.Init

/-!
# Fixed-length bit strings and Boolean functions

A bit string is indexed by its coordinates, so selecting or updating one bit uses the usual
functions on `Fin n → Bool`.
-/

@[expose] public section

namespace Cslib

/-- A string of `n` bits, indexed by its coordinates. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- A Boolean function of `n` input bits. -/
abbrev BooleanFunction (n : ℕ) : Type := BitString n → Bool

end Cslib
