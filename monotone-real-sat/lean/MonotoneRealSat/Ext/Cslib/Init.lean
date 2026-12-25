-- Ported from leanprover/cslib, file `Cslib/Init.lean`, commit `8279282593a9c0903f6632ff173309b06808747f`.
-- License: Apache License 2.0 (see MonotoneRealSat/Ext/LICENSE-cslib-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `Cslib.`/`CslibFrontier.` -> `MonotoneRealSat.Ext.Cslib.`/`MonotoneRealSat.Ext.CslibFrontier.`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
/-
Copyright (c) 2025 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module -- shake: keep-downstream, shake: keep-all

public import MonotoneRealSat.Ext.Cslib.Foundations.Lint.Basic
public import Batteries.Linter.Misc
public import Mathlib.Init
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import MonotoneRealSat.Ext.Cslib.Tactic.GrindAttrs
public import MonotoneRealSat.Ext.Cslib.Tactic.Membership

/-!
# CSLib Initialization

This is the root file in CSLib: it is imported by virtually *all* CSLib files.
For this reason, the imports of this file are carefully curated.

Similar to Mathlib.Init, this file imports linters that should be active by default
throughout the CSLib library.
-/
