-- Ported from leanprover/cslib, file `Cslib/Tactic/Membership.lean`, commit `8279282593a9c0903f6632ff173309b06808747f`.
-- License: Apache License 2.0 (see MonotoneRealSat/Ext/LICENSE-cslib-Apache-2.0.txt). Modifications for Lean 4.37.0 /
-- Mathlib v4.37.0: import paths `Cslib.`/`CslibFrontier.` -> `MonotoneRealSat.Ext.Cslib.`/`MonotoneRealSat.Ext.CslibFrontier.`;
-- any other change is marked `-- PORT:`. Declarations unchanged.
/-
Copyright (c) 2025 Thomas Waring. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Waring
-/

module

public import Mathlib.Data.Finset.Image -- shake: keep
public import Mathlib.Data.Finset.Insert -- shake: keep
public import Mathlib.Data.Finset.SDiff -- shake: keep

/-! # Membership annotations -/

public section

namespace Cslib

attribute [membership =] Finset.mem_singleton Finset.mem_union Finset.mem_inter Finset.mem_sdiff
  Finset.mem_insert Finset.mem_image Finset.mem_coe
attribute [membership .] Finset.mem_of_subset Finset.mem_image_of_mem Finset.mem_insert_self
  Finset.mem_insert_of_mem Finset.mem_image_of_mem Finset.notMem_empty

attribute [membership =] Set.mem_singleton_iff Set.mem_union Set.mem_inter_iff Set.mem_sdiff
attribute [membership .] Set.mem_image_of_mem Set.notMem_empty Set.mem_of_subset_of_mem

end Cslib
