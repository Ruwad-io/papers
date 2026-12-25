/-
Ported from github.com/openai/math, file lean/OAI/Analysis/LienardCycles/Main.lean,
commit d8a83e95f2784780115951f4e26343f0de305676 (14 Dec 2026), Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Original authors: the openai/math contributors.
Modified for Lean 4.37.0 / Mathlib v4.37.0: module path prefixed with `EffectiveBautin.`
(namespace `OAI` unchanged); any further changes are marked `-- PORT:`.
-/
import EffectiveBautin.OAI.Analysis.LienardCycles.SharpCycles

set_option linter.mathlibStandardSet false -- PORT: silence the Mathlib style linters enabled by this project

namespace OAI

open scoped Topology NNReal ContDiff Manifold
open Filter Set
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ContDiff
open scoped Topology ENNReal
open Set Filter MeasureTheory
open Set Filter Asymptotics
open Set Filter Metric
open scoped Topology NNReal
open scoped Topology
open scoped Topology ContDiff
open Set Filter
open scoped Topology ContDiff NNReal

namespace QuinticLienard
theorem main :
    (∀ F : Polynomial ℝ, F.degree ≤ 5 → {C : Set Plane | IsLimitCycle F C}.encard ≤ 2) ∧
    (∃ F : Polynomial ℝ, F.degree ≤ 5 ∧ {C : Set Plane | IsLimitCycle F C}.encard = 2) :=
  ⟨upper_bound,Sharpness.sharpness⟩
end QuinticLienard

end OAI

#print axioms OAI.QuinticLienard.main -- PORT: axiom check added
