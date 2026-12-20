/-
Ported from github.com/openai/math, file lean/OAI/Analysis/LienardCycles/CharacteristicLimit.lean,
commit d8a83e95f2784780115951f4e26343f0de305676 (14 Dec 2026), Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Original authors: the openai/math contributors.
Modified for Lean 4.37.0 / Mathlib v4.37.0: module path prefixed with `EffectiveBautin.`
(namespace `OAI` unchanged); any further changes are marked `-- PORT:`.
-/
import EffectiveBautin.OAI.Analysis.LienardCycles.HeightLimits

set_option linter.mathlibStandardSet false -- PORT: silence the Mathlib style linters enabled by this project

namespace OAI

open Set Filter Metric
open scoped Topology NNReal ContDiff Manifold
open Filter Set
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ContDiff
open Set Filter MeasureTheory
open scoped Topology
open Set Filter
open scoped Topology ContDiff

namespace QuinticLienard.ReferenceCharacteristic
open QuadraticCoordinates
lemma D_tendsto_zero (z k : ℝ) :
    Tendsto (fun r => D ((z,k),r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (DN_analytic ((z,k),0)).continuousAt.tendsto.comp (model_tendsto z k)
  rw [DN_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (Hr_DN hr).symm
end QuinticLienard.ReferenceCharacteristic

end OAI
