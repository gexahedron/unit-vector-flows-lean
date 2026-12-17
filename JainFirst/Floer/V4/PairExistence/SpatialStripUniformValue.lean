module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Floer.V4.PairExistence.StripTubeValueReader

/-! The actual value readers have a bound independent of the varying
brane trace planes and of the length of a splice. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

/-- The literal weighted Sobolev value bound is uniform over moving
trace spaces. It gives a uniform genuine nonlinear chart radius in the
completed norm once a common finite-dimensional fibre radius is known. -/
theorem exists_uniform_spatialStripTube_value_norm (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C > (0 : ℝ), ∀ (P : Bool → ℝ → Submodule ℝ E)
      (T : SpatialStripTube I (M := M) δ P), ‖T.fullBoundedValue‖ ≤ C := by
  obtain ⟨C,hC,hPoint⟩ := exists_growingStrip_value_bound (E := E) δ hδ
  refine ⟨C+1,by positivity,fun P T ↦ ?_⟩
  let W := StripW1p δ P 4
  let Q : Set W := {v | ‖T.fullBoundedValue v‖ ≤ (C+1)*‖v‖}
  have hClosed : IsClosed Q := isClosed_le (T.fullBoundedValue.continuous.norm)
    (continuous_const.mul continuous_norm)
  have hSub : range (representedInclusion δ P) ⊆ Q := by
    rintro _ ⟨u,rfl⟩
    let v := representedInclusion δ P u
    let ξ := u.val.1
    have hξ : ContDiffOn ℝ ∞ ξ closedStrip := u.property.1
    have hJet : (v.val : Point → E × E × E) =ᵐ[volume.restrict openStrip] stripJet δ ξ :=
      u.property.2
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity : 0 ≤ C+1) (norm_nonneg _))).2
    intro z
    rw [T.fullBoundedValue_apply,T.value_smooth ξ v hξ hJet]
    exact (hPoint ξ v.val (hξ.of_le (by simp)) hJet _ (closedStripValuePoint z).property).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    closure_minimal hSub hClosed (denseRange_representedInclusion δ P v)

end JainFirst.NativeInterface.V2.SpatialStripTube
