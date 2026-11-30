module

public import JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.Strip

/-!
# Reading tube coordinates on the measure space of raw jets

Transverse clamping extends the actual closed-strip reader to the whole real
plane. Since clamping is a retraction, the supremum norm and the admissible
region are unchanged. All represented smooth values are retained pointwise.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- The continuous transverse clamp to the closed-strip value domain. -/
def stripValueProjection : C(ℝ × ℝ, ClosedStripDomain) :=
  ⟨closedStripValuePoint, by unfold closedStripValuePoint; fun_prop⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "W" => StripW1p δ planes 4

namespace StripValueTube

variable (T : StripValueTube I (M := M) δ planes)

/-- The genuine tube value reader on the full raw-jet measure space. -/
def fullBoundedValue : W →L[ℝ] (ℝ × ℝ →ᵇ E) :=
  (BoundedContinuousFunction.compContinuousCLM E ℝ stripValueProjection).comp T.boundedValue

omit [IsManifold I ∞ M] in
theorem fullBoundedValue_apply (b : W) (z : ℝ × ℝ) :
    T.fullBoundedValue b z = T.value b (closedStripValuePoint z) := rfl

omit [IsManifold I ∞ M] in
theorem norm_fullBoundedValue (b : W) : ‖T.fullBoundedValue b‖ = ‖T.value b‖ := by
  have hnorm : ‖T.fullBoundedValue b‖ = ‖T.boundedValue b‖ := by
    apply le_antisymm
    · exact (T.boundedValue b).norm_compContinuous_le stripValueProjection
    · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      intro z
      have hz : closedStripValuePoint z.val = z :=
        Subtype.ext (closedStripValuePoint_coe z.property)
      simpa only [fullBoundedValue_apply, boundedValue_apply, hz] using
        (T.fullBoundedValue b).norm_coe_le_norm z.val
  exact hnorm.trans ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

omit [IsManifold I ∞ M] in
theorem region_eq_fullBoundedValue_preimage :
    T.region = T.fullBoundedValue ⁻¹' ball 0 T.radius := by
  ext b
  change ‖T.value b‖ < T.radius ↔ T.fullBoundedValue b ∈ ball 0 T.radius
  rw [mem_ball, dist_zero_right, norm_fullBoundedValue]

omit [IsManifold I ∞ M] in
/-- Every actual represented smooth jet is read pointwise on the closed strip. -/
theorem fullBoundedValue_smooth (ξ : ℝ × ℝ → E) (b : W)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict openStrip] stripJet δ ξ)
    {z : ℝ × ℝ} (hz : z ∈ closedStrip) : T.fullBoundedValue b z = ξ z := by
  rw [fullBoundedValue_apply, T.value_smooth ξ b hξ hjet, closedStripValuePoint_coe hz]

end StripValueTube
end JainFirst.NativeInterface.V2
