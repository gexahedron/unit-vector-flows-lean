module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
public import JainFirst.Pairwise.NativeRelativeContinuationSectionGaugeLocal
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# The moving reference gauge preserves the original frame

The relative gauge is the identity when the neck equals its reference neck.
Equality of the physical tube implies equality of its vertical differential
and inverse frame. This retains the supplied completed state, curved planes,
weight and full physical map for either direction of the round trip.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer NativeInterface.V2 Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- A gauge acting identically on the physical target leaves the original
inverse vertical frame unchanged on its whole completed coordinate region. -/
theorem identity_gauge_frame
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes)
    (g : ContinuationTubeGauge I (M := M))
    (hIdentity : ∀ q : Square, ∀ x : M, g.action q x = x)
    {b : StripW1p δ planes 4} (hb : b ∈ S.region)
    {z : Point} (hz : z ∈ closedStrip) :
    ((S.postcomposeContinuationGauge g).frame b z : E ≃L[ℝ] E) = S.frame b z := by
  let T := S.postcomposeContinuationGauge g
  have hbT : b ∈ T.region := hb
  change (T.frame b z : E ≃L[ℝ] E) = S.frame b z
  rw [T.frame_eq_tubeFrame hbT hz, S.frame_eq_tubeFrame hb hz]
  exact S.postcomposeContinuationGauge_frame_eq_of_identity g z (hIdentity _) _ _

local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "TargetOf(" d ")" => Pairwise.CobordismFixedBoundaryAmbient (d → UnitSphere)
local notation "ModelOf(" d ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (Floer.sphereProductModel d))
local notation "FibreOf(" d ")" => ((ℂ × (R² × R²)) × (d → R²))

/-- The exact relative moving frame at its reference neck is the supplied
frame, for both directions and every state in the original region. -/
theorem relative_frame_reference {R : ℝ} {hR : 0 < R}
    (W : Pairwise.NativeCylindricalTestWindow hR) (forward : Bool)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ FibreOf(D)}
    (S : SpatialStripTube ModelOf(D) (M := TargetOf(D)) δ planes)
    (T : ℝ) {b : StripW1p δ planes 4} (hb : b ∈ S.region)
    {z : Point} (hz : z ∈ closedStrip) :
    ((relativeMovingTube W forward S T T).frame b z : FibreOf(D) ≃L[ℝ] FibreOf(D)) =
      S.frame b z := by
  exact identity_gauge_frame S (relativeContinuationTubeGauge W forward T T)
    (fun q x ↦ sectionGaugeMotion_reference W forward T q x) hb hz

end JainFirst.Unconditional.RelativeIdentityRegularity
