module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalReadout
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients

/-! A chart readout on the compact square already supplies the physical
readout needed for changing frames. We do not extrapolate its injectivity
to the range of an arbitrary off-strip extension. Only the extension of
the bound is clamped, not the physical features or the tube. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M A X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

theorem physicalReadout_of_compact_features
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (S : SpatialStripTube I (M := M) δ P)
    (χ : C(Square,X)) (hχ : ContDiffOn ℝ ∞ (stripMap χ) closedStrip)
    (readout : X × E → A) (hr : ContDiff ℝ ∞ readout)
    (he : ∀ z ∈ closedStrip, ∀ v ∈ ball (0 : E) S.radius,
      readout (stripMap χ z,v) = i (S.tube (z,v)))
    (b : Point →ᵇ (X × (Point →L[ℝ] X)))
    (hb : ∀ z ∈ closedStrip,
      b z = (stripMap χ z, fderivWithin ℝ (stripMap χ) closedStrip z))
    (hi : ∀ q : Square, Injective (fiberDerivative readout (χ q,0))) :
    Nonempty (PhysicalReadout i S X) := by
  have hB (z : Point) (hz : z ∈ closedStrip) :
      ‖fderivWithin ℝ (stripMap χ) closedStrip z‖ ≤ ‖b‖ := by
    have h := (norm_snd_le (b z)).trans (BoundedContinuousFunction.norm_coe_le_norm b z)
    rwa [hb z hz] at h
  obtain ⟨b',_,hb',hmem⟩ := exists_nativeContinuationJetBackground χ hχ hB
  refine ⟨⟨stripMap χ,hχ,readout,hr,he,b',hb',?_⟩⟩
  intro p hp
  obtain ⟨q,hq⟩ := hmem p hp
  change Injective (fiberDerivative readout (p.1,0))
  rw [← hq]
  exact hi q

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.physicalReadout_of_compact_features' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physicalReadout_of_compact_features

end JainFirst.Unconditional.ContinuationActualIndexAttachment
