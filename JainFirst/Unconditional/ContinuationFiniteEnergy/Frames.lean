module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored

/-!
# Finite energy in the original continuation preglue frame

The original positive weighted completion controls the displacement and its
longitudinal derivative in unweighted L². The fixed nonlinear physical readout
then transfers the actual centre's L² longitudinal velocity to the literal
restored map. This argument uses the entire original coordinate region and does
not replace the off-shell preglue by a native solution chart.

Physical smoothness and the original continuation equation imply integrability
of the genuine continuation density. The centre-L² input is an intermediate
analytic fact about the supplied original preglue, discharged separately by its
two native pieces and its compact splice window. No energy or native-strip
membership of the desired restored map is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationFiniteEnergy

open Floer NativeInterface.V2 JainFirst.Analysis
open ContinuationBreakingFrames

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "ds" => ((1, 0) : Point)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}

/-- Positive original weight and the literal original centre's L² velocity
give L² longitudinal velocity for every physically smooth map in the full
retained coordinate region. The original tube, radius and state are unchanged. -/
theorem framed_longitudinal_memLp_two
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (hδ : 0 < δ)
    (hCentre : MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap centre) z ds) 2 ν)
    (x : StripW1p δ W.planes 4) (hx : x ∈ W.tube.region)
    (hsmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap (W.tube.map x)) Floer.closedStrip) :
    MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap (W.tube.map x)) z ds) 2 ν := by
  have hRead : ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : X) W.tube.radius,
      A.readout (stripMap W.features z, v) = incl (W.tube.tube (z, v)) := by
    intro z hz v hv
    exact W.readout_tube z hz v (W.tube_radius ▸ hv)
  have hξ := W.tube.continuation_value_smooth_of_physicalSmooth incl W.features
    W.features_smooth A.readout A.readout_smooth hRead hx hsmooth
  have hCentre' : MemLp
      (fun z ↦ fderiv ℝ (incl ∘ stripMap (W.tube.map 0)) z ds) 2 ν := by
    simpa only [W.centre_map] using hCentre
  exact W.tube.continuation_memLp_physicalLongitudinal_anchored_two hδ x hx hξ
    W.features W.features_smooth A.readout A.readout_smooth incl hRead
    (max 0 A.jetBound) (le_max_left _ _)
    (fun z hz ↦ (W.features_deriv_le hz).trans (le_max_right _ _)) hCentre'

variable [I.Boundaryless]

/-- The same restored physical map has finite original continuation energy.
Only its physical smoothness and equation are recovery inputs; the exact
original end collars bound the geometric density on its compact image. -/
theorem framed_finiteEnergy
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (hδ : 0 < δ)
    (normalize : Amb → M) {O : Set Amb} (hO : IsOpen O)
    (hNormalize : ContMDiffOn 𝓘(ℝ, Amb) I ∞ normalize O)
    (hImage : range incl ⊆ O) (hLeft : LeftInverse normalize incl)
    {Pminus Pplus : StripData form}
    (hNeg : K.ExactOnStripData Pminus (Iic 0))
    (hPos : K.ExactOnStripData Pplus (Ici 1))
    (hCentre : MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap centre) z ds) 2 ν)
    (x : StripW1p δ W.planes 4) (hx : x ∈ W.tube.region)
    (hsmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap (W.tube.map x)) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip,
      continuationNativeResidual K (W.tube.map x) z = 0) :
    IntegrableOn (continuationDensity K (W.tube.map x)) Floer.openStrip := by
  exact ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp
    K incl normalize hO hNormalize hImage hLeft hNeg hPos (W.tube.map x)
    hsmooth hEq (framed_longitudinal_memLp_two W hδ hCentre x hx hsmooth)

end JainFirst.Unconditional.ContinuationFiniteEnergy
