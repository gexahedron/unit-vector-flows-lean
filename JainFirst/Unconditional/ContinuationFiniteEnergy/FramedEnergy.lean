module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

/-!
# Finite energy in the original restored continuation frame

The centre is the literal preglue, and need not solve the equation.  Its
longitudinal L² estimate is supplied by the two original exterior strips.
The positive weight of the same completed source then controls the actual
correction and its longitudinal derivative.  The fixed ambient readout
transfers this estimate to the physical map without changing the source,
the tube radius, the frame, or the weight.

The only recovery inputs are smoothness and the physical equation of that
same map, supplied by the two preceding actions.  Neither native-strip
membership nor finite energy of the desired map is an input.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationFiniteEnergy

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

omit [FiniteDimensional ℝ Amb] in
/-- Positive weight transfers the original preglue's longitudinal L² estimate
to the literal physical map of any regional state whose physical map is
smooth.  Smoothness of its coordinate is derived in the same tube. -/
theorem framedSection_physicalLongitudinal_memLp_two
    (hδ : 0 < δ) (b : StripW1p δ W.planes 4) (hb : b ∈ W.tube.region)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map b)) Floer.closedStrip)
    (hCentre : MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap centre) z (1, 0)) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap (W.tube.map b)) z (1, 0)) 2 ν := by
  have hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : X) W.tube.radius,
      A.readout (stripMap W.features z, x) = incl (W.tube.tube (z, x)) := by
    intro z hz x hx
    exact W.readout_tube z hz x (by simpa only [W.tube_radius] using hx)
  have hCoordinate := W.tube.continuation_value_smooth_of_physicalSmooth
    incl W.features W.features_smooth A.readout A.readout_smooth hRead hb hSmooth
  have hCentre' : MemLp
      (fun z ↦ fderiv ℝ (incl ∘ stripMap (W.tube.map 0)) z (1, 0)) 2 ν := by
    simpa only [W.centre_map] using hCentre
  exact W.tube.continuation_memLp_physicalLongitudinal_anchored_two hδ b hb hCoordinate
    W.features W.features_smooth A.readout A.readout_smooth incl hRead
    (max 0 A.jetBound) (le_max_left _ _)
    (fun z hz ↦ (W.features_deriv_le hz).trans (le_max_right _ _)) hCentre'

variable [I.Boundaryless]

/-- The literal original continuation energy density is integrable.  The
normalization and the exact end collars concern the original geometric
datum; the L² premise concerns only its already constructed preglue. -/
theorem framedSection_finiteEnergy
    (normalize : Amb → M) {O : Set Amb} (hO : IsOpen O)
    (hNormalize : ContMDiffOn 𝓘(ℝ, Amb) I ∞ normalize O)
    (hImage : range incl ⊆ O) (hLeft : LeftInverse normalize incl)
    {Pminus Pplus : StripData form}
    (hNeg : K.ExactOnStripData Pminus (Iic 0))
    (hPos : K.ExactOnStripData Pplus (Ici 1))
    (hδ : 0 < δ) (b : StripW1p δ W.planes 4) (hb : b ∈ W.tube.region)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map b)) Floer.closedStrip)
    (hEquation : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap (W.tube.map b)) z (1, 0) +
        K.complexStructure.tangentEndomorphism (z, stripMap (W.tube.map b) z)
          (continuationTimeDerivative K (W.tube.map b) z) = 0)
    (hCentre : MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap centre) z (1, 0)) 2 ν) :
    IntegrableOn (continuationDensity K (W.tube.map b)) Floer.openStrip := by
  exact ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp
    K incl normalize hO hNormalize hImage hLeft hNeg hPos (W.tube.map b) hSmooth hEquation
    (framedSection_physicalLongitudinal_memLp_two W hδ b hb hSmooth hCentre)

/-- The actual smooth ambient embedding supplies its own tubular
normalization.  Thus finite energy has no additional normalizer or
target-compactness premise, for either the compact or moving target. -/
theorem framedSection_finiteEnergy_of_exactEnds
    {Pminus Pplus : StripData form}
    (hNeg : K.ExactOnStripData Pminus (Iic 0))
    (hPos : K.ExactOnStripData Pplus (Ici 1))
    (hδ : 0 < δ) (b : StripW1p δ W.planes 4) (hb : b ∈ W.tube.region)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map b)) Floer.closedStrip)
    (hEquation : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap (W.tube.map b)) z (1, 0) +
        K.complexStructure.tangentEndomorphism (z, stripMap (W.tube.map b) z)
          (continuationTimeDerivative K (W.tube.map b) z) = 0)
    (hCentre : MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap centre) z (1, 0)) 2 ν) :
    IntegrableOn (continuationDensity K (W.tube.map b)) Floer.openStrip := by
  let _ : Nonempty M := ⟨centre (chordStart, chordStart)⟩
  obtain ⟨O, hO, hImage, _, normalize, hNormalize, hLeft⟩ :=
    incl.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  exact framedSection_finiteEnergy W normalize hO hNormalize hImage hLeft hNeg hPos
    hδ b hb hSmooth hEquation hCentre

end JainFirst.Unconditional.ContinuationFiniteEnergy
