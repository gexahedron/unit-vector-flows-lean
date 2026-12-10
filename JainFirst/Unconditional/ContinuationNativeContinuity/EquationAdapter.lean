module

public import JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationNativeContinuity

/-!
# The original continuation readout on the entire regional source

This adapter consumes the equation-continuity producer, credited at PR #134,
proof head `ce64be11f681e2d7f4a14d503af8c8fc723df174`. It does not duplicate its
physical geometry. The producer's retained global background certificate gives
continuity of the original compactified features. Its actual source reader
theorem applies to any supplied original gauge with the same trace planes.

Consequently the universal regional evaluation required by the local-to-global
argument is proved for the coherent family's own gauges, on the whole original
coordinate region. No unrelated local ball has to contain the correction.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNativeContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2 ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {Q E H M Amb F : Type} [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : Q → C(Square, M)}
  (W : ∀ q : Q, FramedSectionAt K δ lower upper lowerBrane upperBrane input output A (centre q))

/-- The actual producer discharges regional evaluation for any originally
supplied source gauge. The background certificate belongs to the same retained
frame family; no gauge or frame is selected by this theorem. -/
theorem regionalReadoutContinuous_of_background
    {q₀ : Q} (G : ContinuousWeightedSourceGaugeFamily (fun q ↦ (W q).planes) q₀)
    (hδ : 0 ≤ δ) (hBackground : Continuous (equationJetBackground W)) :
    RegionalReadoutContinuous (fun q ↦ (W q).tube) G hδ := by
  let W' := fun q : G.neighborhood ↦ W q.val
  let g := fun q : G.neighborhood ↦
    ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap
  have hFeatures : Continuous (fun q : G.neighborhood ↦ (W' q).features) :=
    (continuous_features_of_equationJetBackground W hBackground).comp continuous_subtype_val
  have hValue : Continuous (equationValueReader W' g) :=
    continuous_actualSourceGaugeValues G (W q₀).tube hδ (fun q ↦ (W q.val).tube)
  exact continuous_familyNativeMap W' g hFeatures hValue
    (fun p : GaugeRegion (fun q ↦ (W q).tube) G hδ ↦ p.val.1)
    (continuous_fst.comp continuous_subtype_val)
    (fun p ↦ p.val.2) (continuous_snd.comp continuous_subtype_val)
    (fun p ↦ p.property)

/-- Full compact-open continuity of the same original restored maps follows
from the producer's physical background and the supplied coherent source
coordinates. The original parameter space is unchanged. -/
theorem continuous_nativeMap_of_background
    {P : Type} [TopologicalSpace P]
    (parameter : P → Q) (hParameter : Continuous parameter)
    (gauges : ∀ p, ContinuousWeightedSourceGaugeFamily
      (fun q ↦ (W q).planes) (parameter p))
    (hδ : 0 ≤ δ)
    (state : ∀ p : P, StripW1p δ (W (parameter p)).planes 4)
    (hRegional : ∀ p, state p ∈ (W (parameter p)).tube.region)
    (hCoordinates : SourceCoordinatesContinuous (planes := fun q ↦ (W q).planes)
      parameter hδ state gauges)
    (hBackground : Continuous (equationJetBackground W)) :
    Continuous (fun p ↦ (W (parameter p)).tube.map (state p)) :=
  continuous_nativeMap_of_sourceCoordinates (fun q ↦ (W q).tube)
    parameter hParameter gauges hδ state hRegional hCoordinates
    (fun p ↦ regionalReadoutContinuous_of_background W (gauges p) hδ hBackground)

end JainFirst.Unconditional.ContinuationNativeContinuity
