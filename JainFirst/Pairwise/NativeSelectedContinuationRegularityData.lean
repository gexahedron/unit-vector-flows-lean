module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsReconstruction

/-!
# Regularity in the original continuation atlas

The chart below retains the original full end paths, moving boundary supports,
and the exact pullbacks of their tangent planes. Its section is the literal
weighted physical continuation section, certified by the coefficient record.
Its zero homeomorphism retains the parameter and the whole physical map.

A regular solution carries this actual chart and its represented state. We do
not identify derivatives in independently selected charts by a mere topological
homeomorphism. The selected witness is available to downstream native counts.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
  NativeSelectedContinuationFredholm

set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}

/-- One actual native continuation chart, before any regular parameter is
selected. All geometric domains, full ends and coefficient readouts are fixed
together with the same section and the same original Hilbert family. -/
structure RetainedNativeChart
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lower upper : ChordInterval → Set M)
    (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M)) where
  centreParameter : Λ
  centre : ContinuationStrip (family.data centreParameter) lower upper input output
  planes : Bool → ℝ → Submodule ℝ E
  tube : SpatialStripTube I (M := M) δ planes
  sectionMap : StripW1p δ planes 4 × Λ → StripLp (E := E) 4
  stateLinearization : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4
  parameterLinearization : Λ →L[ℝ] StripLp (E := E) 4
  centre_map : tube.map 0 = centre.map
  lower_support : ∀ t, (lowerBrane t).support = lower t
  upper_support : ∀ t, (upperBrane t).support = upper t
  full_ends : ∀ x t,
    tube.map x (chordStart, t) = output t ∧ tube.map x (chordFinish, t) = input t
  full_sides : ∀ x ∈ tube.region, ∀ s,
    tube.map x (stripParameter s, chordStart) ∈ lower (stripParameter s) ∧
    tube.map x (stripParameter s, chordFinish) ∈ upper (stripParameter s)
  lower_tangent : ∀ x ∈ tube.core, ∀ s v,
    tube.frame x (s, 0) v ∈ planes false s ↔
      (lowerBrane (stripParameter s)).TangentAt (stripMap (tube.map x) (s, 0)) v
  upper_tangent : ∀ x ∈ tube.core, ∀ s v,
    tube.frame x (s, 1) v ∈ planes true s ↔
      (upperBrane (stripParameter s)).TangentAt (stripMap (tube.map x) (s, 1)) v
  section_smooth : ContDiffOn ℝ ∞ sectionMap (tube.region ×ˢ (univ : Set Λ))
  centre_zero : sectionMap (0, centreParameter) = 0
  state_derivative : HasFDerivAt (fun x ↦ sectionMap (x, centreParameter)) stateLinearization 0
  joint_derivative : HasFDerivAt sectionMap
    (stateLinearization.coprod parameterLinearization) (0, centreParameter)
  state_fredholm : stateLinearization.IsFredholm
  joint_surjective : Surjective (stateLinearization.coprod parameterLinearization)
  coefficients : ContinuationSectionCoefficients (Z := Z)
    tube family centreParameter sectionMap stateLinearization
  physical_residual : ∀ x ∈ tube.core, ∀ a,
    sectionMap (x, a) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      tube.frame x z (continuationNativeResidual (family.data a) (tube.map x) z)
  core_of_native : ∀ x ∈ tube.region, ∀ a,
    ∀ v : ContinuationStrip (family.data a) lower upper input output,
      tube.map x = v.map → x ∈ tube.core
  stateDomain : Set (StripW1p δ planes 4 × Λ)
  nativeDomain : Set (Λ × C(Square, M))
  stateDomain_open : IsOpen stateDomain
  centre_mem_stateDomain : (0, centreParameter) ∈ stateDomain
  nativeDomain_open : IsOpen nativeDomain
  centre_mem_nativeDomain : (centreParameter, centre.map) ∈ nativeDomain
  zeroHomeomorph :
    {q : StripW1p δ planes 4 × Λ // q ∈ stateDomain ∧ sectionMap q = 0} ≃ₜ
      {q : Λ × C(Square, M) // q ∈ nativeDomain ∧
        ∃ v : ContinuationStrip (family.data q.1) lower upper input output, v.map = q.2}
  zeroHomeomorph_readout : ∀ q,
    (zeroHomeomorph q).val = (q.val.2, tube.map q.val.1)

/-- An actual native map is regular at the displayed parameter in an original
weighted chart. The represented state belongs to the smooth core, so the
stored physical residual and original boundary tangent readouts apply there.
The exact chart and state are retained as witnesses. The derivative at that
state is Fredholm with the same index as this chart's original centre. -/
def NativeRegularAt
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lower upper : ChordInterval → Set M)
    (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M)) (q : Λ × C(Square, M)) : Prop :=
  ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
    ∃ x : StripW1p δ C.planes 4,
      (x, q.1) ∈ C.stateDomain ∧ x ∈ C.tube.core ∧ C.tube.map x = q.2 ∧
      C.sectionMap (x, q.1) = 0 ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, q.1)) x).IsFredholm ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, q.1)) x).index = C.stateLinearization.index ∧
      Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y, q.1)) x)

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
