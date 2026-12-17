module

public import JainFirst.Unconditional.CompactCompositionInverse.Covariance
public import JainFirst.Unconditional.CompactCompositionInverse.Slope

/-! Both inverse frame fields preserve the translated boundary traces on a physical overlap. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (stripFibreJetField)

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError JainFirst.Native.StripAnalysis
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance overlapTracesFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance overlapTracesJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance overlapTracesJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

variable {K : ContinuationData form}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {componentLower componentUpper : ChordInterval → Set M}
  {componentLowerBrane componentUpperBrane : ChordInterval → BraneData I M}
  {componentInput componentOutput : C(ChordInterval, M)}

variable {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    componentLower componentUpper componentLowerBrane componentUpperBrane componentInput componentOutput}
    {x : StripW1p δ C.planes 4}
    (A : FixedCoefficients incl F) (g : ChartReadoutGeometry incl C)
    (hx : x ∈ C.tube.core)
    {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

include hx

theorem shifted_lower_planes (b s : ℝ)
    (hPoint : stripMap (C.tube.map x) ((s,0)+(b,0)) = stripMap centre (s,0))
    (hSame : componentLowerBrane (stripParameter (s+b)) = lowerBrane (stripParameter s)) :
    MapsTo (componentToPreglueReadout A g W x b (s,0))
      (shiftedStripPlanes C.planes b false s) (W.planes false s) ∧
    MapsTo (preglueToComponentReadout A g W x b (s,0))
      (W.planes false s) (shiftedStripPlanes C.planes b false s) := by
  have he : (s,(0 : ℝ))+(b,0) = (s+b,0) := Prod.ext rfl (add_zero _)
  have hz : (s,(0 : ℝ)) ∈ Floer.closedStrip := by
    change (0 : ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  have hr := C.tube.core_subset_region hx
  have hFrame := componentToPreglueReadout_eq_frames A g W hr b hz hPoint
  have hi := preglue_component_readout_inverse A g W hr b hz hPoint
  rw [he] at hFrame hPoint
  have hiff (v : E) : componentToPreglueReadout A g W x b (s,0) v ∈ W.planes false s ↔
      v ∈ shiftedStripPlanes C.planes b false s := by
    rw [hFrame]
    have hc := C.lower_tangent x hx (s+b) ((C.tube.frame x (s+b,0)).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply,hSame,hPoint] at hc
    have hw := W.lower_tangent 0 W.tube.zero_mem_core s ((C.tube.frame x (s+b,0)).symm v)
    rw [W.centre_map] at hw
    exact hw.trans hc.symm
  refine ⟨fun v hv ↦ (hiff v).2 hv,?_⟩
  intro v hv
  apply (hiff _).1
  rwa [(hi v).2]

theorem shifted_upper_planes (b s : ℝ)
    (hPoint : stripMap (C.tube.map x) ((s,1)+(b,0)) = stripMap centre (s,1))
    (hSame : componentUpperBrane (stripParameter (s+b)) = upperBrane (stripParameter s)) :
    MapsTo (componentToPreglueReadout A g W x b (s,1))
      (shiftedStripPlanes C.planes b true s) (W.planes true s) ∧
    MapsTo (preglueToComponentReadout A g W x b (s,1))
      (W.planes true s) (shiftedStripPlanes C.planes b true s) := by
  have he : (s,(1 : ℝ))+(b,0) = (s+b,1) := Prod.ext rfl (add_zero _)
  have hz : (s,(1 : ℝ)) ∈ Floer.closedStrip := by
    change (1 : ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  have hr := C.tube.core_subset_region hx
  have hFrame := componentToPreglueReadout_eq_frames A g W hr b hz hPoint
  have hi := preglue_component_readout_inverse A g W hr b hz hPoint
  rw [he] at hFrame hPoint
  have hiff (v : E) : componentToPreglueReadout A g W x b (s,1) v ∈ W.planes true s ↔
      v ∈ shiftedStripPlanes C.planes b true s := by
    rw [hFrame]
    have hc := C.upper_tangent x hx (s+b) ((C.tube.frame x (s+b,1)).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply,hSame,hPoint] at hc
    have hw := W.upper_tangent 0 W.tube.zero_mem_core s ((C.tube.frame x (s+b,1)).symm v)
    rw [W.centre_map] at hw
    exact hw.trans hc.symm
  refine ⟨fun v hv ↦ (hiff v).2 hv,?_⟩
  intro v hv
  apply (hiff _).1
  rwa [(hi v).2]

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
