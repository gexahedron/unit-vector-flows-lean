module

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Native.BlockF2ClosedCore

public import JainFirst.Unconditional.CompactCompositionInverse.Uniform
public import JainFirst.Unconditional.CompactCompositionInverse.Translation
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
import all JainFirst.Unconditional.CompactCompositionInverse.Frozen
public import JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Exact covariance of an exterior model in the preglue frame before the relative perturbation. -/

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
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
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

local instance exteriorCovarianceFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance exteriorCovarianceJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance exteriorCovarianceJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

theorem exterior_covariance
    {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      componentLower componentUpper componentLowerBrane componentUpperBrane
      componentInput componentOutput}
    {x : StripW1p δ C.planes 4}
    (hω : form.IsNondegenerate) (A : FixedCoefficients incl F)
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    {a : HilbertParameters}
    (v : ContinuationStrip (family.data a) componentLower componentUpper
      componentInput componentOutput)
    (hMap : C.tube.map x = v.map) (hEnd : ContinuationStripFullEndJets v δ)
    {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane
      input output A centre)
    (D : ContinuationData form) (b : ℝ) {z : Point} (hz : z ∈ Floer.openStrip)
    (hGerm : (fun q ↦ stripMap (C.tube.map x) (q+(b,0))) =ᶠ[𝓝 z] stripMap (W.tube.map 0))
    (hD : AgreesAt D (family.data a) z (z+(b,0)))
    (j : E × E × E) :
    let Fwd := componentToPreglueReadout A g W x b
    let ξ := C.tube.fullBoundedValue x
    let Dcomponent := spatialCoefficientFirstJet
      (fun p ↦ C.coefficients.principal (a, p))
      (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background (z+(b,0)))
      (ξ (z+(b,0))) (fderivWithin ℝ ξ Floer.closedStrip (z+(b,0)) (0, 1))
    referenceJet W.tube D z (stripFibreJetField Fwd z j) = Fwd z (Dcomponent j) := by
  dsimp only
  let ξ := C.tube.fullBoundedValue x
  let η := fun _ : Point ↦ (0 : E)
  let Fwd := componentToPreglueReadout A g W x b
  let Az := pointFrozenStripData (family.data a) (z+(b,0))
  have hz' : z+(b,0) ∈ Floer.openStrip := by
    change (z+(b,0)).2 ∈ Ioo (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hClosed (q : Point) (hq : q ∈ Floer.closedStrip) : q+(b,0) ∈ Floer.closedStrip := by
    change (q+(b,0)).2 ∈ Icc (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  let gx := g.atNativeSolution hx v hMap hEnd
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hr := C.tube.core_subset_region hx
  have hξ : ContDiffOn ℝ ∞ (fun q ↦ ξ q) Floer.closedStrip := gx.coordinate_smooth
  have hη : ContDiffOn ℝ ∞ η Floer.closedStrip := contDiffOn_const
  have hBall (q : Point) (_hq : q ∈ Floer.closedStrip) : ξ q ∈ ball 0 C.tube.radius := by
    change C.tube.fullBoundedValue x q ∈ ball 0 C.tube.radius
    rw [C.tube.fullBoundedValue_apply]
    exact C.tube.value_ball hr _
  have hBallW (q : Point) (_hq : q ∈ Floer.closedStrip) : η q ∈ ball 0 W.tube.radius :=
    mem_ball_self W.tube.radius_pos
  have hZeroCoordinate (q : Point) :
      W.tube.fullBoundedValue (0 : StripW1p δ W.planes 4) q = 0 := by
    rw [_root_.map_zero]
    rfl
  have hTubeW (q : Point) (hq : q ∈ Floer.closedStrip) :
      W.tube.tube (q, η q) = stripMap (W.tube.map 0) q := by
    simpa only [hZeroCoordinate, η] using
      (W.tube.stripMap_eq_tube_fullBoundedValue W.tube.zero_mem_region hq).symm
  have hPhysical : (fun q ↦ C.tube.tube (q+(b,0), ξ (q+(b,0)))) =ᶠ[𝓝 z]
      fun q ↦ W.tube.tube (q, η q) := by
    filter_upwards [hGerm, stripClosed_mem_nhds hz] with q hq hqC
    rw [← C.tube.stripMap_eq_tube_fullBoundedValue hr (hClosed q hqC), hTubeW q hqC]
    exact hq
  obtain ⟨_, _, hAll⟩ :=
    exists_uniform_preglue_component_bounds_atNativeSolution
      (K := K) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output) A g hx v hMap hEnd
  obtain ⟨hFwd, _, _⟩ := hAll centre W b
  have hFD := ((hFwd z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hFrames : ∀ᶠ q in 𝓝 z, ∀ hq : q ∈ Floer.closedStrip,
      Fwd q = (W.tube.tube_frame q (η q) (hBallW q hq) : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (C.tube.tube_frame (q+(b,0)) (ξ (q+(b,0)))
          (hBall _ (hClosed q hq)) : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
    filter_upwards [hGerm] with q hq
    intro hqC
    have hPoint : stripMap (C.tube.map x) (q+(b,0)) = stripMap centre q := by
      simpa only [W.centre_map] using hq
    have hF := componentToPreglueReadout_eq_frames A g W hr b hqC hPoint
    have hFrameC := C.tube.frame_eq_tubeFrame_fullBoundedValue hr (hClosed q hqC) (hBall _ (hClosed q hqC))
    have hFrameW : (W.tube.frame 0 q : E ≃L[ℝ] E) =
        W.tube.tube_frame q 0 (hBallW q hqC) := by
      classical
      let e (a : E) : E ≃L[ℝ] E :=
        if ha : a ∈ ball 0 W.tube.radius then
          W.tube.tube_frame q a ha
        else ContinuousLinearEquiv.refl ℝ E
      have he (a : E) (ha : a ∈ ball 0 W.tube.radius) :
          e a = W.tube.tube_frame q a ha := by
        simp only [e, dite_eq_left ha]
      have hBall0 : W.tube.fullBoundedValue (0 : StripW1p δ W.planes 4) q ∈
          ball 0 W.tube.radius := by
        rw [hZeroCoordinate]
        exact hBallW q hqC
      rw [W.tube.frame_eq_tubeFrame_fullBoundedValue W.tube.zero_mem_region hqC hBall0,
        ← he _ hBall0, hZeroCoordinate, he 0 (hBallW q hqC)]
    rw [hFrameC,hFrameW] at hF
    exact hF
  have hZeroC : C.tube.shiftedPairResidual ξ Az (z+(b,0)) 0 = 0 := by
    change C.tube.shiftedPairResidual (C.tube.fullBoundedValue x) Az (z+(b,0)) 0 = 0
    rw [C.tube.shiftedPairResidual_fullBoundedValue_zero Az hx hz']
    change C.tube.frame x (z+(b,0))
      (stripResidual (pointFrozenStripData (family.data a) (z+(b,0))) (C.tube.map x) (z+(b,0))) = 0
    have hv : continuationNativeResidual (family.data a) v.map (z+(b,0)) = 0 := v.equation _ hz'
    rw [pointFrozenStripData_residual,hMap,hv,map_zero]
  have hZeroW : continuationNativeResidual D (W.tube.map 0) z = 0 := by
    apply nativeResidual_zero_of_shifted_germ (W.tube.map 0) v hz' _ (funext hD.1) hD.2
    simpa only [hMap] using hGerm.symm
  have hZeroW' : W.tube.shiftedPairResidual η Az z 0 = 0 := by
    simp only [SpatialStripTube.shiftedPairResidual, η, fderivWithin_const_apply,
      zero_apply, map_zero, zero_add]
    rw [frozen_zeroth W.tube hD,
      W.tube.continuationZerothResidualInFrame_eq_framed_origin D hz,hZeroW,map_zero]
  have hForward := C.tube.translated_first_jet W.tube Az ξ η b
    hω hξ hη hBall hBallW Fwd hz hFD hPhysical hFrames hZeroC hZeroW' j
  have hC := continuationCoefficientFirstJet_eq_pointFrozen
    C.coefficients a ξ hz' (hBall _ (hClosed z hzC)) j
  exact (frozen_jet W.tube hD _).trans (hForward.trans (congrArg (Fwd z) hC.symm))

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
