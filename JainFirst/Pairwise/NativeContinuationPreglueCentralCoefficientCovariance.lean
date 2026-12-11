module

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Actual central coefficient covariance at the original continuation state

UNCOMPILED RESEARCH CANDIDATE.

The preglue agrees with the untranslated continuation component on its
actual central germ. The original C,x and the literal T.frames member
therefore have exact full first-jet covariance there. The preglue is
not assumed to solve the continuation equation globally. Its residual
vanishes only on this central region, by the original off-splice theorem.
The original coordinate state and the derivative of each actual readout
frame remain present in all four coefficient terms.
-/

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

set_option autoImplicit false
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

local instance centralCovarianceFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance centralCovarianceJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance centralCovarianceJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

variable {K : ContinuationData form}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}

omit [FiniteDimensional ℝ Amb] [I.Boundaryless] in
/-- The literal fixed preglue coefficients use the same point-frozen
Hamiltonian calculation. No equation for the centre is needed here. -/
private theorem preglueCoefficientFirstJet_eq_pointFrozen
    (A : FixedCoefficients incl F) {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {z : Point} (hz : z ∈ Floer.openStrip) (j : E × E × E) :
    spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0 j =
      W.tube.shiftedPairFirstJet (pointFrozenStripData K z) (fun _ : Point ↦ (0 : E)) z j := by
  let U := A.domain ×ˢ ball (0 : E) A.radius
  let q := W.background z
  have hU : IsOpen U := A.domain_open.prod isOpen_ball
  have hq : (q, (0 : E)) ∈ U :=
    ⟨A.backgroundSet_subset (W.background_mem z), mem_ball_self A.radius_pos⟩
  have hG := ((A.principal_smooth _ hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hFbase := ((A.zeroth_smooth _ hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hArg : DifferentiableAt ℝ (fun v : E ↦ (q, v)) 0 :=
    ((hasFDerivAt_const q 0).prodMk (hasFDerivAt_id 0)).differentiableAt
  have hF : DifferentiableAt ℝ (fun v : E ↦ A.zeroth (q, v)) 0 :=
    hFbase.comp 0 hArg
  have hPG : (fun v : E ↦ A.principal (q, v)) =ᶠ[𝓝 (0 : E)]
      W.tube.pairPrincipalInFrame (pointFrozenStripData K z) z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self A.radius_pos)] with v hv
    exact (W.principal_native z hz v hv).trans
      (pointFrozenStripData_principal W.tube K z v).symm
  have hPF : (fun v : E ↦ A.zeroth (q, v)) =ᶠ[𝓝 (0 : E)]
      W.tube.pairZerothResidualInFrame (pointFrozenStripData K z) z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self A.radius_pos)] with v hv
    exact (W.zeroth_native z hz v hv).trans
      (pointFrozenStripData_zeroth W.tube K z v).symm
  have h := W.tube.spatialCoefficientFirstJet_eq_shiftedPairFirstJet
    (pointFrozenStripData K z) (fun _ : Point ↦ (0 : E)) z
    A.principal A.zeroth q hG hF hPG hPF j
  simpa only [fderivWithin_const_apply, zero_apply] using h

variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {componentLower componentUpper : ChordInterval → Set M}
  {componentLowerBrane componentUpperBrane : ChordInterval → BraneData I M}
  {componentInput componentOutput : C(ChordInterval, M)}

/-- Both actual first-jet identities on a physical source germ. The two
residual zeros are proved from the original component equation and the
given local preglue residual, not from any global preglue solution. -/
private theorem componentPreglue_firstJet_covariance_of_germ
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
    (W : FramedSectionAt (family.data a) δ lower upper lowerBrane upperBrane
      input output A centre)
    {z : Point} (hz : z ∈ Floer.openStrip)
    (hGerm : stripMap (C.tube.map x) =ᶠ[𝓝 z] stripMap (W.tube.map 0))
    (hZeroW : continuationNativeResidual (family.data a) (W.tube.map 0) z = 0)
    (j : E × E × E) :
    let Fwd := componentToPreglueReadout A g W x 0
    let Rev := preglueToComponentReadout A g W x 0
    let ξ := C.tube.fullBoundedValue x
    let Dcomponent := spatialCoefficientFirstJet
      (fun p ↦ C.coefficients.principal (a, p))
      (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
      (ξ z) (fderivWithin ℝ ξ Floer.closedStrip z (0, 1))
    let Dpreglue := spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0
    Dpreglue (stripFibreJetField Fwd z j) = Fwd z (Dcomponent j) ∧
      Dcomponent (stripFibreJetField Rev z j) = Rev z (Dpreglue j) := by
  dsimp only
  let ξ := C.tube.fullBoundedValue x
  let η := fun _ : Point ↦ (0 : E)
  let Fwd := componentToPreglueReadout A g W x 0
  let Rev := preglueToComponentReadout A g W x 0
  let Az := pointFrozenStripData (family.data a) z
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
  have hPhysical : (fun q ↦ C.tube.tube (q, ξ q)) =ᶠ[𝓝 z]
      fun q ↦ W.tube.tube (q, η q) := by
    filter_upwards [hGerm, stripClosed_mem_nhds hz] with q hq hqC
    rw [← C.tube.stripMap_eq_tube_fullBoundedValue hr hqC, hTubeW q hqC]
    exact hq
  obtain ⟨_, _, hAll⟩ :=
    exists_uniform_preglue_component_bounds_atNativeSolution
      (K := family.data a) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output) A g hx v hMap hEnd
  obtain ⟨hFwd, hRev, _⟩ := hAll centre W 0
  have hFD := ((hFwd z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hRD := ((hRev z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hFrames : ∀ᶠ q in 𝓝 z, ∀ hq : q ∈ Floer.closedStrip,
      Fwd q = (W.tube.tube_frame q (η q) (hBallW q hq) : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (C.tube.tube_frame q (ξ q) (hBall q hq) : E ≃L[ℝ] E).symm.toContinuousLinearMap ∧
      Rev q = (C.tube.tube_frame q (ξ q) (hBall q hq) : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (W.tube.tube_frame q (η q) (hBallW q hq) : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
    filter_upwards [hGerm] with q hq
    intro hqC
    have hPoint : stripMap (C.tube.map x) (q + (0, 0)) = stripMap centre q := by
      change stripMap (C.tube.map x) (q + 0) = stripMap centre q
      simpa only [add_zero, W.centre_map] using hq
    have hF := componentToPreglueReadout_eq_frames A g W hr 0 hqC hPoint
    have hR := preglueToComponentReadout_eq_frames A g W hr 0 hqC hPoint
    have hFrameC := C.tube.frame_eq_tubeFrame_fullBoundedValue hr hqC (hBall q hqC)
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
    have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
    rw [hPairZero, add_zero, hFrameC, hFrameW] at hF hR
    simpa only [Fwd, Rev, η] using And.intro hF hR
  have hZeroC : C.tube.shiftedPairResidual ξ Az z 0 = 0 := by
    change C.tube.shiftedPairResidual (C.tube.fullBoundedValue x) Az z 0 = 0
    rw [C.tube.shiftedPairResidual_fullBoundedValue_zero Az hx hz]
    change C.tube.frame x z
      (stripResidual (pointFrozenStripData (family.data a) z) (C.tube.map x) z) = 0
    have hResidual : continuationNativeResidual (family.data a) v.map z = 0 :=
      v.equation z hz
    have hResidualC : continuationNativeResidual (family.data a) (C.tube.map x) z = 0 := by
      rw [hMap]
      exact hResidual
    rw [pointFrozenStripData_residual, hResidualC, map_zero]
  have hZeroW' : W.tube.shiftedPairResidual η Az z 0 = 0 := by
    simp only [SpatialStripTube.shiftedPairResidual, η, fderivWithin_const_apply,
      zero_apply, map_zero, zero_add]
    rw [pointFrozenStripData_zeroth,
      W.tube.continuationZerothResidualInFrame_eq_framed_origin (family.data a) hz,
      hZeroW, map_zero]
  have hForward := C.tube.shiftedPairFirstJet_intertwines_of_eventuallyEq W.tube Az ξ η
    hω hξ hη hBall hBallW Fwd hz hFD hPhysical
    (hFrames.mono (fun q hq hqC ↦ (hq hqC).1)) hZeroC hZeroW' j
  have hReverse := W.tube.shiftedPairFirstJet_intertwines_of_eventuallyEq C.tube Az η ξ
    hω hη hξ hBallW hBall Rev hz hRD hPhysical.symm
    (hFrames.mono (fun q hq hqC ↦ (hq hqC).2)) hZeroW' hZeroC j
  have hC (k : E × E × E) := continuationCoefficientFirstJet_eq_pointFrozen
    C.coefficients a ξ hz (hBall z hzC) k
  have hW (k : E × E × E) := preglueCoefficientFirstJet_eq_pointFrozen A W hz k
  exact ⟨(hW _).trans (hForward.trans (congrArg (Fwd z) (hC _).symm)),
    (hC _).trans (hReverse.trans (congrArg (Rev z) (hW _).symm))⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a : HilbertParameters} {P : StripData form} {L₀ L₁ : Set M}

/-- The exact full coefficient covariance on the original negative central
collar, in both directions. The continuation component is untranslated. -/
theorem negative_central_actualFirstJet_covariance
    {middle outer : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates P L₀ L₁ middle.val V}
    {w : ContinuationStrip (family.data a) lower upper input middle.val}
    {u : Strip P middle outer}
    {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      lower upper lowerBrane upperBrane input middle.val}
    {x : StripW1p δ C.planes 4}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (hEnd : ContinuationStripFullEndJets w δ)
    (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ Floer.openStrip) (hCentral : -(R / 2) + 1 < z.1)
    (j : E × E × E) :
    let W := T.frames R hR
    let Fwd := componentToPreglueReadout T.coefficients g W x 0
    let Rev := preglueToComponentReadout T.coefficients g W x 0
    let ξ := C.tube.fullBoundedValue x
    let Dcomponent := spatialCoefficientFirstJet
      (fun p ↦ C.coefficients.principal (a, p))
      (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
      (ξ z) (fderivWithin ℝ ξ Floer.closedStrip z (0, 1))
    let Dpreglue := spatialCoefficientFirstJet
      T.coefficients.principal T.coefficients.zeroth (W.background z) 0 0
    Dpreglue (stripFibreJetField Fwd z j) = Fwd z (Dcomponent j) ∧
      Dcomponent (stripFibreJetField Rev z j) = Rev z (Dpreglue j) := by
  exact componentPreglue_firstJet_covariance_of_germ hω T.coefficients g hx w hMap hEnd
    (T.frames R hR) hz
    (negative_central_framedCentre_eventuallyEq_component T hMap R hR hz hCentral).symm
    (negative_central_framedCentre_residual_zero T R hR hz hCentral) j

/-- The corresponding positive central collar uses the same original C,x,
parameter and weight; there is still no central source translation. -/
theorem positive_central_actualFirstJet_covariance
    {middle outer : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates P L₀ L₁ middle.val V}
    {w : ContinuationStrip (family.data a) lower upper middle.val output}
    {u : Strip P outer middle}
    {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      lower upper lowerBrane upperBrane middle.val output}
    {x : StripW1p δ C.planes 4}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (hEnd : ContinuationStripFullEndJets w δ)
    (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ Floer.openStrip) (hCentral : z.1 < R / 2 - 1)
    (j : E × E × E) :
    let W := T.frames R hR
    let Fwd := componentToPreglueReadout T.coefficients g W x 0
    let Rev := preglueToComponentReadout T.coefficients g W x 0
    let ξ := C.tube.fullBoundedValue x
    let Dcomponent := spatialCoefficientFirstJet
      (fun p ↦ C.coefficients.principal (a, p))
      (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
      (ξ z) (fderivWithin ℝ ξ Floer.closedStrip z (0, 1))
    let Dpreglue := spatialCoefficientFirstJet
      T.coefficients.principal T.coefficients.zeroth (W.background z) 0 0
    Dpreglue (stripFibreJetField Fwd z j) = Fwd z (Dcomponent j) ∧
      Dcomponent (stripFibreJetField Rev z j) = Rev z (Dpreglue j) := by
  exact componentPreglue_firstJet_covariance_of_germ hω T.coefficients g hx w hMap hEnd
    (T.frames R hR) hz
    (positive_central_framedCentre_eventuallyEq_component T hMap R hR hz hCentral).symm
    (positive_central_framedCentre_residual_zero T R hR hz hCentral) j

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
