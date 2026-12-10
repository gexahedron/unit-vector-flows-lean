module

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The full four-term first jet on actual continuation central collars

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The original preglue is used at its original centre zero, and the retained
continuation component is used at its original state x. Their exact local
physical equality is derived from the actual breaking certificate. The
preglue's all-displacement principal/zeroth identities supply its complete
fibre coefficient germs. The same fixed-z continuation datum is used in
both geometric calculations.

The conclusion keeps the principal-derivative term against the current
transverse derivative and both derivatives of the frame field. Residual
zero is derived only in the strict central region. No identity is asserted
on the splice window, and no ordinary endpoint operator is replaced.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {a : HilbertParameters} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}

local instance centralJetFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance centralJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance centralJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

section FramedSection

variable {componentInput componentOutput input output : C(ChordInterval, M)}
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    lower upper lowerBrane upperBrane componentInput componentOutput}
  {x : StripW1p δ C.planes 4}
  (A : FixedCoefficients incl F) {centre : C(Square, M)}
  (W : FramedSectionAt (family.data a) δ lower upper lowerBrane upperBrane input output A centre)

/-- Read both entire fibre germs from the actual preglue record. This does
not use any equation at its centre. -/
private theorem preglueCoefficientFirstJet_eq_pointFrozen
    (η : Point → E) {z : Point} (hz : z ∈ openStrip)
    (hx : η z ∈ ball 0 W.tube.radius) (j : E × E × E) :
    spatialCoefficientFirstJet A.principal A.zeroth (W.background z) (η z)
        (fderivWithin ℝ η closedStrip z (0, 1)) j =
      W.tube.shiftedPairFirstJet (pointFrozenStripData (family.data a) z) η z j := by
  let U := A.domain ×ˢ ball (0 : E) A.radius
  let q := W.background z
  have hU : IsOpen U := A.domain_open.prod isOpen_ball
  have hxA : η z ∈ ball 0 A.radius := by simpa only [W.tube_radius] using hx
  have hq : (q, η z) ∈ U :=
    ⟨A.backgroundSet_subset (W.background_mem z), hxA⟩
  have hG := ((A.principal_smooth _ hq).contDiffAt (hU.mem_nhds hq)).differentiableAt
    (by simp)
  have hF₀ := ((A.zeroth_smooth _ hq).contDiffAt (hU.mem_nhds hq)).differentiableAt
    (by simp)
  have hag : DifferentiableAt ℝ (fun v : E ↦ (q, v)) (η z) :=
    ((hasFDerivAt_const q (η z)).prodMk (hasFDerivAt_id (η z))).differentiableAt
  have hF : DifferentiableAt ℝ (fun v : E ↦ A.zeroth (q, v)) (η z) := hF₀.comp (η z) hag
  have hPG : (fun v : E ↦ A.principal (q, v)) =ᶠ[𝓝 (η z)]
      W.tube.pairPrincipalInFrame (pointFrozenStripData (family.data a) z) z := by
    filter_upwards [isOpen_ball.mem_nhds hxA] with v hv
    exact (W.principal_native z hz v hv).trans
      (pointFrozenStripData_principal W.tube (family.data a) z v).symm
  have hPF : (fun v : E ↦ A.zeroth (q, v)) =ᶠ[𝓝 (η z)]
      W.tube.pairZerothResidualInFrame (pointFrozenStripData (family.data a) z) z := by
    filter_upwards [isOpen_ball.mem_nhds hxA] with v hv
    exact (W.zeroth_native z hz v hv).trans
      (pointFrozenStripData_zeroth W.tube (family.data a) z v).symm
  exact W.tube.spatialCoefficientFirstJet_eq_shiftedPairFirstJet
    (pointFrozenStripData (family.data a) z) η z _ _ q hG hF hPG hPF j

/-- A local assembly lemma. The actual breaking theorems below discharge
both local inputs from the retained preglue-at-length certificate. -/
private theorem preglueReadout_geometricFirstJet_of_germ
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (w : ContinuationStrip (family.data a) lower upper componentInput componentOutput)
    (hMap : C.tube.map x = w.map) (hEnd : ContinuationStripFullEndJets w δ)
    {z : Point} (hz : z ∈ openStrip)
    (hSame : stripMap (W.tube.map 0) =ᶠ[𝓝 z] stripMap (C.tube.map x))
    (hZeroW : continuationNativeResidual (family.data a) (W.tube.map 0) z = 0)
    (j : E × E × E) :
    spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0
        (stripFibreJetField (componentToPreglueReadout A g W x 0) z j) =
      componentToPreglueReadout A g W x 0 z
        (spatialCoefficientFirstJet (fun p ↦ C.coefficients.principal (a, p))
          (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
          (C.tube.fullBoundedValue x z)
          (fderivWithin ℝ (C.tube.fullBoundedValue x) closedStrip z (0, 1)) j) := by
  let gx := g.atNativeSolution hx w hMap hEnd
  let ξ := C.tube.fullBoundedValue x
  let η := W.tube.fullBoundedValue 0
  let Fwd := componentToPreglueReadout A g W x 0
  let Az := pointFrozenStripData (family.data a) z
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hξ : ContDiffOn ℝ ∞ (fun q ↦ ξ q) closedStrip := gx.coordinate_smooth
  have hη0 : η = 0 := map_zero _
  have hη : ContDiffOn ℝ ∞ (fun q ↦ η q) closedStrip := by
    rw [hη0]
    exact contDiff_const.contDiffOn
  obtain ⟨B, hB, hUniform⟩ := exists_uniform_preglue_component_readout_bounds
    (K := family.data a) (lower := lower) (upper := upper)
    (lowerBrane := lowerBrane) (upperBrane := upperBrane) (input := input) (output := output) A gx
  have hSmooth : ContDiffOn ℝ ∞ Fwd closedStrip := (hUniform centre W 0).1
  have hR := C.tube.core_subset_region hx
  have hR' := W.tube.zero_mem_region
  have hBall (q : Point) (_hq : q ∈ closedStrip) : ξ q ∈ ball 0 C.tube.radius := by
    change C.tube.fullBoundedValue x q ∈ ball 0 C.tube.radius
    rw [C.tube.fullBoundedValue_apply]
    exact C.tube.value_ball hR _
  have hBall' (q : Point) (_hq : q ∈ closedStrip) : η q ∈ ball 0 W.tube.radius := by
    change W.tube.fullBoundedValue 0 q ∈ ball 0 W.tube.radius
    rw [W.tube.fullBoundedValue_apply]
    exact W.tube.value_ball hR' _
  have hPhysical : (fun q ↦ C.tube.tube (q, ξ q)) =ᶠ[𝓝 z]
      fun q ↦ W.tube.tube (q, η q) := by
    filter_upwards [stripClosed_mem_nhds hz, hSame] with q hq hSameq
    change C.tube.tube (q, C.tube.fullBoundedValue x q) =
      W.tube.tube (q, W.tube.fullBoundedValue 0 q)
    rw [← C.tube.stripMap_eq_tube_fullBoundedValue hR hq,
      ← W.tube.stripMap_eq_tube_fullBoundedValue hR' hq]
    exact hSameq.symm
  have hFrames : ∀ᶠ q in 𝓝 z, ∀ (hq : q ∈ closedStrip),
      Fwd q =
        (W.tube.tube_frame q (η q) (hBall' q hq) : E ≃L[ℝ] E).toContinuousLinearMap.comp
          (C.tube.tube_frame q (ξ q) (hBall q hq) : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
    filter_upwards [hSame] with q hSameq
    intro hq
    have hPoint : stripMap (C.tube.map x) (q + (0, 0)) = stripMap centre q := by
      simpa only [add_zero, W.centre_map] using hSameq.symm
    have h := componentToPreglueReadout_eq_frames A g W hR 0 hq hPoint
    simp only [add_zero] at h
    rw [C.tube.frame_eq_tubeFrame_fullBoundedValue hR hq (hBall q hq),
      W.tube.frame_eq_tubeFrame_fullBoundedValue hR' hq (hBall' q hq)] at h
    exact h
  have hZero : C.tube.shiftedPairResidual ξ Az z 0 = 0 := by
    change C.tube.shiftedPairResidual (C.tube.fullBoundedValue x) Az z 0 = 0
    rw [C.tube.shiftedPairResidual_fullBoundedValue_zero Az hx hz]
    change C.tube.frame x z
      (stripResidual (pointFrozenStripData (family.data a) z) (C.tube.map x) z) = 0
    rw [pointFrozenStripData_residual, hMap, w.equation z hz, map_zero]
  have hZero' : W.tube.shiftedPairResidual η Az z 0 = 0 := by
    change W.tube.shiftedPairResidual (W.tube.fullBoundedValue 0) Az z 0 = 0
    rw [W.tube.shiftedPairResidual_fullBoundedValue_zero Az W.tube.zero_mem_core hz]
    change W.tube.frame 0 z
      (stripResidual (pointFrozenStripData (family.data a) z) (W.tube.map 0) z) = 0
    rw [pointFrozenStripData_residual, hZeroW, map_zero]
  have hFD := ((hSmooth z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hInter := C.tube.shiftedPairFirstJet_intertwines_of_eventuallyEq
    W.tube Az ξ η hω hξ hη hBall hBall' Fwd hz hFD hPhysical hFrames hZero hZero' j
  have hOld := continuationCoefficientFirstJet_eq_pointFrozen C.coefficients a ξ hz (hBall z hzC) j
  have hNew := preglueCoefficientFirstJet_eq_pointFrozen A W η hz (hBall' z hzC)
    (stripFibreJetField Fwd z j)
  have hFinal := hNew.trans (hInter.trans (congrArg (Fwd z) hOld.symm))
  simpa [hη0] using hFinal

end FramedSection

variable {P : StripData form} {L₀ L₁ : Set M}

section Negative

variable {input : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
  {coordinates : ChordFlowCoordinates P L₀ L₁ middle.val V}
  {w : ContinuationStrip (family.data a) lower upper input middle.val}
  {u : Strip P middle outer}
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    lower upper lowerBrane upperBrane input middle.val}
  {x : StripW1p δ C.planes 4}
  (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)

/-- Full first-jet covariance on the actual strict negative central collar,
at the same original component state and literal preglue centre. -/
theorem negative_central_readout_geometricFirstJet
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (hEnd : ContinuationStripFullEndJets w δ)
    (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ openStrip) (hCentral : -(R / 2) + 1 < z.1)
    (j : E × E × E) :
    spatialCoefficientFirstJet T.coefficients.principal T.coefficients.zeroth
        ((T.frames R hR).background z) 0 0
        (stripFibreJetField (componentToPreglueReadout T.coefficients g (T.frames R hR) x 0) z j) =
      componentToPreglueReadout T.coefficients g (T.frames R hR) x 0 z
        (spatialCoefficientFirstJet (fun p ↦ C.coefficients.principal (a, p))
          (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
          (C.tube.fullBoundedValue x z)
          (fderivWithin ℝ (C.tube.fullBoundedValue x) closedStrip z (0, 1)) j) := by
  exact preglueReadout_geometricFirstJet_of_germ T.coefficients (T.frames R hR)
    hω g hx w hMap hEnd hz
    (negative_central_framedCentre_eventuallyEq_component T hMap R hR hz hCentral)
    (negative_central_framedCentre_residual_zero T R hR hz hCentral) j

end Negative

section Positive

variable {output : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
  {coordinates : ChordFlowCoordinates P L₀ L₁ middle.val V}
  {w : ContinuationStrip (family.data a) lower upper middle.val output}
  {u : Strip P outer middle}
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    lower upper lowerBrane upperBrane middle.val output}
  {x : StripW1p δ C.planes 4}
  (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)

/-- Full first-jet covariance on the actual strict positive central collar,
with no translated continuation component or globally zero preglue premise. -/
theorem positive_central_readout_geometricFirstJet
    (hω : form.IsNondegenerate)
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (hEnd : ContinuationStripFullEndJets w δ)
    (R : ℝ) (hR : T.start ≤ R)
    {z : Point} (hz : z ∈ openStrip) (hCentral : z.1 < R / 2 - 1)
    (j : E × E × E) :
    spatialCoefficientFirstJet T.coefficients.principal T.coefficients.zeroth
        ((T.frames R hR).background z) 0 0
        (stripFibreJetField (componentToPreglueReadout T.coefficients g (T.frames R hR) x 0) z j) =
      componentToPreglueReadout T.coefficients g (T.frames R hR) x 0 z
        (spatialCoefficientFirstJet (fun p ↦ C.coefficients.principal (a, p))
          (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
          (C.tube.fullBoundedValue x z)
          (fderivWithin ℝ (C.tube.fullBoundedValue x) closedStrip z (0, 1)) j) := by
  exact preglueReadout_geometricFirstJet_of_germ T.coefficients (T.frames R hR)
    hω g hx w hMap hEnd hz
    (positive_central_framedCentre_eventuallyEq_component T hMap R hR hz hCentral)
    (positive_central_framedCentre_residual_zero T R hR hz hCentral) j

end Positive

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
