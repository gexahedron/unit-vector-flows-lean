module

public import JainFirst.Unconditional.MovingEndInverse.PointModel
public import JainFirst.Unconditional.MovingEndInverse.Image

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

/-! Full linearization at a translated strip, in the actual displaced physical frame. -/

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
set_option maxHeartbeats 1500000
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

local instance endTransportFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endTransportJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endTransportJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}

variable {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {g : FrameImage E Amb X} {h : FrameImage E Amb F} {q : Point → X} {r : Point → F}

/-- The member can be represented at a nonzero state. The restored tube
only needs to agree locally with the translated solution. -/
theorem FrameImage.Represents.jet
    (hg : g.Represents incl S x q) (hh : h.Represents incl U 0 r)
    (hω : form.IsNondegenerate) (hx : x ∈ S.core)
    {K : ContinuationData form} (v : ContinuationStrip K lower upper input output)
    (hMap : S.map x = v.map)
    (D : ContinuationData form) (b : ℝ) {z : Point} (hz : z ∈ Floer.openStrip)
    (hGerm : (fun w ↦ stripMap (S.map x) (w+(b,0))) =ᶠ[𝓝 z] stripMap (U.map 0))
    (hD : AgreesAt D K z (z+(b,0))) (j : E × E × E) :
    let Fwd := h.change g r (fun w ↦ q (w+(b,0)))
    referenceJet U D z (stripFibreJetField Fwd z j) =
      Fwd z (S.shiftedPairFirstJet (memberPointModel K (z+(b,0)))
        (S.fullBoundedValue x) (z+(b,0)) j) := by
  dsimp only
  let ξ := S.fullBoundedValue x
  let η := fun _ : Point ↦ (0 : E)
  let Fwd := h.change g r (fun w ↦ q (w+(b,0)))
  let Az := pointFrozenStripData K (z+(b,0))
  have hz' : z+(b,0) ∈ Floer.openStrip := by
    change (z+(b,0)).2 ∈ Ioo (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hClosed (q : Point) (hq : q ∈ Floer.closedStrip) : q+(b,0) ∈ Floer.closedStrip := by
    change (q+(b,0)).2 ∈ Icc (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hr := S.core_subset_region hx
  have hξ : ContDiffOn ℝ ∞ (fun q ↦ ξ q) Floer.closedStrip := by
    obtain ⟨u,hu,hjet⟩ := S.core_realized hx
    exact hu.congr fun _ hw ↦ S.fullBoundedValue_smooth u x hu hjet hw
  have hη : ContDiffOn ℝ ∞ η Floer.closedStrip := contDiffOn_const
  have hBall (q : Point) (_hq : q ∈ Floer.closedStrip) : ξ q ∈ ball 0 S.radius := by
    change S.fullBoundedValue x q ∈ ball 0 S.radius
    rw [S.fullBoundedValue_apply]
    exact S.value_ball hr _
  have hBallW (q : Point) (_hq : q ∈ Floer.closedStrip) : η q ∈ ball 0 U.radius :=
    mem_ball_self U.radius_pos
  have hZeroCoordinate (q : Point) :
      U.fullBoundedValue (0 : StripW1p δ Q 4) q = 0 := by
    rw [_root_.map_zero]
    rfl
  have hTubeW (q : Point) (hq : q ∈ Floer.closedStrip) :
      U.tube (q, η q) = stripMap (U.map 0) q := by
    simpa only [hZeroCoordinate, η] using
      (U.stripMap_eq_tube_fullBoundedValue U.zero_mem_region hq).symm
  have hPhysical : (fun q ↦ S.tube (q+(b,0), ξ (q+(b,0)))) =ᶠ[𝓝 z]
      fun q ↦ U.tube (q, η q) := by
    filter_upwards [hGerm, stripClosed_mem_nhds hz] with q hq hqC
    rw [← S.stripMap_eq_tube_fullBoundedValue hr (hClosed q hqC), hTubeW q hqC]
    exact hq
  obtain ⟨_,_,hall⟩ := FrameImage.uniform_change h g
  have hFwd : ContDiffOn ℝ ∞ Fwd Floer.closedStrip :=
    (hall _ _ hh.1 (hg.1.shift b)).1
  have hFD := ((hFwd z hzC).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hFrames : ∀ᶠ q in 𝓝 z, ∀ hq : q ∈ Floer.closedStrip,
      Fwd q = (U.tube_frame q (η q) (hBallW q hq) : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (S.tube_frame (q+(b,0)) (ξ (q+(b,0)))
          (hBall _ (hClosed q hq)) : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
    filter_upwards [hGerm] with q hq
    intro hqC
    have hF := hh.change_eq hg hqC (hClosed q hqC) hq.symm
    have hFrameC := S.frame_eq_tubeFrame_fullBoundedValue hr (hClosed q hqC) (hBall _ (hClosed q hqC))
    have hFrameW : (U.frame 0 q : E ≃L[ℝ] E) =
        U.tube_frame q 0 (hBallW q hqC) := by
      classical
      let e (a : E) : E ≃L[ℝ] E :=
        if ha : a ∈ ball 0 U.radius then
          U.tube_frame q a ha
        else ContinuousLinearEquiv.refl ℝ E
      have he (a : E) (ha : a ∈ ball 0 U.radius) :
          e a = U.tube_frame q a ha := by
        simp only [e, dite_eq_left ha]
      have hBall0 : U.fullBoundedValue (0 : StripW1p δ Q 4) q ∈
          ball 0 U.radius := by
        rw [hZeroCoordinate]
        exact hBallW q hqC
      rw [U.frame_eq_tubeFrame_fullBoundedValue U.zero_mem_region hqC hBall0,
        ← he _ hBall0, hZeroCoordinate, he 0 (hBallW q hqC)]
    rw [hFrameC,hFrameW] at hF
    exact hF
  have hZeroC : S.shiftedPairResidual ξ Az (z+(b,0)) 0 = 0 := by
    change S.shiftedPairResidual (S.fullBoundedValue x) Az (z+(b,0)) 0 = 0
    rw [S.shiftedPairResidual_fullBoundedValue_zero Az hx hz']
    change S.frame x (z+(b,0))
      (stripResidual (pointFrozenStripData K (z+(b,0))) (S.map x) (z+(b,0))) = 0
    have hv : continuationNativeResidual K v.map (z+(b,0)) = 0 := v.equation _ hz'
    rw [pointFrozenStripData_residual,hMap,hv,map_zero]
  have hZeroW : continuationNativeResidual D (U.map 0) z = 0 := by
    apply nativeResidual_zero_of_shifted_germ (U.map 0) v hz' _ (funext hD.1) hD.2
    simpa only [hMap] using hGerm.symm
  have hZeroW' : U.shiftedPairResidual η Az z 0 = 0 := by
    simp only [SpatialStripTube.shiftedPairResidual, η, fderivWithin_const_apply,
      zero_apply, map_zero, zero_add]
    rw [frozen_zeroth U hD,
      U.continuationZerothResidualInFrame_eq_framed_origin D hz,hZeroW,map_zero]
  have hForward := S.translated_first_jet (σ := form) U Az ξ η b
    hω hξ hη hBall hBallW Fwd hz hFD hPhysical hFrames hZeroC hZeroW' j
  exact (frozen_jet U hD _).trans hForward

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
