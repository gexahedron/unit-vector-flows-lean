module

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange
public import JainFirst.Unconditional.ContinuationPreglueResidual.Norm
public import JainFirst.Floer.V4.PairExistence.SpatialTubeCoefficientFirstJet
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.StripDomain

/-!
# Actual preglue/component frames at points of physical coincidence

UNCOMPILED SOURCE CANDIDATE. Outside production, contribution manifests,
and compiler acceptance.

The analytic expressions are the ones bounded uniformly in the companion
file. Their geometric identification needs only the displayed equality of
physical points, including at the closed-strip traces. No whole-map equality
or global preglue equation is assumed. The trace lemmas specialize to the
untranslated continuation component and the same original branes.

This is a pointwise frame result, not a first-jet covariance theorem on the
splice window. The latter would have to retain the nonzero residual term.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {δ : ℝ} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance regionalPreglueFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance regionalPreglueJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance regionalPreglueJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

variable
  {componentLower componentUpper : ChordInterval → Set M}
  {componentLowerBrane componentUpperBrane : ChordInterval → BraneData I M}
  {componentInput componentOutput : C(ChordInterval, M)}
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    componentLower componentUpper componentLowerBrane componentUpperBrane
    componentInput componentOutput}
  {x : StripW1p δ C.planes 4}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}

omit [FiniteDimensional ℝ Amb] in
private theorem component_vertical_atState
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.region)
    {z : Point} (hz : z ∈ Floer.closedStrip) (a : E) :
    fiberDerivative g.readout (stripMap g.feature z, C.tube.fullBoundedValue x z) a =
      mfderiv I 𝓘(ℝ, Amb) incl (stripMap (C.tube.map x) z)
        ((C.tube.frame x z).symm a) := by
  have hv : C.tube.fullBoundedValue x z ∈ ball 0 C.tube.radius :=
    C.tube.value_ball hx (closedStripValuePoint z)
  rw [C.tube.frame_eq_tubeFrame_fullBoundedValue hx hz hv,
    C.tube.stripMap_eq_tube_fullBoundedValue hx hz]
  exact g.vertical_eq_tubeFrame hz hv a

private theorem component_leftInverse_atState
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.region)
    {z : Point} (hz : z ∈ Floer.closedStrip) (a : E) :
    cobordismFixedBoundary_smoothLeftInverse
      (fiberDerivative g.readout (stripMap g.feature z, C.tube.fullBoundedValue x z))
      (mfderiv I 𝓘(ℝ, Amb) incl (stripMap (C.tube.map x) z) a) = C.tube.frame x z a := by
  have hv : C.tube.fullBoundedValue x z ∈ ball 0 C.tube.radius :=
    C.tube.value_ball hx (closedStripValuePoint z)
  rw [C.tube.frame_eq_tubeFrame_fullBoundedValue hx hz hv,
    C.tube.stripMap_eq_tube_fullBoundedValue hx hz]
  exact g.leftInverse_eq_tubeFrame hz hv a

variable (A : FixedCoefficients incl F) (g : ChartReadoutGeometry incl C)
  {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

omit [FiniteDimensional ℝ Amb] in
private theorem preglue_vertical_atCentre
    {z : Point} (hz : z ∈ Floer.closedStrip) (a : E) :
    fiberDerivative A.readout (stripMap W.features z, 0) a =
      mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z) ((W.tube.frame 0 z).symm a) := by
  have h := readout_vertical_centre_frame W hz ((W.tube.frame 0 z).symm a)
  simpa only [fiberDerivative, ContinuousLinearEquiv.apply_symm_apply] using h

private theorem preglue_leftInverse_atCentre
    {z : Point} (hz : z ∈ Floer.closedStrip) (a : E) :
    cobordismFixedBoundary_smoothLeftInverse
      (fiberDerivative A.readout (stripMap W.features z, 0))
      (mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z) a) = W.tube.frame 0 z a := by
  rw [← readout_vertical_centre_frame W hz a]
  simpa only [fiberDerivative, Floer.stripMap] using
    (cobordismFixedBoundary_smoothLeftInverse_left _
      (A.readout_injective _ (W.features_mem (stripParameter z.1, chordParameter z.2)))
      (W.tube.frame 0 z a))

/-- Physical coincidence at this point identifies the bounded finite
expression with the actual frame composition at the original states. -/
theorem componentToPreglueReadout_eq_frames
    (hx : x ∈ C.tube.region) (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hPoint : stripMap (C.tube.map x) (z + (shift, 0)) = stripMap centre z) :
    componentToPreglueReadout A g W x shift z =
      (W.tube.frame 0 z : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (C.tube.frame x (z + (shift, 0)) : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
  have hzShift : z + (shift, 0) ∈ Floer.closedStrip := by
    change (z + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add, add_zero]
    exact hz
  apply ContinuousLinearMap.ext
  intro a
  change cobordismFixedBoundary_smoothLeftInverse
    (fiberDerivative A.readout (stripMap W.features z, 0))
    (fiberDerivative g.readout
      (stripMap g.feature (z + (shift, 0)), C.tube.fullBoundedValue x (z + (shift, 0))) a) =
    W.tube.frame 0 z ((C.tube.frame x (z + (shift, 0))).symm a)
  rw [component_vertical_atState g hx hzShift a, hPoint]
  exact preglue_leftInverse_atCentre A W hz _

/-- The reversed finite expression is the reversed actual frame
composition at each physical coincidence point, including both traces. -/
theorem preglueToComponentReadout_eq_frames
    (hx : x ∈ C.tube.region) (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hPoint : stripMap (C.tube.map x) (z + (shift, 0)) = stripMap centre z) :
    preglueToComponentReadout A g W x shift z =
      (C.tube.frame x (z + (shift, 0)) : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (W.tube.frame 0 z : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
  have hzShift : z + (shift, 0) ∈ Floer.closedStrip := by
    change (z + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add, add_zero]
    exact hz
  apply ContinuousLinearMap.ext
  intro a
  change cobordismFixedBoundary_smoothLeftInverse
    (fiberDerivative g.readout
      (stripMap g.feature (z + (shift, 0)), C.tube.fullBoundedValue x (z + (shift, 0))))
    (fiberDerivative A.readout (stripMap W.features z, 0) a) =
    C.tube.frame x (z + (shift, 0)) ((W.tube.frame 0 z).symm a)
  rw [preglue_vertical_atCentre A W hz a, ← hPoint]
  exact component_leftInverse_atState g hx hzShift _

/-- The two actual finite expressions are inverse at physical coincidence
points. No inverse identity is claimed on the splice window. -/
theorem preglue_component_readout_inverse
    (hx : x ∈ C.tube.region) (shift : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hPoint : stripMap (C.tube.map x) (z + (shift, 0)) = stripMap centre z) (a : E) :
    preglueToComponentReadout A g W x shift z
      (componentToPreglueReadout A g W x shift z a) = a ∧
    componentToPreglueReadout A g W x shift z
      (preglueToComponentReadout A g W x shift z a) = a := by
  rw [componentToPreglueReadout_eq_frames A g W hx shift hz hPoint,
    preglueToComponentReadout_eq_frames A g W hx shift hz hPoint]
  constructor
  · change C.tube.frame x (z + (shift, 0))
      ((W.tube.frame 0 z).symm
        (W.tube.frame 0 z ((C.tube.frame x (z + (shift, 0))).symm a))) = a
    exact (congrArg (C.tube.frame x (z + (shift, 0)))
      ((W.tube.frame 0 z).symm_apply_apply
        ((C.tube.frame x (z + (shift, 0))).symm a))).trans
      ((C.tube.frame x (z + (shift, 0))).apply_symm_apply a)
  · change W.tube.frame 0 z
      ((C.tube.frame x (z + (shift, 0))).symm
        (C.tube.frame x (z + (shift, 0)) ((W.tube.frame 0 z).symm a))) = a
    exact (congrArg (W.tube.frame 0 z)
      ((C.tube.frame x (z + (shift, 0))).symm_apply_apply
        ((W.tube.frame 0 z).symm a))).trans
      ((W.tube.frame 0 z).apply_symm_apply a)

section SameBranes

variable
  (V : FramedSectionAt K δ componentLower componentUpper
    componentLowerBrane componentUpperBrane input output A centre)

/-- On a genuine unshifted lower collar of the continuation component,
the two actual readouts preserve the same retained physical brane tangent.
The endpoints of the two complete maps may differ. -/
theorem componentToPreglueReadout_mem_lower_plane
    (hx : x ∈ C.tube.core) (s : ℝ)
    (hPoint : stripMap (C.tube.map x) (s, 0) = stripMap centre (s, 0)) (a : E) :
    componentToPreglueReadout A g V x 0 (s, 0) a ∈ V.planes false s ↔
      a ∈ C.planes false s := by
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hz : (s, (0 : ℝ)) ∈ Floer.closedStrip := by
    change (0 : ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  have hFrames := componentToPreglueReadout_eq_frames A g V
    (C.tube.core_subset_region hx) 0 hz (by simpa only [hPairZero, add_zero] using hPoint)
  rw [hFrames, hPairZero, add_zero]
  change V.tube.frame 0 (s, 0) ((C.tube.frame x (s, 0)).symm a) ∈ V.planes false s ↔
    a ∈ C.planes false s
  have hSource := C.lower_tangent x hx s ((C.tube.frame x (s, 0)).symm a)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hSource
  rw [hPoint] at hSource
  have hTarget := V.lower_tangent 0 V.tube.zero_mem_core s ((C.tube.frame x (s, 0)).symm a)
  rw [V.centre_map] at hTarget
  exact hTarget.trans hSource.symm

/-- The same exact physical tangent argument applies at the upper trace,
with the original upper brane retained on both charts. -/
theorem componentToPreglueReadout_mem_upper_plane
    (hx : x ∈ C.tube.core) (s : ℝ)
    (hPoint : stripMap (C.tube.map x) (s, 1) = stripMap centre (s, 1)) (a : E) :
    componentToPreglueReadout A g V x 0 (s, 1) a ∈ V.planes true s ↔
      a ∈ C.planes true s := by
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hz : (s, (1 : ℝ)) ∈ Floer.closedStrip := by
    change (1 : ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  have hFrames := componentToPreglueReadout_eq_frames A g V
    (C.tube.core_subset_region hx) 0 hz (by simpa only [hPairZero, add_zero] using hPoint)
  rw [hFrames, hPairZero, add_zero]
  change V.tube.frame 0 (s, 1) ((C.tube.frame x (s, 1)).symm a) ∈ V.planes true s ↔
    a ∈ C.planes true s
  have hSource := C.upper_tangent x hx s ((C.tube.frame x (s, 1)).symm a)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hSource
  rw [hPoint] at hSource
  have hTarget := V.upper_tangent 0 V.tube.zero_mem_core s ((C.tube.frame x (s, 1)).symm a)
  rw [V.centre_map] at hTarget
  exact hTarget.trans hSource.symm

/-- The reversed actual readout carries the preglue's lower trace plane
back to the same continuation component plane at a coincidence point. -/
theorem preglueToComponentReadout_mem_lower_plane
    (hx : x ∈ C.tube.core) (s : ℝ)
    (hPoint : stripMap (C.tube.map x) (s, 0) = stripMap centre (s, 0)) (a : E) :
    preglueToComponentReadout A g V x 0 (s, 0) a ∈ C.planes false s ↔
      a ∈ V.planes false s := by
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hz : (s, (0 : ℝ)) ∈ Floer.closedStrip := by
    change (0 : ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  have hPlane := componentToPreglueReadout_mem_lower_plane A g V hx s hPoint
    (preglueToComponentReadout A g V x 0 (s, 0) a)
  rw [(preglue_component_readout_inverse A g V (C.tube.core_subset_region hx) 0 hz
    (by simpa only [hPairZero, add_zero] using hPoint) a).2] at hPlane
  exact hPlane.symm

/-- The corresponding reversed upper-trace statement. -/
theorem preglueToComponentReadout_mem_upper_plane
    (hx : x ∈ C.tube.core) (s : ℝ)
    (hPoint : stripMap (C.tube.map x) (s, 1) = stripMap centre (s, 1)) (a : E) :
    preglueToComponentReadout A g V x 0 (s, 1) a ∈ C.planes true s ↔
      a ∈ V.planes true s := by
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hz : (s, (1 : ℝ)) ∈ Floer.closedStrip := by
    change (1 : ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  have hPlane := componentToPreglueReadout_mem_upper_plane A g V hx s hPoint
    (preglueToComponentReadout A g V x 0 (s, 1) a)
  rw [(preglue_component_readout_inverse A g V (C.tube.core_subset_region hx) 0 hz
    (by simpa only [hPairZero, add_zero] using hPoint) a).2] at hPlane
  exact hPlane.symm

end SameBranes

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
