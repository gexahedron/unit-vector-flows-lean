module

public import JainFirst.Pairwise.NativeRestoredStageCorrection
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageAmbientTube
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Uniform physical displacement of the original restored corrections

The actual spherical rotation frame preserves the native model norm.
Compactness of the full sphere product therefore gives one physical
displacement modulus for every ordinary-stage core and every such frame.
The modulus does not depend on the neck length or on an independently
chosen coordinate tube.  Applied to the original weighted corrections,
it proves uniform physical convergence to their literal preglue centres.

The same retained family, original weight, correction and full ends are
used throughout.  This argument does not assert continuity of a chosen
correction in the neck parameter or a quotient collar.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "Raw" => Dt → Fin 3 → ℝ
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

/-- The physical direction of every actual rotation frame is bounded in
the fixed ambient coordinates by the original native model norm. -/
theorem coreSpatialDirection_norm_le
    (axes : Dt → Vec3) {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
    (T : StripProductTransport (m.straightened axes)) (q : Square) (b : Fibre) :
    ‖mixedStageCompatibleCoreSpatialDirection G axes m (T.matrixMap q) b‖ ≤ ‖b‖ := by
  rw [mixedStageCompatibleCoreSpatialDirection_eq_native G axes m T]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2
  intro d
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2
  intro j
  let w := T.tangentFromModel q b
  have hFrame : ‖(show Fibre from w)‖ = ‖b‖ := T.norm_tangentFromModel q b
  have hCoord : ‖(show Fibre from w) d‖ ≤ ‖b‖ :=
    (norm_le_pi_norm (show Fibre from w) d).trans_eq hFrame
  exact (PiLp.norm_apply_le
    (mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (m.straightened axes q d) (w d)) j).trans
      ((norm_mvfderiv_unitSphere_coe _ _).trans_le hCoord)

/-- One displacement modulus covers every sphere-product point and
every physical direction at every original time in the closed interval. -/
theorem exists_rawTube_uniform_displacement
    (axes : Dt → Vec3) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (t : ChordInterval) (x : Pt) (b : Raw), ‖b‖ < η →
      dist (mixedStageRawTube G φ axes t x b)
        (mixedStageRawTube G φ axes t x 0) < ε := by
  have hK : IsCompact ((Icc (0 : ℝ) 1) ×ˢ
      ((univ : Set Pt) ×ˢ closedBall (0 : Raw) 1)) :=
    isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))
  have hCont : ContinuousOn
      (fun z : ℝ × (Pt × Raw) ↦ mixedStageRawTube G φ axes z.1 z.2.1 z.2.2)
      ((Icc (0 : ℝ) 1) ×ˢ ((univ : Set Pt) ×ˢ closedBall (0 : Raw) 1)) :=
    (contMDiff_mixedStageRawTube G φ axes).continuous.continuousOn
  obtain ⟨η, hη, hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hCont) ε hε
  refine ⟨min 1 η, lt_min zero_lt_one hη, ?_⟩
  intro t x b hb
  have hb₁ : b ∈ closedBall (0 : Raw) 1 := by
    simpa only [mem_closedBall, dist_zero_right] using
      (lt_of_lt_of_le hb (min_le_left _ _)).le
  apply hUniform ((t : ℝ), x, b) ⟨t.property, mem_univ _, hb₁⟩
    ((t : ℝ), x, (0 : Raw)) ⟨t.property, mem_univ _, mem_closedBall_self zero_le_one⟩
  simpa only [Prod.dist_eq, dist_self, dist_zero_right,
    max_eq_right (norm_nonneg b)] using lt_of_lt_of_le hb (min_le_right _ _)

/-- The original nonlinear compact tube has a displacement modulus
independent of its core map, stage and certified rotation frame. -/
theorem exists_coreTube_uniform_displacement
    (axes : Dt → Vec3) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
      (T : StripProductTransport (m.straightened axes)) (q : Square) (b : Fibre),
      ‖b‖ < η →
        dist (mixedStageCompatibleCoreSpatialCompactTube G φ axes m T (q, b))
          (m.map q) < ε := by
  obtain ⟨η, hη, hUniform⟩ := exists_rawTube_uniform_displacement G φ axes hε
  refine ⟨η, hη, ?_⟩
  intro s m T q b hb
  have hZero : mixedStageCompatibleCoreSpatialDirection G axes m (T.matrixMap q) 0 = 0 := by
    simpa only [zero_smul] using
      mixedStageCompatibleCoreSpatialDirection_smul G axes m (T.matrixMap q) (0 : Fibre) 0
  rw [← mixedStageCompatibleCoreSpatialCompactTube_zero G φ axes m T q]
  change dist (mixedStageRawTube G φ axes q.2 (m.straightened axes q)
      (mixedStageCompatibleCoreSpatialDirection G axes m (T.matrixMap q) b))
    (mixedStageRawTube G φ axes q.2 (m.straightened axes q)
      (mixedStageCompatibleCoreSpatialDirection G axes m (T.matrixMap q) 0)) < ε
  rw [hZero]
  exact hUniform q.2 (m.straightened axes q) _
    ((coreSpatialDirection_norm_le G axes m T q b).trans_lt hb)

variable {axes₀ : Dart E → Vec3} {ε₀ : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε₀} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes₀ F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {δ : ℝ} {hw : StageWeight G φ P δ}

/-- For the original retained family, sufficiently small original
weighted Sobolev norm implies uniform physical displacement at every point
of the entire closed strip. -/
theorem retainedFrames_uniform_physical_displacement
    (W : RetainedFrames G φ hw u v) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (R : ℝ) (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4),
      b ∈ (W.restored R hR).nativeChart.region →
      ‖b‖ < η →
      ∀ z ∈ Floer.closedStrip,
        dist (stripMap ((W.restored R hR).nativeChart.map b) z)
          (stripMap (W.restored R hR).map z) < ε := by
  obtain ⟨η, hη, hUniform⟩ := exists_coreTube_uniform_displacement G φ W.axes hε
  obtain ⟨c, hc, hValue⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (I := sphereProductModel Dt) (M := Pt) δ hw.1.le
  refine ⟨η / c, div_pos hη hc, ?_⟩
  intro R hR b hb hSmall z hz
  let B := W.restored R hR
  let S := B.coefficientSection.tube
  let m := FullPhysicalPreglue.core G (B.construction.physical G φ P)
  have hValueSmall : ‖S.fullBoundedValue b z‖ < η := calc
    ‖S.fullBoundedValue b z‖ ≤ ‖S.fullBoundedValue b‖ :=
      BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ ‖S.fullBoundedValue‖ * ‖b‖ := S.fullBoundedValue.le_opNorm _
    _ ≤ c * ‖b‖ := mul_le_mul_of_nonneg_right (hValue _ S) (norm_nonneg _)
    _ < η := (lt_div_iff₀' hc).1 hSmall
  have hAxes : B.auxiliaryAxes = W.axes := (W.restored_framed R hR).1
  have hUniformB := @hUniform stage
  rw [← hAxes] at hUniformB
  have hRead : stripMap (B.nativeChart.map b) z =
      mixedStageCompatibleCoreSpatialCompactTube G φ B.auxiliaryAxes m B.transport
        ((stripParameter z.1, chordParameter z.2), S.fullBoundedValue b z) := by
    change S.compactTube ((stripParameter z.1, chordParameter z.2),
      S.compactValues b (stripParameter z.1, chordParameter z.2)) = _
    rw [S.compactValues_pullback b hb z, B.coefficientSection.compactTube_eq]
    rfl
  rw [hRead]
  exact hUniformB m B.transport _ _ hValueSmall

/-- The actual Newton norm estimate gives uniformly vanishing physical
displacement from the same literal preglue, simultaneously for every
correction packet at every sufficiently large neck. -/
theorem eventually_retainedStageCorrection_physical_displacement
    (W : RetainedFrames G φ hw u v) {M r rate amplitude ε : ℝ}
    (hRate : 0 < rate) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (C : RestoredStageCorrectionData (W.restored R hR) M r rate amplitude),
      ∀ z ∈ Floer.closedStrip,
        dist (stripMap (retainedStageCorrection_nativeStrip G φ W R hR C).map z)
          (stripMap (W.restored R hR).map z) < ε := by
  obtain ⟨η, hη, hDisplacement⟩ := retainedFrames_uniform_physical_displacement G φ W hε
  have hExp : Tendsto (fun R : ℝ ↦ Real.exp (-(rate * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hRate)
  have hLimit : Tendsto (fun R : ℝ ↦ amplitude * Real.exp (-(rate * R)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hExp.const_mul amplitude
  filter_upwards [hLimit.eventually (gt_mem_nhds hη)] with R hSmall
  intro hR C
  apply hDisplacement R hR C.correction C.correction_region
  exact C.correction_norm.trans_lt hSmall

end JainFirst.Pairwise.NativeRestoredStage
