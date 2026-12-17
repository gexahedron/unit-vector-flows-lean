module

public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators
public import JainFirst.Unconditional.StageGluing.Recovery.General
import all JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-!
# Exact consumers of the original twisted ordinary-stage sources

This attaches the same source gauges to the restored-offset equation,
the physical phases and a supplied correction family over the same
retained frames. The continuous operator lives in the common **twisted**
raw jets, not the varying literal coordinates. This module does not
assume continuity of any pointwise Newton choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Recovery (PairCorrectionFamily StageCorrectionFamily)
open Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open TrineAmbient.GluingProjectionGauge
open Native.Slice.Block (stripFibreTargetTransport)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance consumerExponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v) (a : NeckRay W)
  (A : ContinuousWeightedSourceGaugeFamily (twistedPlanes W) a)

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "ν" => volume.restrict Floer.openStrip
local notation "Jets" => Lp (Fibre × Fibre × Fibre) 4 ν
local notation "Y" => StripLp (E := Fibre) 4
local notation "X" => StripW1p δ (twistedPlanes W a) 4
local notation "Tw" R:max => StripW1p δ (twistedPlanes W (Subtype.val R)) 4
local notation "Lit" R:max => StripW1p δ (literalPlanes W (Subtype.val R)) 4
local notation "B" R:max => W.restored (Subtype.val (Subtype.val R)) (Subtype.property (Subtype.val R))

/-- Single source map used by all consumers: first the chosen local
twisted gauge, then the original constant orthogonal twist at `R`. -/
def intoLiteral (R : A.neighborhood) : X ≃L[ℝ] Lit R :=
  ((A.gauge R).sourceEquiv δ hw.1.le 4).trans (literalSourceTwist W R.val)

theorem intoLiteral_eq_originalIdentification (R : A.neighborhood) (x : X) :
    intoLiteral W a A R x = literalSourceGauge W a A R hw.1.le (literalSourceTwist W a x) := by
  simp only [intoLiteral, literalSourceGauge, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The state used by every consumer has the exact product-rule jets in
the original model, followed by the same constant orthogonal twist.
There is no derivative of that twist in either strip direction. -/
theorem intoLiteral_jet_ae (R : A.neighborhood) (x : X) :
    (intoLiteral W a A R x).val =ᵐ[ν] fun z ↦
      let g := (A.gauge R).forward.toFun
      let Θ := cornerTwist (W.frames.transport R.val.val R.val.property)
      let w := x.val z
      (Θ (g z w.1),
       Θ (g z w.2.1 + fderiv ℝ g z (1, 0) w.1),
       Θ (g z w.2.2 + fderiv ℝ g z (0, 1) w.1)) := by
  let y := (A.gauge R).sourceEquiv δ hw.1.le 4 x
  filter_upwards [literalSourceTwist_ae W R.val y,
    (A.gauge R).sourceEquiv_jet_ae δ hw.1.le 4 x] with z hTwist hGauge
  change (literalSourceTwist W R.val y).val z = _
  rw [hTwist, show y.val z = _ from hGauge]

/-- Same twist on the actual equation target, not a separate selection. -/
def literalTargetTwist (R : NeckRay W) : Y ≃L[ℝ] Y :=
  stripFibreTargetTransport
    (cornerTwist (W.frames.transport R.val R.property)).toContinuousLinearEquiv 4

theorem literalTargetTwist_ae (R : NeckRay W) (x : Y) :
    literalTargetTwist W R x =ᵐ[ν] fun z ↦
      cornerTwist (W.frames.transport R.val R.property) (x z) :=
  (cornerTwist (W.frames.transport R.val R.property)).toContinuousLinearEquiv.toContinuousLinearMap
    |>.coeFn_compLpL x

theorem literalTargetTwist_symm_ae (R : NeckRay W) (x : Y) :
    (literalTargetTwist W R).symm x =ᵐ[ν] fun z ↦
      (cornerTwist (W.frames.transport R.val R.property)).symm (x z) :=
  (cornerTwist (W.frames.transport R.val R.property)).toContinuousLinearEquiv.symm.toContinuousLinearMap
    |>.coeFn_compLpL x

theorem norm_literalTargetTwist (R : NeckRay W) (x : Y) :
    ‖literalTargetTwist W R x‖ = ‖x‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  let f' : Lp Fibre 4 ν := literalTargetTwist W R x
  let g' : Lp Fibre 4 ν := x
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable f') (Lp.aestronglyMeasurable g')
    (by
      filter_upwards [literalTargetTwist_ae W R x] with z hz
      rw [hz, LinearIsometryEquiv.norm_map])

/-- Full original equation read on the fixed twisted source at `a`.
The original offset has not been subtracted. -/
def pulledRestoredEquation (R : A.neighborhood) (x : X) : Y :=
  (literalTargetTwist W R.val).symm ((B R).nativeChart.sectionMap (intoLiteral W a A R x))

/-- Target-side twisting is pointwise the real inverse. This is the
exact representation used for coefficient and offset continuity; in
particular no commutation with a complex structure is used. -/
theorem pulledRestoredEquation_ae (R : A.neighborhood) (x : X) :
    pulledRestoredEquation W a A R x =ᵐ[ν] fun z ↦
      (cornerTwist (W.frames.transport R.val.val R.val.property)).symm
        ((B R).nativeChart.sectionMap (intoLiteral W a A R x) z) :=
  literalTargetTwist_symm_ae W R.val ((B R).nativeChart.sectionMap (intoLiteral W a A R x))

theorem pulledRestoredEquation_zero (R : A.neighborhood) :
    pulledRestoredEquation W a A R 0 = (literalTargetTwist W R.val).symm (B R).offset := by
  rw [pulledRestoredEquation, map_zero]
  apply congrArg (literalTargetTwist W R.val).symm
  exact (B R).coefficientSection.equation_zero (B R).offset

theorem pulledRestoredEquation_eq_zero_iff (R : A.neighborhood) (x : X) :
    pulledRestoredEquation W a A R x = 0 ↔
      (B R).nativeChart.sectionMap (intoLiteral W a A R x) = 0 := by
  constructor
  · intro h
    apply (literalTargetTwist W R.val).symm.injective
    simpa only [pulledRestoredEquation, map_zero] using h
  · intro h
    simp only [pulledRestoredEquation, h, map_zero]

theorem fderiv_pulledRestoredEquation_zero (R : A.neighborhood) :
    fderiv ℝ (pulledRestoredEquation W a A R) 0 =
      (literalTargetTwist W R.val).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (B R).nativeChart.sectionMap 0).comp (intoLiteral W a A R).toContinuousLinearMap) := by
  have hf : DifferentiableAt ℝ (B R).nativeChart.sectionMap 0 :=
    ((B R).coefficientSection.equation_hasFDerivAt_zero (B R).offset).differentiableAt
  have hh : HasFDerivAt ((B R).nativeChart.sectionMap)
      (fderiv ℝ (B R).nativeChart.sectionMap 0) (intoLiteral W a A R (0 : X)) := by
    simpa only [map_zero] using hf.hasFDerivAt
  have h := hh.comp (0 : X) (intoLiteral W a A R).toContinuousLinearMap.hasFDerivAt
  have h' := (((literalTargetTwist W R.val).symm.toContinuousLinearMap.hasFDerivAt).comp (0 : X) h).fderiv
  have hFun : pulledRestoredEquation W a A R = fun x ↦
      (literalTargetTwist W R.val).symm ((B R).nativeChart.sectionMap (intoLiteral W a A R x)) := rfl
  rw [hFun]
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe] using h'

/-- The actual maps into the original sources have a local uniform
operator bound, obtained without continuity in original coordinates. -/
theorem norm_intoLiteral_le (R : A.neighborhood) (x : X) :
    ‖intoLiteral W a A R x‖ ≤ ‖A.forwardAmbient 4 R‖ * ‖x‖ := by
  rw [intoLiteral, ContinuousLinearEquiv.trans_apply, norm_literalSourceTwist]
  have h := DFunLike.congr_fun (A.sourceEquiv_forwardAmbient R δ hw.1.le 4) x
  change (((A.gauge R).sourceEquiv δ hw.1.le 4 x).val : Jets) =
    A.forwardAmbient 4 R x.val at h
  change ‖(((A.gauge R).sourceEquiv δ hw.1.le 4 x).val : Jets)‖ ≤ _
  rw [h]
  exact (A.forwardAmbient 4 R).le_opNorm x.val

/-- The chart-region part of parameter continuity: one genuine ball of
the fixed twisted Sobolev source maps into the retained coordinate
region throughout a relatively open neighborhood of the base. This does
not assert continuity of the equation's coefficient maps on the ball. -/
theorem exists_region_ball_intoLiteral :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (J : Set A.neighborhood),
      IsOpen J ∧ (⟨a, A.base_mem⟩ : A.neighborhood) ∈ J ∧
        ∀ R ∈ J, MapsTo (intoLiteral W a A R) (closedBall 0 ρ) (B R).nativeChart.region := by
  obtain ⟨r, hr, K, _, hRemainder⟩ := W.exists_remainderEstimate
  let a' : A.neighborhood := ⟨a, A.base_mem⟩
  let M := ‖A.forwardAmbient 4 a'‖ + 1
  let J := {R : A.neighborhood | ‖A.forwardAmbient 4 R‖ < M}
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨r / M, div_pos hr hM, J, isOpen_lt ((A.continuous_ambient 4).1.norm) continuous_const,
    by change ‖A.forwardAmbient 4 a'‖ < ‖A.forwardAmbient 4 a'‖ + 1; linarith, ?_⟩
  intro R hJ x hx
  apply (hRemainder R.val.val R.val.property).1
  rw [mem_closedBall, dist_zero_right]
  have hx' : ‖x‖ ≤ r / M := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hR : ‖A.forwardAmbient 4 R‖ ≤ M := le_of_lt hJ
  calc
    ‖intoLiteral W a A R x‖ ≤ ‖A.forwardAmbient 4 R‖ * ‖x‖ := norm_intoLiteral_le W a A R x
    _ ≤ M * (r / M) := mul_le_mul hR hx' (norm_nonneg _) hM.le
    _ = r := by field_simp [ne_of_gt hM]

/-- Phase on the fixed twisted source, using the same actual map into
the restored state as the equation. -/
def pulledPhase (ell : ∀ R : A.neighborhood, Lit R →L[ℝ] ℝ)
    (R : A.neighborhood) : X →L[ℝ] ℝ :=
  (ell R).comp (intoLiteral W a A R).toContinuousLinearMap

/-- A continuous real physical phase readout in the common twisted raw
jets composes with the genuine gauge to give dual-norm continuity of the
actual restored-chart phase. The raw dual readout is the phase lane's
analytic input, not continuity of the varying literal functionals. -/
theorem continuous_pulledPhase_of_ambient (ell : ∀ R : A.neighborhood, Lit R →L[ℝ] ℝ)
    (L : A.neighborhood → Jets →L[ℝ] ℝ) (hL : Continuous L)
    (hread : ∀ (R : A.neighborhood) (x : Tw R),
      ell R (literalSourceTwist W R.val x) = L R x.val) :
    Continuous (pulledPhase W a A ell) := by
  have h := hL.clm_comp (A.continuous_sourceEquiv_reader δ hw.1.le 4)
  refine h.congr fun R ↦ ?_
  apply ContinuousLinearMap.ext
  intro x
  exact (hread R ((A.gauge R).sourceEquiv δ hw.1.le 4 x)).symm

/-- The same right inverse conjugated into the fixed parameter source.
This is meaningful for a phase-slice inverse without supplying an
arbitrary new inverse to replace it. -/
def readRightInverse (R : A.neighborhood) (Q : Y →L[ℝ] Lit R) : Y →L[ℝ] X :=
  (intoLiteral W a A R).symm.toContinuousLinearMap.comp
    (Q.comp (literalTargetTwist W R.val).toContinuousLinearMap)

theorem isRightInverse_readRightInverse (R : A.neighborhood) (Q : Y →L[ℝ] Lit R)
    (hQ : (fderiv ℝ (B R).nativeChart.sectionMap 0).comp Q = ContinuousLinearMap.id ℝ Y) :
    (fderiv ℝ (pulledRestoredEquation W a A R) 0).comp (readRightInverse W a A R Q) =
      ContinuousLinearMap.id ℝ Y := by
  rw [fderiv_pulledRestoredEquation_zero]
  apply ContinuousLinearMap.ext
  intro y
  have h := DFunLike.congr_fun hQ (literalTargetTwist W R.val y)
  change fderiv ℝ (B R).nativeChart.sectionMap 0 (Q (literalTargetTwist W R.val y)) =
    literalTargetTwist W R.val y at h
  change (literalTargetTwist W R.val).symm (fderiv ℝ (B R).nativeChart.sectionMap 0
    (intoLiteral W a A R ((intoLiteral W a A R).symm (Q (literalTargetTwist W R.val y))))) = y
  rw [ContinuousLinearEquiv.apply_symm_apply, h, ContinuousLinearEquiv.symm_apply_apply]

/-- For an already constructed general pair correction family, read its
literal zero in the fixed twisted coordinates, not by choosing a new one. -/
def readCorrection (C : PairCorrectionFamily W) (R : A.neighborhood)
    (hR : C.threshold ≤ R.val.val) : X :=
  (intoLiteral W a A R).symm (C.correction R.val.val hR)

theorem pulledRestoredEquation_readCorrection (C : PairCorrectionFamily W)
    (R : A.neighborhood) (hR : C.threshold ≤ R.val.val) :
    pulledRestoredEquation W a A R (readCorrection W a A C R hR) = 0 := by
  apply (pulledRestoredEquation_eq_zero_iff W a A R _).2
  simpa only [readCorrection, ContinuousLinearEquiv.apply_symm_apply] using
    C.sectionMap_correction R.val.val hR

/-- Both the equation-continuity and the later physical-continuity lanes
therefore refer to precisely the native recovery used by the paper. -/
theorem map_readCorrection (C : PairCorrectionFamily W)
    (R : A.neighborhood) (hR : C.threshold ≤ R.val.val) :
    (B R).nativeChart.map (intoLiteral W a A R (readCorrection W a A C R hR)) =
      (C.nativeStrip R.val.val hR).map := by
  simpa only [readCorrection, ContinuousLinearEquiv.apply_symm_apply] using
    (C.nativeStrip_map R.val.val hR).symm

/-- Actual whole-carrier instantiation: take the exact existing
`StageCorrectionFamily.toPair`, retaining both the prescribed Newton zero
and the native recovery used by the paper. -/
theorem map_readStageCorrection (C : StageCorrectionFamily P hw)
    (b : AllStageBrokenConfigurations G φ P)
    (a : NeckRay (retainedFrames G φ hw b.left.val b.right.val))
    (A : ContinuousWeightedSourceGaugeFamily
      (twistedPlanes (retainedFrames G φ hw b.left.val b.right.val)) a)
    (R : A.neighborhood) (hR : C.threshold ≤ R.val.val) :
    (C.preglue b R.val.val hR).nativeChart.map
      (intoLiteral _ a A R (readCorrection _ a A (C.toPair b) R hR)) =
      (C.nativeStrip b R.val.val hR).map := by
  simpa only [StageCorrectionFamily.toPair_nativeStrip] using
    map_readCorrection (retainedFrames G φ hw b.left.val b.right.val) a A (C.toPair b) R hR

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.exists_region_ball_intoLiteral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.exists_region_ball_intoLiteral

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.continuous_pulledPhase_of_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.continuous_pulledPhase_of_ambient

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.map_readCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.map_readCorrection
