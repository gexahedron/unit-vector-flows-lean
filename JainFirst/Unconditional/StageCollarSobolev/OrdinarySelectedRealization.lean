module

public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryConfiguredTarget
public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryConfiguredSource

/-! The exact ordinary-stage native collar at every original marked
parameter and every actual stage, including the registered base product.
The stage's original analysis weight, correction and frame are unchanged. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal ContDiff Manifold

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Recovery JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {S : AllStageTwistedSourceThreshold G φ hw}
  {Cs : AllStagePhysicalPhaseSlices G φ hw S}
  (C : StageCoherentCorrectionFamily S Cs)
  (K : JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily C.family)
  (b : AllStageBrokenConfigurations G φ P)
  (t : Ioo (0 : ℝ) (1 / K.neck)) (d : PolygonDomain 1)

local notation "DG" => NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage
local notation "rNeck" => reciprocalNeckHomeomorph K.neck_pos t
local notation "hrNeck" => K.threshold_le.trans (rNeck).property.le
local notation "Preg" => C.family.preglue b (rNeck).val hrNeck
local notation "C₀" => (Preg).coefficientSection
local notation "b₀" => ordinaryRetainedCoefficientState C b (rNeck).val hrNeck
local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Jets" => Fibre × Fibre × Fibre
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

/-- This is the full ordinary collar source and target realization on the
original configured strip. Its two recorded end gaps are taken from the
same registered ordinary selection, not from an independent new member. -/
theorem ordinaryOriginalCollarSobolevAndCompletedSource
    (hBase : BaseStageNativeAdmissible G φ axes F aL δ) :
    let U := ordinaryOriginalUnaryConfiguration K b t d
    let u := U.val.2.solution.toFun
    let q := ordinaryOriginalFrameMap C K b t d
    let F₀ := ordinaryOriginalFrame C K b t d
    let e := ordinaryOriginalCompletedSource C b (rNeck).val hrNeck d
    let data := originalUnarySobolevData d δ
    let ζ := ((C₀).tube.fullBoundedValue b₀ : ℝ × ℝ → Fibre) ∘ unaryStripCoordinate d
    ∃ gi go, AdmissibleWeight δ (min gi go) ∧
      EndSpectralRealization (P.data b.stage) B₀ (nativeStageBrane b.stage)
        (chordFlow (P.data b.stage) 0) b.input gi ∧
      EndSpectralRealization (P.data b.stage) B₀ (nativeStageBrane b.stage)
        (chordFlow (P.data b.stage) 0) b.output go ∧
      U.val.1 = d ∧ EqOn u q d.surface ∧
      SobolevRealization ((unaryMarkedData DG (![none,some b.stage] : Fin 2 → Option (Finset E))
        U.val.1).1) data δ (min gi go) 4 (ordinaryOriginalPolygonBranes G φ b.stage)
        u (originalUnaryRebasedFrame q u F₀) (ordinaryOriginalPolygonPlanes C K b t d) ∧
      (((e (C.family.correction b (rNeck).val hrNeck)).val : ℂ → Jets) =ᵐ[data.measure]
        weightedJet data d ζ) ∧
      ∀ w, Real.exp (-(2 * δ)) * ‖w‖ ≤ ‖e w‖ ∧ ‖e w‖ ≤ ‖w‖ := by
  obtain ⟨gi,go,hGap,hgi,hgo⟩ :=
    ordinaryOriginalPairGap G φ P hw hBase b.stage b.input b.output
  have hU := ordinaryOriginalUnaryConfiguration_readback K b t d
  have hState := ordinaryRetainedCoefficientState_readback C b (rNeck).val hrNeck
  refine ⟨gi,go,hGap,hgi,hgo,hU.1,?_,ordinaryOriginalConfiguredSobolevRealization C K b t d hGap,
    ordinaryOriginalCompletedSource_readback C b (rNeck).val hrNeck d,
    ordinaryOriginalCompletedSource_norms C b (rNeck).val hrNeck d⟩
  change EqOn (ordinaryOriginalUnaryConfiguration K b t d).val.2.solution.toFun
    (stripMap ((C₀).tube.map b₀) ∘ unaryStripCoordinate d) d.surface
  rw [← hState.2]
  exact hU.2

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalCollarSobolevAndCompletedSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalCollarSobolevAndCompletedSource
