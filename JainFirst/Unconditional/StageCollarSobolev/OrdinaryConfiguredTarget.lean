module

public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryRetainedState
public import JainFirst.Unconditional.StageCollarSobolev.OrdinarySelectedConfiguration
public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryUnaryTarget
public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryEndGap
public import JainFirst.Unconditional.StageCollarSobolev.UnaryRebasedFrame

/-! The exact native ordinary collar configuration carries the frame of the
same original coefficient tube evaluated at its literal coherent correction. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Recovery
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
local notation "Mark" => NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage
local notation "rNeck" => reciprocalNeckHomeomorph K.neck_pos t
local notation "hrNeck" => K.threshold_le.trans (rNeck).property.le
local notation "Preg" => C.family.preglue b (rNeck).val hrNeck
local notation "C₀" => (Preg).coefficientSection
local notation "b₀" => ordinaryRetainedCoefficientState C b (rNeck).val hrNeck
local notation "Ix" => sphereProductModel (Dart E)
local notation "M₀" => (Dart E → UnitSphere)
local notation "Planes" => mixedStageCompatibleCoreSpatialPlanes G φ (Preg).auxiliaryAxes
  (FullPhysicalPreglue.core G ((Preg).construction.physical G φ P)) (Preg).transport

/-- Literal coefficient-frame map on the original unary coordinates. -/
def ordinaryOriginalFrameMap : ℂ → M₀ :=
  stripMap ((C₀).tube.map b₀) ∘ unaryStripCoordinate d

/-- This frame is evaluated at the actual corrected state, not the preglue. -/
def ordinaryOriginalFrame : BundleFrame (I := Ix) (ordinaryOriginalFrameMap C K b t d) :=
  fun z ↦ (C₀).tube.frame b₀ (unaryStripCoordinate d z)

/-- The original checked lower/upper coefficient planes in the marked chart. -/
def ordinaryOriginalPolygonPlanes (i : Fin 2) (z : ℂ) :
    Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  Planes (decide (i = 0)) (unaryStripCoordinate d z).1

def ordinaryOriginalPolygonBranes (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (s : Finset E) (i : Fin 2) : BraneData (sphereProductModel (Dart E)) M₀ :=
  mixedStageBoundaryBrane G φ s (decide (i = 0))

/-- The actual native unary configuration at the chosen collar parameter,
with its same literal tube, original weight, and original end gap. -/
theorem ordinaryOriginalConfiguredSobolevRealization {gap : ℝ}
    (hGap : AdmissibleWeight δ gap) :
    let U := ordinaryOriginalUnaryConfiguration K b t d
    let u := U.val.2.solution.toFun
    let q := ordinaryOriginalFrameMap C K b t d
    let F₀ := ordinaryOriginalFrame C K b t d
    SobolevRealization ((unaryMarkedData DG (![none,some b.stage] : Fin 2 → Option (Finset E))
      U.val.1).1) (originalUnarySobolevData d δ) δ gap 4
      (ordinaryOriginalPolygonBranes G φ b.stage) u (originalUnaryRebasedFrame q u F₀)
      (ordinaryOriginalPolygonPlanes C K b t d) := by
  let U := ordinaryOriginalUnaryConfiguration K b t d
  let u := U.val.2.solution.toFun
  let q := ordinaryOriginalFrameMap C K b t d
  let F₀ := ordinaryOriginalFrame C K b t d
  let Pl := ordinaryOriginalPolygonPlanes C K b t d
  let Br := ordinaryOriginalPolygonBranes G φ b.stage
  have hState := ordinaryRetainedCoefficientState_readback C b (rNeck).val hrNeck
  have hMap : (K.nativeStrip b t).map = (C₀).tube.map b₀ := hState.2
  have hs : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) Ix ∞ (stripMap ((C₀).tube.map b₀)) Floer.closedStrip := by
    rw [← hMap]
    exact (K.nativeStrip b t).smooth
  have hRead : EqOn u q d.surface := by
    change EqOn U.val.2.solution.toFun
      (stripMap ((C₀).tube.map b₀) ∘ unaryStripCoordinate d) d.surface
    rw [← hMap]
    exact (ordinaryOriginalUnaryConfiguration_readback K b t d).2
  have hExact : SobolevRealization (polygonData (P.data b.stage) d)
      (originalUnarySobolevData d δ) δ gap 4 Br q F₀ Pl :=
    ordinaryDisplacedUnarySobolevRealization G φ _ _ _ (C₀) hState.1 hs d hGap
  have hMarkEq : (unaryMarkedData DG (![none,some b.stage] : Fin 2 → Option (Finset E))
      U.val.1).1 = polygonData (P.data b.stage) U.val.1 :=
    congrArg Sigma.fst (Mark none (some b.stage) U.val.1)
  have hDom : U.val.1 = d := (ordinaryOriginalUnaryConfiguration_readback K b t d).1
  have hRebase := originalUnaryRebasedFrame_sobolev (q := q) (u := u) (B := F₀) (P := Pl)
    hRead hExact
  change SobolevRealization ((unaryMarkedData DG (![none,some b.stage] : Fin 2 → Option (Finset E))
      U.val.1).1) (originalUnarySobolevData d δ) δ gap 4 Br u (originalUnaryRebasedFrame q u F₀) Pl
  rw [hMarkEq]
  let Accepted (D' : PolygonDomain 1) := SobolevRealization (polygonData (P.data b.stage) D')
    (originalUnarySobolevData d δ) δ gap 4 Br u (originalUnaryRebasedFrame q u F₀) Pl
  exact Eq.mp (congrArg Accepted hDom.symm) hRebase

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalConfiguredSobolevRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalConfiguredSobolevRealization
