module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageOriginalConfiguredMapSobolev
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageBraneOrder
public import JainFirst.Unconditional.StageCoherentCorrections.Interfaces
import all JainFirst.Unconditional.StageCollarSobolev.OrdinarySelectedConfiguration
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing

open JainFirst.Unconditional.StageCollarSobolev

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 25000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Stage

local instance {E : Type} [Fintype E] :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v,Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL δ : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {Csl : AllStagePhysicalPhaseSlices G φ hw S}
  (C : StageCoherentCorrectionFamily S Csl)
  (K : NativeOrdinaryCoherentCollar.CollarFamily C.family)
  (b : AllStageBrokenConfigurations G φ P)
  (d : PolygonDomain 1)

local notation "DG" => NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage
local notation "Mark" => NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage
local notation "Lbl" => (![none,some b.stage] : Fin 2 → Option (Finset E))
local notation "xs" => unaryInputs DG none (some b.stage) b.input


local notation "Ix" => sphereProductModel (Dart E)
local notation "Par" => Ioo (0 : ℝ) (1 / K.neck)


/-- An exactly identical original native configuration carries the same
original frame, polygon source data and both coefficient planes. -/
theorem stageOriginalSobolevAtEqualConfiguration (t : Par) {gap : ℝ}
    (hGap : AdmissibleWeight δ gap) (v : (DG).Configurations Lbl xs b.output)
    (h : ordinaryOriginalUnaryConfiguration K b t d = v) :
    SobolevRealization (I := Ix) ((unaryMarkedData DG Lbl v.val.1).1)
      (originalUnarySobolevData d δ) δ gap 4
      (stageRetainedNativeBranes G φ ∘ FloerGeometry.sideLabels Lbl)
      v.val.2.solution.toFun (ordinaryOriginalFrameAtMap C K b t d v.val.2.solution.toFun)
      (ordinaryOriginalPolygonPlanes C K b t d) := by
  let Q (w : (DG).Configurations Lbl xs b.output)
      (br : Fin 2 → BraneData Ix (Dart E → UnitSphere)) : Prop :=
    SobolevRealization (I := Ix) ((unaryMarkedData DG Lbl w.val.1).1)
      (originalUnarySobolevData d δ) δ gap 4 br
      w.val.2.solution.toFun (ordinaryOriginalFrameAtMap C K b t d w.val.2.solution.toFun)
      (ordinaryOriginalPolygonPlanes C K b t d)
  let U := ordinaryOriginalUnaryConfiguration K b t d
  let br := stageRetainedNativeBranes G φ ∘ FloerGeometry.sideLabels Lbl
  have h₀ : Q U (ordinaryOriginalPolygonBranes G φ b.stage) :=
    ordinaryOriginalConfiguredMapSobolev C K b t d hGap
  have h₁ : Q U br := Eq.mp (congrArg (Q U) (stage_frozen_brane_order G φ b.stage)) h₀
  exact Eq.mp (congrArg (fun w ↦ Q w br) h) h₁

end Stage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stageOriginalSobolevAtEqualConfiguration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stageOriginalSobolevAtEqualConfiguration
