module

public import JainFirst.Unconditional.BrokenEndAcceptance.Stage
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.Core
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.Cofinal
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageCoverage
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageCriteria
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageOriginalSobolevAtEqualConfiguration
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.UnaryNativeAcceptance
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageClassAlignment
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageCarrier
import all JainFirst.Unconditional.BrokenEndAcceptance.Stage
import all JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar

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
open JainFirst.Unconditional.StageCoherentCorrections JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence

open JainFirst.Unconditional.BrokenEndAcceptance JainFirst.Unconditional.StageCollarSobolev

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 230000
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

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v,Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL rate δ : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {Csl : AllStagePhysicalPhaseSlices G φ hw S}
  (C : StageCoherentCorrectionFamily S Csl)
  (K : NativeOrdinaryCoherentCollar.CollarFamily C.family)
  (b : AllStageBrokenConfigurations G φ P)
  (d : PolygonDomain 1)
  (J : Option (Finset E) → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))

local notation "DG" => NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage
local notation "Mark" => NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage
local notation "Lbl" => (![none,some b.stage] : Fin 2 → Option (Finset E))
local notation "xs" => unaryInputs DG none (some b.stage) b.input
local notation "face" => stageRetainedFace b d
local notation "build" => positiveFaceBuilding DG J Lbl xs b.output
  (unaryComponentStable_of_markedStripData Mark) face

variable (B : NativeInterface.RelativeClass (mixedStageLabels G))
  (hB : Floer.V2.positiveBrokenClass (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage)
    ![none,some b.stage]
    (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) none (some b.stage) b.input)
    b.output (stageRetainedFace b d) = B)

local notation "Cl" => stageRetainedCollar K b d B hB


include K hB in
/-- Actual ordinary and empty-stage broken end acceptance on exactly this
coherent collar, with the original selected end-gap bound. -/
theorem stage_carrier_nativeBrokenEndAcceptance_at_gap
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    {gap : ℝ} (hGap : AdmissibleWeight δ gap) :
    NativeEndGluingAcceptance DG J Lbl xs b.output B
      (stageRetainedNativeBranes G φ) 4 δ gap build := by
  let Lc := stageRetainedCollar K b d B hB
  let U := Lc.image
  let e : Ioo (0 : ℝ) (1/K.neck) ≃ₜ U := Lc.chart
  let native : Ioo (0 : ℝ) (1/K.neck) → (DG).Configurations Lbl xs b.output :=
    fun t ↦ BrokenCollarFullConvergence.stageCollarConfiguration b d K t
  let frame (t : Ioo (0 : ℝ) (1/K.neck)) :
      BundleFrame (I := sphereProductModel (Dart E)) (native t).val.2.solution.toFun :=
    ordinaryOriginalFrameAtMap C K b t d (native t).val.2.solution.toFun
  have hcrit := stage_originalClassFibreCriteria C K b d J B hB hPacket
  refine unaryNativeEndGluingAcceptance_of_sameReadFrame
    (I := sphereProductModel (Dart E)) (D := DG) (J := J)
    (X := Lbl) (x := xs) (z := b.output) (B := B) build Lc.radius_pos Lc.isOpen_image
    e native (stageRetainedNativeBranes G φ) δ gap (fun _ ↦ originalUnarySobolevData d δ)
    frame (fun t ↦ ordinaryOriginalPolygonPlanes C K b t d) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hcrit.1
  · intro t
    have hv : ordinaryOriginalUnaryConfiguration K b t d = native t :=
      stageOriginalUnaryConfiguration_eq_collarConfiguration C K b d t
    exact stageOriginalSobolevAtEqualConfiguration C K b d t hGap (native t) hv
  · exact hcrit.2.1
  · exact stage_original_class_alignment C K b d J B hB
  · exact hcrit.2.2.1
  · exact hcrit.2.2.2

end Stage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_carrier_nativeBrokenEndAcceptance_at_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_carrier_nativeBrokenEndAcceptance_at_gap
