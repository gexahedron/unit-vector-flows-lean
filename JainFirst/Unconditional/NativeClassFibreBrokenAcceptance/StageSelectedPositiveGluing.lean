module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveTailCutoff
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageGluingAtFace
public import JainFirst.Unconditional.DiscFaceBuildings.Main

/-! The literal original local positive-face gluing charts on every ordinary
stage, including the empty stage, at the canonical assigned buildings. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V2 Floer.V4 NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.DiscFaceBuildings
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 220000

section SelectedOriginalStage

open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.StageCoherentCorrections

local instance {E : Type} [Fintype E] :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v,Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL rate δ : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {Csl : AllStagePhysicalPhaseSlices G φ hw S}
  (C : StageCoherentCorrectionFamily S Csl)
  (K : NativeOrdinaryCoherentCollar.CollarFamily C.family) (d : PolygonDomain 1)
  (s : Finset E) (input output : mixedStageChord G (P.data s) s)
  (B : NativeInterface.RelativeClass (mixedStageLabels G))
  [Nonempty (FullBuilding (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
    (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E)))]


local notation "DG" => NativeRetainedUnaryGeometry.Stage.geometry G φ P s
local notation "JJ" => NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E)
local notation "Mu" => NativeRetainedUnaryGeometry.Stage.boundaryMaslov G φ
local notation "Lbl" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "xs" => unaryInputs DG none (some s) input
local notation "Pos" => PositiveFacesOfClass DG JJ Mu Lbl xs output B
local notation "Assign" => assembledFaceBuildings DG JJ Mu
  (NativeRetainedUnaryGeometry.Stage.componentStable G φ P s) (stageDiscFaceBuilding G φ P s)

include C K d in
/-- The actual canonical positive face length charts are the positive instances of
the already checked original stage gluing, with the same assigned full buildings. -/
theorem stage_selected_gluingAtPositiveFaces
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hBase : BaseStageNativeAdmissible G φ axes F aL δ) :
    ∀ f : Pos, GluingAtFace Assign f.val := by
  obtain ⟨_, _, _, hAll⟩ := stage_positive_native_end_and_gluingAtFace
    (G := G) (φ := φ) (P := P) (hw := hw) C K d JJ hPacket hBase
  intro f
  obtain ⟨p, hp⟩ := f.property
  exact (hAll s Mu (stageDiscFaceBuilding G φ P s) input output B f.val p hp).2

end SelectedOriginalStage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_selected_gluingAtPositiveFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_selected_gluingAtPositiveFaces
