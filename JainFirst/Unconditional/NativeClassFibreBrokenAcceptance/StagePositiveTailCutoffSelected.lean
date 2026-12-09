module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StagePositiveTailCutoff
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageSelectedPositiveGluing
public import JainFirst.Unconditional.DesignatedIndexTwoFaces.RetainedStage
public import JainFirst.Unconditional.DiscFaceBuildings.Main

/-! The finite positive-end topology consumer on the actual ordinary native
compactification, including the empty stage. The other kind of face only
names the already assigned full building map; no disc limit is used here. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V2 Floer.V4 NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.DesignatedIndexTwoFaces
open JainFirst.Unconditional.DiscFaceBuildings
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

include C K d in
/-- The ordinary/base positive topology consumer for the same chosen
coherent collars as the original proof. Within already finite, retained
regular data, the only limit-separation prerequisite is native uniqueness
restricted to actual positive faces of this fixed original class fibre. -/
theorem stage_selected_positive_class_fibre_common_necks
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hBase : BaseStageNativeAdmissible G φ axes F aL δ)
    (hRegular : RetainedRegular G φ P hw)
    (hUnique : StagePositiveNativeFaceUniqueness G φ P s input output B) :
    StagePositiveClassFibreCommonNecks G φ P s input output B := by
  exact stage_positive_class_fibre_common_necks_of_existing_gluing
    G φ P s input output B hw hRegular hPacket d
    (stage_selected_gluingAtPositiveFaces C K d s input output B hPacket hBase) hUnique

end SelectedOriginalStage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_selected_positive_class_fibre_common_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_selected_positive_class_fibre_common_necks
