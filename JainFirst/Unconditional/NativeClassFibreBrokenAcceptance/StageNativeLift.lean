module

public import JainFirst.Unconditional.BrokenEndAcceptance.Stage
public import JainFirst.Unconditional.StageCollarSobolev.OrdinarySelectedConfiguration
import all JainFirst.Unconditional.StageCollarSobolev.OrdinarySelectedConfiguration
import all JainFirst.Unconditional.BrokenEndAcceptance.Stage

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.TrineAmbient
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.BaseCorrection JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence

open JainFirst.Unconditional.BrokenEndAcceptance
open JainFirst.Unconditional.StageCollarSobolev

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512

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
  {εL δ : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {hw : StageWeight G φ P δ}
  {C : StageCorrectionFamily P hw}
  (K : NativeOrdinaryCoherentCollar.CollarFamily C)
  (b : AllStageBrokenConfigurations G φ P)
  (d : PolygonDomain 1)

local notation "DG" => NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage
local notation "Mark" => NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage
local notation "Lbl" => (![none,some b.stage] : Fin 2 → Option (Finset E))
local notation "xs" => unaryInputs DG none (some b.stage) b.input
local notation "face" => stageRetainedFace b d

variable (B : NativeInterface.RelativeClass (mixedStageLabels G))
  (hB : Floer.V2.positiveBrokenClass (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage)
    ![none,some b.stage]
    (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) none (some b.stage) b.input)
    b.output (stageRetainedFace b d) = B)

local notation "Cl" => stageRetainedCollar K b d B hB



local notation "Par" => Ioo (0 : ℝ) (1 / K.neck)

/-- The selected native lift is precisely the original unary configuration
of the coherent correction at the same parameter and mark. -/
theorem stageRetainedFibre_native_eq (t : Par) :
    (Cl).native t = ordinaryOriginalUnaryConfiguration K b t d :=
  stageClassFibreCollar_native (D := DG) (l₀ := none) (l₁ := some b.stage)
    K b rfl rfl rfl (Mark none (some b.stage)) d
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some b.stage)) B hB t

end Stage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stageRetainedFibre_native_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stageRetainedFibre_native_eq
