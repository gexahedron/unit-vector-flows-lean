module

public import JainFirst.Unconditional.BrokenEndAcceptance.Stage
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.OriginalCover
import all JainFirst.Unconditional.BrokenEndAcceptance.Stage
import all JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface.V2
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

open JainFirst.Unconditional.BrokenEndAcceptance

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


local notation "qHomeo" => NativeRetainedUnaryGeometry.Stage.quotientHomeomorph
  G φ P b.stage b.input b.output

/-- Each genuinely convergent original configuration enters the exact retained
ordinary collar at arbitrarily long necks, at the same native moduli point. -/
theorem stage_broken_native_cofinal_cover
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (u : ℕ → (DG).Configurations Lbl xs b.output)
    (hu : FullConverges DG J Lbl xs b.output u build) (R : ℝ) :
    ∀ᶠ i in atTop, ∃ t : Ioo (0 : ℝ) (1 / K.neck),
      R < (reciprocalNeckHomeomorph K.neck_pos t).val ∧
      moduliPoint DG Lbl xs b.output ((Cl).native t) = moduliPoint DG Lbl xs b.output (u i) := by
  filter_upwards [stage_broken_original_chart_cofinal C K b d J hPacket u hu R] with i ⟨t,hR,ht⟩
  refine ⟨t,hR,(qHomeo).injective ?_⟩
  rw [(Cl).native_moduliPoint t,stageRetainedCollar_passage K b d B hB t]
  exact ht.trans (stage_quotientHomeomorph_apply b d b.input b.output _).symm

end Stage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_broken_native_cofinal_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_broken_native_cofinal_cover
