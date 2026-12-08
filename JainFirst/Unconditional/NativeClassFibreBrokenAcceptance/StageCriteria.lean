module

public import JainFirst.Unconditional.BrokenEndAcceptance.Stage
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.Core
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.Cofinal
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageCoverage
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageForwardCore
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageNativeLift
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageConfiguredLiftEq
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
open JainFirst.Unconditional.BrokenCollarFullConvergence

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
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


/-- The native and quotient parameter criteria on the literal original
ordinary positive broken collar. The selected original coherent recovery is
its own native lift, and neither the class nor the marked source is changed. -/
theorem stage_originalClassFibreCriteria
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL) :
    let Lc := stageRetainedCollar K b d B hB
    let native := fun t ↦ stageCollarConfiguration b d K t
    (∀ t, moduliPoint DG Lbl xs b.output (native t) = (Lc.chart t).val.val.val) ∧
    (∀ seq, FullConverges DG J Lbl xs b.output seq build →
      ∀ᶠ i in atTop, ∃ t,
        moduliPoint DG Lbl xs b.output (native t) = moduliPoint DG Lbl xs b.output (seq i)) ∧
    (∀ a : ℕ → Ioo (0 : ℝ) (1 / K.neck),
      Tendsto (fun i ↦ (a i).val) atTop (𝓝 (0 : ℝ)) ↔
        oneDimConverges DG J Lbl xs b.output B (fun i ↦ (Lc.chart (a i)).val) build) ∧
    (∀ a : ℕ → Ioo (0 : ℝ) (1 / K.neck),
      Tendsto (fun i ↦ (a i).val) atTop (𝓝 (0 : ℝ)) ↔
        FullConverges DG J Lbl xs b.output (native ∘ a) build) := by
  let Lc := stageRetainedCollar K b d B hB
  let native : Ioo (0 : ℝ) (1/K.neck) → (DG).Configurations Lbl xs b.output :=
    fun t ↦ stageCollarConfiguration b d K t
  have hNative (t : Ioo (0 : ℝ) (1/K.neck)) : Lc.native t = native t :=
    (stageRetainedFibre_native_eq K b d B hB t).trans
      (stageOriginalUnaryConfiguration_eq_collarConfiguration C K b d t)
  have hp (t : Ioo (0 : ℝ) (1/K.neck)) :
      moduliPoint DG Lbl xs b.output (native t) = (Lc.chart t).val.val.val :=
    (congrArg (moduliPoint DG Lbl xs b.output) (hNative t)).symm.trans (Lc.native_moduliPoint t)
  have hCov (u : ℕ → (DG).Configurations Lbl xs b.output)
      (hu : FullConverges DG J Lbl xs b.output u build) (R : ℝ) :
      ∀ᶠ i in atTop, ∃ t : Ioo (0 : ℝ) (1/K.neck),
        R < (reciprocalNeckHomeomorph K.neck_pos t).val ∧
        moduliPoint DG Lbl xs b.output (native t) = moduliPoint DG Lbl xs b.output (u i) := by
    filter_upwards [stage_broken_native_cofinal_cover C K b d J B hB hPacket u hu R]
      with i ⟨t,hR,ht⟩
    exact ⟨t,hR,(congrArg (moduliPoint DG Lbl xs b.output) (hNative t)).symm.trans ht⟩
  have hFw (a : ℕ → Ioo (0 : ℝ) (1/K.neck))
      (ha : Tendsto (fun i ↦ (a i).val) atTop (𝓝 (0 : ℝ))) :
      FullConverges DG J Lbl xs b.output (native ∘ a) build :=
    stage_broken_original_configuration_forward C K b d J a ha
  exact ⟨hp, original_collar_criteria_of_cofinal_native_cover (D := DG) (J := J) (n := 1)
    (X := Lbl) (x := xs) (z := b.output) (B := B) build K.neck_pos Lc.chart native hp hCov hFw⟩

end Stage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_originalClassFibreCriteria' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_originalClassFibreCriteria
