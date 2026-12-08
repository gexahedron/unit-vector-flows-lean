module

public import JainFirst.Unconditional.BrokenEndAcceptance.Stage
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageExactAcceptance
public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryEndGap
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
  (d : PolygonDomain 1)
  (J : Option (Finset E) → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))

local notation "Geo" s:max => NativeRetainedUnaryGeometry.Stage.geometry G φ P s

def StagePositiveFibreAcceptanceAtGap
    (B : NativeInterface.RelativeClass (mixedStageLabels G))
    (g : ∀ s : Finset E, mixedStageChord G (P.data s) s →
      mixedStageChord G (P.data s) s → ℝ)
    (p : StagePositiveFacePackage G φ P) : Prop :=
  let s := p.1
  let i := p.2.1
  let o := p.2.2.1
  let f := p.2.2.2
  let Lbl := (![none,some s] : Fin 2 → Option (Finset E))
  let xs := unaryInputs (Geo s) none (some s) i
  let b := positiveFaceBuilding (Geo s) J Lbl xs o
    (unaryComponentStable_of_markedStripData (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P s)) f
  NativeEndGluingAcceptance (Geo s) J Lbl xs o B
    (stageRetainedNativeBranes G φ) 4 δ (g s i o) b

include K in
/-- Full parent-action consumer for every actual positive broken face at
every original ordinary stage, including the empty stage. The original
admissibility and StageWeight supply the actual two-ended gap function
before quantifying over the relative class and face. -/
theorem stage_allExterior_nativeBrokenEndAcceptance
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hBase : BaseStageNativeAdmissible G φ axes F aL δ) :
    ∃ (g₀ g₁ : ∀ s : Finset E, mixedStageChord G (P.data s) s →
      mixedStageChord G (P.data s) s → ℝ),
      (∀ s i o, AdmissibleWeight δ (min (g₀ s i o) (g₁ s i o)) ∧
        EndSpectralRealization (P.data s) (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
          (nativeStageBrane s) (chordFlow (P.data s) 0) i (g₀ s i o) ∧
        EndSpectralRealization (P.data s) (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
          (nativeStageBrane s) (chordFlow (P.data s) 0) o (g₁ s i o)) ∧
      ∀ (B : NativeInterface.RelativeClass (mixedStageLabels G))
        (f : {p : StagePositiveFacePackage G φ P // stagePositiveFacePackageClass G φ P p = B}),
        ∃ b : AllStageBrokenConfigurations G φ P,
          stagePositiveFaceOfCarrier G φ P d b = f.val ∧
          StagePositiveFibreAcceptanceAtGap (δ := δ) J B
            (fun s i o ↦ min (g₀ s i o) (g₁ s i o)) f.val := by
  classical
  have h := fun s i o ↦ ordinaryOriginalPairGap G φ P hw hBase s i o
  choose g₀ g₁ hG using h
  refine ⟨g₀,g₁,hG,?_⟩
  intro B f
  obtain ⟨b,hb⟩ := stagePositiveFaceOfCarrier_class_surjective G φ P d B f
  have hf : stagePositiveFaceOfCarrier G φ P d b.val = f.val := congrArg Subtype.val hb
  refine ⟨b.val,hf,?_⟩
  rw [← hf]
  exact stage_carrier_nativeBrokenEndAcceptance_at_gap C K b.val d J B b.property
    hPacket (hG b.val.stage b.val.input b.val.output).1

end Stage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_allExterior_nativeBrokenEndAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_allExterior_nativeBrokenEndAcceptance
