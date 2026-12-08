module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StagePaper
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.StageBraneOrder
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.AssembledPositiveFaceReadback
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.LengthConsumer
import all JainFirst.NativeInterface.V2.Rigid

/-! The exact native and length-form consumer on the assigned positive
faces of an original ordinary stage, including the registered empty stage.
The geometry, class, marked building and original branes are unchanged. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance {E : Type} [Fintype E] :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

section AllOriginalOrdinary

open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.StageCoherentCorrections

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v,Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL rate δ : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {Csl : AllStagePhysicalPhaseSlices G φ hw S}
  (C : StageCoherentCorrectionFamily S Csl)
  (K : NativeOrdinaryCoherentCollar.CollarFamily C.family) (d : PolygonDomain 1)
  (J : Option (Finset E) → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))

local notation "Gstage" s:max => NativeRetainedUnaryGeometry.Stage.geometry G φ P s
local notation "Cstage" s:max => mixedStageChord G (P.data s) s
local notation "Lstage" s:max => (![none,some s] : Fin 2 → Option (Finset E))
local notation "Hstage" s:max => unaryComponentStable_of_markedStripData
  (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P s)

include C K d in
/-- The positive ordinary/base arm of the exact compactification gluing
obligation: the original exterior gap functions are fixed before every
stage, class and actual positive face of the original assembled building map. -/
theorem stage_positive_native_end_and_gluingAtFace
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hBase : BaseStageNativeAdmissible G φ axes F aL δ) :
    ∃ (g₀ g₁ : ∀ s : Finset E,Cstage s → Cstage s → ℝ),
      (∀ (s : Finset E) (input output : Cstage s),
        AdmissibleWeight δ (min (g₀ s input output) (g₁ s input output)) ∧
        EndSpectralRealization (P.data s) (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
          (nativeStageBrane s) (chordFlow (P.data s) 0) input (g₀ s input output) ∧
        EndSpectralRealization (P.data s) (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
          (nativeStageBrane s) (chordFlow (P.data s) 0) output (g₁ s input output)) ∧
      ∀ (s : Finset E)
        [_hNonempty : Nonempty (FullBuilding (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) J)]
        (μ : ∀ a, DiscClass (mixedStageLabels G a) → ℤ)
        (stat : ∀ n (X : Fin (n + 1) → Option (Finset E))
          (x : ∀ i : Fin n, (Gstage s).Generators (X i.castSucc) (X i.succ))
          (z : (Gstage s).Generators (X 0) (X (Fin.last n))),
          Floer.V2.StationaryBubbles (Gstage s) J μ n X x z → FullBuilding (Gstage s) J)
        (input output : Cstage s) (B : NativeInterface.RelativeClass (mixedStageLabels G))
        (f : FacesOfClass (Gstage s) J μ (Lstage s) (unaryInputs (Gstage s) none (some s) input) output B)
        (p : Floer.V2.PositiveBroken (Gstage s) (Lstage s)
          (unaryInputs (Gstage s) none (some s) input) output),
        f.val = Sum.inl p →
          NativeEndGluingAcceptance (Gstage s) J (Lstage s)
            (unaryInputs (Gstage s) none (some s) input) output B
            (stageRetainedNativeBranes G φ) 4 δ (min (g₀ s input output) (g₁ s input output))
            ((assembledFaceBuildings (Gstage s) J μ (Hstage s) stat).toFull 1 (Lstage s)
              (unaryInputs (Gstage s) none (some s) input) output B
              (compactificationFace (Gstage s) J μ (Lstage s)
                (unaryInputs (Gstage s) none (some s) input) output B f)) ∧
          GluingAtFace (assembledFaceBuildings (Gstage s) J μ (Hstage s) stat) f := by
  obtain ⟨g₀,g₁,hGaps,hAll⟩ :=
    stage_allExterior_nativeBrokenEndAcceptance C K d J hPacket hBase
  refine ⟨g₀,g₁,hGaps,?_⟩
  intro s _hNonempty μ stat input output B f p hf
  obtain ⟨hClass,hSame⟩ :=
    assembled_positive_actual_face_readback (D := Gstage s) (J := J) (μ := μ)
      (Hstage s) stat f p hf
  let pkg : StagePositiveFacePackage G φ P := ⟨s,input,output,p⟩
  have hPkg : stagePositiveFacePackageClass G φ P pkg = B := hClass
  obtain ⟨_,_,hEnd⟩ := hAll B ⟨pkg,hPkg⟩
  let xs := unaryInputs (Gstage s) none (some s) input
  let accepts : FullBuilding (Gstage s) J → Prop :=
    NativeEndGluingAcceptance (Gstage s) J (Lstage s) xs output B
      (stageRetainedNativeBranes G φ) 4 δ (min (g₀ s input output) (g₁ s input output))
  have hAtPositive : accepts (positiveFaceBuilding (Gstage s) J (Lstage s) xs output (Hstage s) p) := hEnd
  have hNative := (congrArg accepts hSame).mpr hAtPositive
  exact ⟨hNative,gluingAtFace_of_nativeEndGluingAcceptance
    (assembledFaceBuildings (Gstage s) J μ (Hstage s) stat) f hNative⟩

end AllOriginalOrdinary

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_positive_native_end_and_gluingAtFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_positive_native_end_and_gluingAtFace
