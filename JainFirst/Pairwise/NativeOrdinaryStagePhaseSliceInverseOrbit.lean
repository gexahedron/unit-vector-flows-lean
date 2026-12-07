module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseAlign
public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationOrbit
public import JainFirst.Pairwise.NativeBaseStagePacketAmbientEndJets
public import JainFirst.Unconditional.SelectedEndJets.Main
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
import all JainFirst.Unconditional.SelectedSection.Interfaces

/-! The two ordinary exterior columns start with the actual physical
longitudinal derivatives in the selected original completed sections.
The directional gauges used by the splice are exact bounded maps at the
retained positive weight. No artificial cut-off direction is substituted. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.SelectedSection Unconditional.SelectedEndJets
open Unconditional.StageGluing.RightInverse
open Unconditional.StageGluing.RightInverse.Retained
open NativeBaseStage
open NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes₀ F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ) {stage : Finset E}
  {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o)

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)

include hw in
/-- The original admitted data supply tails above the retained weight,
from the retained selected end jets at each proper stage and from the
original local packet at the empty stage. The weight is not reselected. -/
theorem exists_retained_ambientEndJets
    {hε : 0 < ε} {hπ : ε < Real.pi} {rate : ℝ}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) :
    ∃ γ : ℝ, δ < γ ∧ AmbientEndJets G (P.data stage) stage i o γ := by
  by_cases hs : stage = ∅
  · subst stage
    exact baseStage_ambientQuotientEndJets_of_originalLocalPacket G φ F aL P hPacket i o
  · obtain ⟨γ,_,hγ,_,hJet,_⟩ := memberEndJets_of_stageWeight G φ P hw stage hs i o
    exact ⟨γ,hγ,hJet⟩

variable {b : Dart E → Vec3} (C : CompletedPhysicalSection G φ b u δ)

private theorem component_centre_coefficient :
    C.linearization = stripJetOperator δ C.planes 4 (sectionCoefficient C) :=
  C.tube.spatialLinearization_eq_centreJetOperator C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ b (MixedStageCompatibleCoreMap.ofStrip G u)
      (P.data stage).complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ b (MixedStageCompatibleCoreMap.ofStrip G u)
      (P.data stage).complexStructure)
    C.principal_smooth C.residual_smooth

private theorem component_centre_coefficient_longitudinal :
    ∀ᵐ z ∂μ, ∀ w : Fibre, sectionCoefficient C z (0,w,0) = w := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ b m (P.data stage).complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ b m (P.data stage).complexStructure
  filter_upwards [C.tube.spatialCentreJetCoefficient_ae C.background C.domain C.domain_open g f
    C.principal_smooth C.residual_smooth C.background_mem] with z hz w
  exact (hz (0,w,0)).trans (by simp)

variable {G φ P u} in
/-- Each side's actual orbit in its required signed directional model.
Its raw first slot has the literal original physical translation field
times the sign-correct exponential; this exact slot gives the phase
response on the fixed support. -/
theorem exists_exterior_directionalOrbit
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData b).hamiltonian)
    (hu : u.Nonstationary) {γ : ℝ} (hγ : δ < γ)
    (hTail : AmbientEndJets G (P.data stage) stage i o γ)
    (a : ℝ) (ha : |a| ≤ δ) :
    ∃ W : StripW1p 0 C.planes 4,
      stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a) W = 0 ∧
      W ≠ 0 ∧
      (fun z : Point ↦ (W.val z).1) =ᵐ[μ]
        fun z ↦ Real.exp (a*z.1) •
          mixedStageCompatibleCoreTranslationField G φ b u C.frame z := by
  obtain ⟨O,l,hO,hNe,_,hKer⟩ :=
    exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets G φ b u C.frame
      hH hu hγ (hTail u) C.tube C.compactTube_eq C.background C.domain C.domain_open
      C.background_mem C.background_eq C.principal_smooth C.residual_smooth
  have ha' : |a| ≤ δ - 0 := by simpa only [sub_zero] using ha
  have hD : stripJetOperator δ C.planes 4 (sectionCoefficient C) O = 0 := by
    rw [← component_centre_coefficient G φ P u C]
    exact hKer
  let W := stripDirectionalSource δ 0 a ha' C.planes 4 O
  have hOp := DFunLike.congr_fun
    (stripJetOperator_directional δ 0 a ha' C.planes 4 (sectionCoefficient C)
      (component_centre_coefficient_longitudinal G φ P u C)) O
  change stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a) W =
    stripDirectionalTarget (E := Fibre) δ 0 a ha' 4
      (stripJetOperator δ C.planes 4 (sectionCoefficient C) O) at hOp
  rw [hD,map_zero] at hOp
  refine ⟨W,hOp,?_,?_⟩
  · intro h
    apply hNe
    apply stripDirectionalSource_injective δ 0 a ha' C.planes 4
    exact h.trans (map_zero _).symm
  · filter_upwards [stripDirectionalSource_ae δ 0 a ha' C.planes 4 O, hO,
      ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet :
        MeasurableSet Floer.openStrip)] with z hz hj hOpen
    have hh := congrArg (fun j : Fibre × Fibre × Fibre ↦ j.1) hz
    have h₁ := congrArg (fun j : Fibre × Fibre × Fibre ↦ j.1) hj
    change (W.val z).1 = stripDirectionalRatio δ 0 a z • (O.val z).1 at hh
    change (O.val z).1 = Real.exp (δ * |z.1|) •
      ((C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ,Point) (sphereProductModel (Dart E)) (stripMap u.map) z (1,0))) at h₁
    rw [hh,h₁, mixedStageCompatibleCoreTranslationField_eq_mfderiv G φ b u C.frame
      C.tube C.compactTube_eq hOpen,smul_smul]
    congr 1
    rw [stripDirectionalRatio, ← Real.exp_add]
    congr 1
    ring

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_exterior_directionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_exterior_directionalOrbit
