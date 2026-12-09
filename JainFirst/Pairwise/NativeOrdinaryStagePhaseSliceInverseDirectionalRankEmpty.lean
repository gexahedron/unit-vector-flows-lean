module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseBaseRank
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Main
public import JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverse

/-! Local kernel rank in the actual ordinary exterior splice symbols.
The completed physical growing-weight linearization and the signed
directions share the exact same original symbol and trace spaces. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 Analysis Native.StripAnalysis
open Unconditional.OrdinaryStage Unconditional.SelectedSection Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames
open Unconditional.StageGluing.RightInverse.Retained

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Y" => StripLp (E := Fibre) 4
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

open NativeBaseStage NativeBaseStageRetained
open Unconditional.StageRegularity Unconditional.StageGluing.BaseCorrection
open Unconditional.StageGluing.RightInverse.Retained.Exterior

/-- Actual base exterior directional kernels at the selected signed weights. -/
theorem base_exterior_directional_ker_finrank_le_one
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {rate δ cap : ℝ}
    (hw : StageWeight G φ P δ)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (Mo : ExteriorModels (retainedFrames G φ hw u v))
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (huI : IsOpen ({stripPoint (P.data ∅) middle output ⟨u,hu⟩} : Set (StripModuli middle output)))
    (hvI : IsOpen ({stripPoint (P.data ∅) input middle ⟨v,hv⟩} : Set (StripModuli input middle))) :
    Module.finrank ℝ (stripJetOperator 0 Mo.left.planes 4 Mo.leftSymbol).ker ≤ 1 ∧
      Module.finrank ℝ (stripJetOperator 0 Mo.right.planes 4 Mo.rightSymbol).ker ≤ 1 := by
  have hMinus : |(-δ)| ≤ δ := by rw [abs_neg,abs_of_pos hw.1]
  have hPlus : |δ| ≤ δ := by rw [abs_of_pos hw.1]
  let W := retainedFrames G φ hw u v
  have hCertL : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened W.axes) d)
      (Mo.left.frame.coords d).matrix := by intro d; rw [Mo.left_frame]; exact W.left_certified d
  have hCertR : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened W.axes) d)
      (Mo.right.frame.coords d).matrix := by intro d; rw [Mo.right_frame]; exact W.right_certified d
  have huO := surjective_baseExteriorLeft G φ P.local_pos P.local_lt_pi hPacket hcap hδcap P hw W Mo
  have hvO := surjective_baseExteriorRight G φ P.local_pos P.local_lt_pi hPacket hcap hδcap P hw W Mo
  refine ⟨sectionDirectional_finrank_ker_le_of_growing G φ Mo.left hw.1.le huO
    (baseExterior_ker_finrank_le_one G φ P hPacket u hu huI W.axes W.hamiltonian_eq Mo.left)
    (fun a ha ↦ ⟨isFredholm_baseSectionDirectional G φ P hcap hδcap u W.axes W.hamiltonian_eq
      Mo.left hCertL a ha, exists_baseSectionDirectional_rightInverse G φ P hcap hδcap u
        W.axes W.hamiltonian_eq Mo.left hCertL huO a ha⟩) (-δ) hMinus,
    sectionDirectional_finrank_ker_le_of_growing G φ Mo.right hw.1.le hvO
    (baseExterior_ker_finrank_le_one G φ P hPacket v hv hvI W.axes W.hamiltonian_eq Mo.right)
    (fun a ha ↦ ⟨isFredholm_baseSectionDirectional G φ P hcap hδcap v W.axes W.hamiltonian_eq
      Mo.right hCertR a ha, exists_baseSectionDirectional_rightInverse G φ P hcap hδcap v
        W.axes W.hamiltonian_eq Mo.right hCertR hvO a ha⟩) δ hPlus⟩

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.base_exterior_directional_ker_finrank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.base_exterior_directional_ker_finrank_le_one
