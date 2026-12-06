module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseProperIndex
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Directional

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

open Unconditional.StageRegularity
open Unconditional.StageGluing.RightInverse.Retained.Exterior

/-- Actual proper-stage signed directional kernels in their retained frames. -/
theorem proper_exterior_directional_ker_finrank_le_one
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw)
    {s : Finset E} (hs : s ≠ ∅) {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (Mo : ExteriorModels (retainedFrames G φ hw u v))
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (huI : IsOpen ({stripPoint (P.data s) middle output ⟨u,hu⟩} : Set (StripModuli middle output)))
    (hvI : IsOpen ({stripPoint (P.data s) input middle ⟨v,hv⟩} : Set (StripModuli input middle))) :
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
  have hStage := OrdinaryStagePreglue.heightStage_of_chord G φ P hs middle
  have huO := surjective_exteriorLeft G φ P hw hreg hs u v Mo
  have hvO := surjective_exteriorRight G φ P hw hreg hs u v Mo
  have huI' := (proper_leftExterior_growing_index_one G φ P hw hreg hs u v Mo hu huI).2
  have hvI' := (proper_rightExterior_growing_index_one G φ P hw hreg hs u v Mo hv hvI).2
  refine ⟨sectionDirectional_finrank_ker_le_of_growing G φ Mo.left hw.1.le huO
    ((ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ huO).2 huI').le
    (fun a ha ↦ ⟨isFredholm_sectionDirectional G φ P hw hStage u W.axes W.hamiltonian_eq
      Mo.left hCertL a ha, exists_sectionDirectional_rightInverse G φ P hw hStage u
        W.axes W.hamiltonian_eq Mo.left hCertL huO a ha⟩) (-δ) hMinus,
    sectionDirectional_finrank_ker_le_of_growing G φ Mo.right hw.1.le hvO
    ((ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hvO).2 hvI').le
    (fun a ha ↦ ⟨isFredholm_sectionDirectional G φ P hw hStage v W.axes W.hamiltonian_eq
      Mo.right hCertR a ha, exists_sectionDirectional_rightInverse G φ P hw hStage v
        W.axes W.hamiltonian_eq Mo.right hCertR hvO a ha⟩) δ hPlus⟩


end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.proper_exterior_directional_ker_finrank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.proper_exterior_directional_ker_finrank_le_one
