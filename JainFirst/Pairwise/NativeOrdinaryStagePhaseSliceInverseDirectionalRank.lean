module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseDirectionalRankEmpty
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseDirectionalRankProper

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

/-- For either genuine exterior (including the empty stage), the
actual signed local model has at most its one translation direction.
The stages have not been reselected, and the models already
retain the exact chosen physical frames and the original δ. -/
theorem exterior_directional_ker_finrank_le_one
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {rate δ cap : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {s : Finset E} {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (Mo : ExteriorModels (retainedFrames G φ hw u v))
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (huI : IsOpen ({stripPoint (P.data s) middle output ⟨u,hu⟩} : Set (StripModuli middle output)))
    (hvI : IsOpen ({stripPoint (P.data s) input middle ⟨v,hv⟩} : Set (StripModuli input middle))) :
    Module.finrank ℝ (stripJetOperator 0 Mo.left.planes 4 Mo.leftSymbol).ker ≤ 1 ∧
      Module.finrank ℝ (stripJetOperator 0 Mo.right.planes 4 Mo.rightSymbol).ker ≤ 1 := by
  by_cases hs : s = ∅
  · subst s
    exact base_exterior_directional_ker_finrank_le_one G φ P hw hPacket hcap hδcap u v Mo hu hv huI hvI
  · exact proper_exterior_directional_ker_finrank_le_one G φ P hw hreg hs u v Mo hu hv huI hvI

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exterior_directional_ker_finrank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exterior_directional_ker_finrank_le_one
