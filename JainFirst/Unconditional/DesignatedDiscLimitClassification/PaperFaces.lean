module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.ExactOriginalFace
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase
public import JainFirst.Unconditional.DiscFaceBuildings.Main
import all JainFirst.Unconditional.DiscFaceBuildings.Main

/-! The native paper-facing minimal-disc identification, on the exact protected empty ordinary stage. The literal original outgoing-root condition is kept
explicit until the general building-carrier correction is applied. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DiscFaceBuildings
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov JainFirst.Pairwise.NativeBaseStageRetained

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
namespace PaperStage
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}

local notation "DD" s:max => geometry G φ P s
local notation "XX" s:max => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)

theorem base_actual_bubbled_limit_is_designated_disc_face
    [DecidableEq V] {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : JainFirst.Pairwise.NativeBaseStageRetained.BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    {input output : mixedStageChord G (P.data ∅) ∅}
    {u : ℕ → (DD ∅).Configurations (XX ∅) (unaryInputs (DD ∅) none (some ∅) input) output}
    {B : ParametrizedBuilding (DD ∅) J} {lim : FullBuilding (DD ∅) J}
    (hLim : Quotient.mk (buildingSetoid (DD ∅) J) B = lim)
    (h : ParametrizedConverges (DD ∅) J (XX ∅) (unaryInputs (DD ∅) none (some ∅) input) output u B)
    (hBubble : (nativeBubbleVertices B).Nonempty)
    (hRoot : ((B.val.component 0).ends (DD ∅) J)[0]? = some output.val)
    (hIndex : ∀ n, (fderiv ℝ (Q input output (toStrip G φ P ∅ input output (u n)).val).chart.sectionMap
      (Q input output (toStrip G φ P ∅ input output (u n)).val).center).index = 2) :
    input = output ∧
      ∃ f : Floer.V2.StationaryBubbles (DD ∅) J (boundaryMaslov G φ) 1
        (XX ∅) (unaryInputs (DD ∅) none (some ∅) input) output,
        lim = stageDiscFaceBuilding G φ P ∅ 1 (XX ∅) (unaryInputs (DD ∅) none (some ∅) input) output f := by
  obtain ⟨hDiag,⟨_,_,_,hμ,_,⟨A⟩⟩,_⟩ :=
    RetainedBase.base_given_bubbled_limit_is_original_stationary_disc G φ P hPacket hRelative
      hCap hδcap Q h hBubble hIndex
  exact ⟨hDiag,actual_original_fibre_face_of_pruned_disc (stage_inputs G φ P ∅)
    (by simp) hLim h hRoot A hμ⟩

end PaperStage
end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperStage.base_actual_bubbled_limit_is_designated_disc_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperStage.base_actual_bubbled_limit_is_designated_disc_face

