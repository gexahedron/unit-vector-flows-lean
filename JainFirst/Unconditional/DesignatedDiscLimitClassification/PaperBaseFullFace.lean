module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperFaces
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.FullWitnessRoot

/-! The protected empty-stage consumer starts from its given full
quotient, with the same original Q and weight, and uses the literal
outgoing-root convention. No root repair is assumed to be automatic. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DiscFaceBuildings JainFirst.Unconditional.DiscLimits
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

theorem base_full_bubbled_limit_is_designated_disc_face
    [DecidableEq V] {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : JainFirst.Pairwise.NativeBaseStageRetained.BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    {input output : mixedStageChord G (P.data ∅) ∅}
    {u : ℕ → (DD ∅).Configurations (XX ∅) (unaryInputs (DD ∅) none (some ∅) input) output}
    {lim : FullBuilding (DD ∅) J}
    (h : FullConverges (DD ∅) J (XX ∅) (unaryInputs (DD ∅) none (some ∅) input) output u lim)
    (hBubble : HasNativeBubbles lim)
    (hRoot : (FullBuilding.rootEnds (DD ∅) J lim)[0]? = some output.val)
    (hIndex : ∀ n, (fderiv ℝ (Q input output (toStrip G φ P ∅ input output (u n)).val).chart.sectionMap
      (Q input output (toStrip G φ P ∅ input output (u n)).val).center).index = 2) :
    input = output ∧
      ∃ f : Floer.V2.StationaryBubbles (DD ∅) J (boundaryMaslov G φ) 1
        (XX ∅) (unaryInputs (DD ∅) none (some ∅) input) output,
        lim = stageDiscFaceBuilding G φ P ∅ 1 (XX ∅) (unaryInputs (DD ∅) none (some ∅) input) output f := by
  obtain ⟨_,hLim,hConv,hBubbled,hActualRoot⟩ := fullConverges_actual_bubbled_outgoing_root h hBubble hRoot
  exact base_actual_bubbled_limit_is_designated_disc_face G φ P hPacket hRelative
    hCap hδcap Q hLim hConv hBubbled hActualRoot hIndex

end PaperStage
end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperStage.base_full_bubbled_limit_is_designated_disc_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperStage.base_full_bubbled_limit_is_designated_disc_face

