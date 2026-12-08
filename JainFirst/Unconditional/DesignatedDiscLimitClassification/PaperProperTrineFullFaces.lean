module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperProperTrineFaces
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.FullWitnessRoot

/-! The exact paper specializations start with the actual full-convergent
quotient, not a preselected parametrization. This deliberately expects
the real assigned outgoing root; it does not claim the old carrier
forces that condition. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DiscFaceBuildings JainFirst.Unconditional.DiscLimits
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov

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

theorem proper_full_bubbled_limit_is_designated_disc_face
    (hw : StageWeight G φ P δ) (hReg : RetainedRegular G φ P hw)
    {s : Finset E} (hs : s ≠ ∅) {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (DD s).Configurations (XX s) (unaryInputs (DD s) none (some s) input) output}
    {lim : FullBuilding (DD s) J}
    (h : FullConverges (DD s) J (XX s) (unaryInputs (DD s) none (some s) input) output u lim)
    (hBubble : HasNativeBubbles lim)
    (hRoot : (FullBuilding.rootEnds (DD s) J lim)[0]? = some output.val)
    (hIndex : ∀ n,(selectedSection G φ P hw hs (toStrip G φ P s input output (u n)).val).linearization.index = 2) :
    input = output ∧
      ∃ f : Floer.V2.StationaryBubbles (DD s) J (boundaryMaslov G φ) 1
        (XX s) (unaryInputs (DD s) none (some s) input) output,
        lim = stageDiscFaceBuilding G φ P s 1 (XX s) (unaryInputs (DD s) none (some s) input) output f := by
  obtain ⟨B,hLim,hConv,hBubbled,hActualRoot⟩ := fullConverges_actual_bubbled_outgoing_root h hBubble hRoot
  exact proper_actual_bubbled_limit_is_designated_disc_face G φ P hw hReg hs
    hLim hConv hBubbled hActualRoot hIndex

end PaperStage

namespace PaperTrine
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine JainFirst.Pairwise.TrineReindex

variable {ε rate δ : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
local notation "D" => geometry F aL
local notation "X" => (![false,true] : Fin 2 → Bool)
local notation "J" => boundaryStructure

theorem trine_full_bubbled_limit_is_designated_disc_face
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {u : ℕ → (D).Configurations X (unaryInputs D false true input) output}
    {lim : FullBuilding D J}
    (h : FullConverges D J X (unaryInputs D false true input) output u lim)
    (hBubble : HasNativeBubbles lim)
    (hRoot : (FullBuilding.rootEnds D J lim)[0]? = some output.val)
    (hSrc : ∀ n,∃ T : StripProductTransport (trineSpatialIndexedMap (toStrip F aL input output (u n)).val.map),
      (∀ j,SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (toStrip F aL input output (u n)).val.map) j)
        (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (toStrip F aL input output (u n)).val T δ 2) :
    input = output ∧
      ∃ f : Floer.V2.StationaryBubbles D J boundaryMaslov 1 X (unaryInputs D false true input) output,
        lim = trineDiscFaceBuilding F aL 1 X (unaryInputs D false true input) output f := by
  obtain ⟨B,hLim,hConv,hBubbled,hActualRoot⟩ := fullConverges_actual_bubbled_outgoing_root h hBubble hRoot
  exact trine_actual_bubbled_limit_is_designated_disc_face hε hπ F aL hPacket hRelative
    hLim hConv hBubbled hActualRoot hSrc

end PaperTrine
end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperStage.proper_full_bubbled_limit_is_designated_disc_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperStage.proper_full_bubbled_limit_is_designated_disc_face

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperTrine.trine_full_bubbled_limit_is_designated_disc_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.PaperTrine.trine_full_bubbled_limit_is_designated_disc_face
