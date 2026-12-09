module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BaseChainAndBudget
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.GraphStageDiscFromBudget

/-! The actual empty-stage instance keeps the original whole local packet,
the originally selected relative-chain calibration, and the original
physical product chart and centre. The limit datum is not replaced. -/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov JainFirst.Pairwise.NativeBaseStageRetained
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {δ rate cap : ℝ}

local notation "s" => (∅ : Finset E)
local notation "D" => geometry G φ P s
local notation "X" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "toV" => toStrip G φ P s
local notation "Chord" => mixedStageChord G (P.data s) s
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

theorem base_given_bubbled_limit_is_original_stationary_disc
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : JainFirst.Pairwise.NativeBaseStageRetained.BaseModelWeightCap G φ εL cap) (hδcap : δ < cap)
    (Q : ∀ (i o : Chord) (w : Strip (P.data s) i o), Choice i o w)
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some s) input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hBubble : (nativeBubbleVertices B).Nonempty)
    (hSource : ∀ n, (fderiv ℝ (Q input output (toV input output (u n)).val).chart.sectionMap
      (Q input output (toV input output (u n)).val).center).index = 2) :
    input = output ∧
    (∃ (vDisc : Fin (B.val.edges+1)) (k : Option (Finset E))
      (d : HolomorphicDisc Iₛ (mixedStageLabels G k) (J k)),
      boundaryMaslov G φ k d.val.relClass = 2 ∧
      (k = none ∨ k = some s) ∧
      Nonempty (NativeOneDiscShape B none (some s) k d vDisc)) ∧
    ∀ᶠ n : ℕ in atTop, (D).configurationClass X (unaryInputs D none (some s) input) output (u n) =
      B.class D J := by
  obtain ⟨hNoOne,⟨C,hBudget⟩,hClass⟩ :=
    BaseChainAndBudget.base_actual_chain_and_physical_bubble_budget G φ P hPacket hRelative
      hCap hδcap Q (input := input) (output := output) (u := u) (B := B) h hSource
  obtain ⟨hDiag,hDisc⟩ := GraphStageDiscFromBudget.graph_stage_disc_shape_of_same_chain_budget G φ P
    («s» := (∅ : Finset E)) (input := input) (output := output) (u := u) (B := B)
    h hBubble hNoOne C hBudget
  exact ⟨hDiag,hDisc,hClass⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase.base_given_bubbled_limit_is_original_stationary_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase.base_given_bubbled_limit_is_original_stationary_disc
