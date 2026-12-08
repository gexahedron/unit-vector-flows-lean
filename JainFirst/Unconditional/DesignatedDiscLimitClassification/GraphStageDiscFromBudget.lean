module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OriginalDiscFromActualCost
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedStageCost

/-! The physical graph-disc conclusion uses an exact same-chain
energy/index budget. It does not import the larger base product
regularity or any particular source index comparison. -/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification.GraphStageDiscFromBudget

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {s : Finset E}

local notation "D" => geometry G φ P s
local notation "X" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "Iₛ" => sphereProductModel (Dart E)

theorem graph_stage_disc_shape_of_same_chain_budget
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some s) input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hBubble : (nativeBubbleVertices B).Nonempty)
    (hNoOne : ∀ v, ((B.val.component v).ends D J).length ≠ 1)
    (C : NativeBubbledMainChain (a := none) (b := some s) B input output)
    (hBudget : 2 * Real.pi ≤ nativeBubbleMass B →
      nativeBubbleMass B = 2 * Real.pi ∧ ∀ i, (C.strip i).energy = 0) :
    input = output ∧ ∃ (vDisc : Fin (B.val.edges+1)) (k : Option (Finset E))
      (d : HolomorphicDisc Iₛ (mixedStageLabels G k) (J k)),
      boundaryMaslov G φ k d.val.relClass = 2 ∧ (k = none ∨ k = some s) ∧
      Nonempty (NativeOneDiscShape B none (some s) k d vDisc) := by
  let selectedDisc (k : Option (Finset E))
      (d : HolomorphicDisc Iₛ (mixedStageLabels G k) (J k)) : Prop :=
    boundaryMaslov G φ k d.val.relClass = 2
  have hMarked : JainFirst.Unconditional.Extraction.UnaryMarkedStripData D :=
    markedStripData G φ P s
  have hNe : (none : Option (Finset E)) ≠ some s := by
    intro he
    cases he
  obtain ⟨hCost,hOne⟩ := RetainedStageCost.stage_actual_bubble_cost G φ P h hNoOne hBubble
  exact native_pruned_classified_disc_from_actual_cost («D» := D) («J» := J)
    (a := none) (b := some s) (input := input) (output := output) (u := u) (B := B)
    hNe h hMarked hNoOne C selectedDisc hCost hBudget hOne

end JainFirst.Unconditional.DesignatedDiscLimitClassification.GraphStageDiscFromBudget

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.GraphStageDiscFromBudget.graph_stage_disc_shape_of_same_chain_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.GraphStageDiscFromBudget.graph_stage_disc_shape_of_same_chain_budget
