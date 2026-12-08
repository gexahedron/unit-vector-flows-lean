module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProperRead
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedStageCost
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.ChainEnergySplit
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalChords
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.ProperIndexMass
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PhysicalHeightAxes
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PhysicalHeightWitness
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.Floer.GraphStageDiscEnergy
public import JainFirst.Floer.GraphStageSphereArea
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core

/-! Proper selected ordinary-stage bubbled boundary, on the exact
original full convergence. No change of weight, labels, tree or domain
and no priori assumption on the shape or exact number of bubbles. -/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
  {s : Finset E} (hs : s ≠ ∅)

local notation "D" => geometry G φ P s
local notation "X" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "J" => boundaryStructure (E := E)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "toV" => toStrip G φ P s

include hRegular

theorem proper_given_bubbled_limit_is_original_stationary_disc
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some s) input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hBubble : (nativeBubbleVertices B).Nonempty)
    (hSource : ∀ n,(selectedSection G φ P hw hs (toV input output (u n)).val).linearization.index = 2) :
    input = output ∧
    (∃ (vDisc : Fin (B.val.edges+1)) (k : Option (Finset E))
      (d : HolomorphicDisc Iₛ (mixedStageLabels G k) (J k)),
      boundaryMaslov G φ k d.val.relClass = 2 ∧
      (k = none ∨ k = some s) ∧
      Nonempty (NativeOneDiscShape B none (some s) k d vDisc)) ∧
    ∀ᶠ n : ℕ in atTop, (D).configurationClass X (unaryInputs D none (some s) input) output (u n) =
      B.class D J := by
  classical
  let src n := (toV input output (u n)).val
  let hU := markedStripData G φ P s
  obtain ⟨hNoOne,hRaw,⟨C,hSplit⟩,hClass⟩ :=
    RetainedProperRead.proper_original_bubbled_readout G φ P hw hs h hSource
  obtain ⟨hCost,hOne⟩ := RetainedStageCost.stage_actual_bubble_cost G φ P h hNoOne hBubble
  obtain ⟨hExact,hZero⟩ := proper_stage_index_two_real_bubble_mass G φ P hw hRegular hs
    (src 0) (hSource 0) (fun i ↦ (C.raw i).input) (fun i ↦ (C.raw i).output) C.strip
    C.output_chord C.matched_chords C.input_chord (nativeBubbleMass B) hSplit hCost
  obtain ⟨vDisc,k,d,hd,hMaslov,hLbl,hOther⟩ := hOne hExact.le
  have hZero' (v : Fin (B.val.edges+1)) (h₂ : ((B.val.component v).ends D J).length = 2) :
      (B.val.component v).energy D J = 0 := by
    obtain ⟨i,rfl⟩ := (C.contains_all v).2 h₂
    exact (C.physical_energy i).symm.trans (hZero i).2.2
  obtain ⟨A⟩ := native_prune_saturated_bubbled_limit h hU hNoOne
    hRaw hZero' vDisc k d hd (fun v hv hl ↦ hOther v hv ((mem_nativeBubbleVertices B v).2 hl))
  have ⟨hIn,hOut⟩ := A.original_outgoing_incoming (by simp) h
  have hDiag := (raw_unary_stationary_surface_map hU A.strip A.main_energy_zero).1
  exact ⟨hIn.symm.trans (hDiag.trans hOut),⟨vDisc,k,d,hMaslov,hLbl,⟨A⟩⟩,hClass⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper.proper_given_bubbled_limit_is_original_stationary_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper.proper_given_bubbled_limit_is_original_stationary_disc
