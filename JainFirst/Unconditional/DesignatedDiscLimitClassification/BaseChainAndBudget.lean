module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBaseRead
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

/-! The empty-stage index/energy budget is attached to the actual
given physical chain before importing disc cost and pruning. The same
product Q, δ, complete original chords and original class are retained. -/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification.BaseChainAndBudget

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov JainFirst.Pairwise.NativeBaseStageRetained
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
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
local notation "toV" => toStrip G φ P s
local notation "Chord" => mixedStageChord G (P.data s) s
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

theorem base_actual_chain_and_physical_bubble_budget
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : JainFirst.Pairwise.NativeBaseStageRetained.BaseModelWeightCap G φ εL cap) (hδcap : δ < cap)
    (Q : ∀ (i o : Chord) (w : Strip (P.data s) i o), Choice i o w)
    {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (D).Configurations X (unaryInputs D none (some s) input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X (unaryInputs D none (some s) input) output u B)
    (hSource : ∀ n, (fderiv ℝ (Q input output (toV input output (u n)).val).chart.sectionMap
      (Q input output (toV input output (u n)).val).center).index = 2) :
    (∀ v, ((B.val.component v).ends D J).length ≠ 1) ∧
    (∃ C : NativeBubbledMainChain (a := none) (b := some s) B input output,
      2 * Real.pi ≤ nativeBubbleMass B →
        nativeBubbleMass B = 2 * Real.pi ∧ ∀ i, (C.strip i).energy = 0) ∧
    ∀ᶠ n : ℕ in atTop, (D).configurationClass X (unaryInputs D none (some s) input) output (u n) =
      B.class D J := by
  let src (n : ℕ) : Strip (P.data s) input output := (toV input output (u n)).val
  obtain ⟨hNoOne,_,⟨C,hSplit⟩,hClass⟩ :=
    RetainedBaseRead.base_original_bubbled_readout G φ P hPacket hRelative Q
      (input := input) (output := output) (u := u) (B := B) h hSource
  refine ⟨hNoOne,⟨C,fun hCost ↦ ?_⟩,hClass⟩
  obtain ⟨hExact,hZero⟩ := base_original_index_two_real_bubble_mass G φ P hPacket hRelative
    hCap hδcap Q (input := input) (output := output) (src 0) (hSource 0) (N := C.N)
    (fun i ↦ (C.raw i).input) (fun i ↦ (C.raw i).output)
    C.strip C.output_chord C.matched_chords C.input_chord (nativeBubbleMass B) hSplit hCost
  exact ⟨hExact,fun i ↦ (hZero i).2⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification.BaseChainAndBudget

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.BaseChainAndBudget.base_actual_chain_and_physical_bubble_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.BaseChainAndBudget.base_actual_chain_and_physical_bubble_budget
