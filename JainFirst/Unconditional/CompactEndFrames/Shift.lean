module
public import JainFirst.Unconditional.CompactCompositionFrames.Retained
public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic

public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main

/-! Identify both original compactified preglues, including their two end faces. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology Metric
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingZeroReadback

open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.BlockG2 (lengthShift_start lengthShift_finish)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
set_option Elab.async false
set_option maxRecDepth 4096

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip


variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}



variable {x y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ x.val V)

theorem negative_shift {input : C(ChordInterval,M)}
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) {R : ℝ}
    (h : NegativeBreakingPreglueAtLength C w u R) (hg : Good C u.map w.map (R/2)) :
    negativeBreakingPreglue C w u R = compactStripShift (R/2) (splice C u.map w.map (R/2)) := by
  apply map_eq_of_stripMap_eqOn
  rintro ⟨s,t⟩ hz
  rw [h.formula (s,t) hz,stripMap_compactStripShift,hg.read _ (show (s+R/2,t) ∈ S₀ from hz)]
  simp only [ChordFlowCoordinates.negativeFormula,ChordFlowCoordinates.negativeSplice,
    formula,Prod.mk_add_mk,add_zero]

theorem positive_shift {output : C(ChordInterval,M)}
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) {R : ℝ}
    (h : PositiveBreakingPreglueAtLength C w u R) (hg : Good C w.map u.map (R/2)) :
    positiveBreakingPreglue C w u R = compactStripShift (-(R/2)) (splice C w.map u.map (R/2)) := by
  apply map_eq_of_stripMap_eqOn
  rintro ⟨s,t⟩ hz
  rw [h.formula (s,t) hz,stripMap_compactStripShift,hg.read _ (show (s+ -(R/2),t) ∈ S₀ from hz)]
  simp only [ChordFlowCoordinates.positiveFormula,ChordFlowCoordinates.positiveSplice,
    formula,Prod.mk_sub_mk,sub_zero,← sub_eq_add_neg]


end JainFirst.Unconditional.CompactEndFrames
