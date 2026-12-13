module

import all TauCeti.Geometry.Symplectic.Floer.Pregluing

public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice
public import JainFirst.Validation.CompositionActualHeldNativeRows

/-! Translate the strip argument of a preglue only to estimate unweighted first jets. No completed space or exponential weight is translated. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology Metric
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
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


theorem end_chartPreglue {γ : C(ChordInterval,M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (hH : ∀ t x, P.hamiltonian (t,x) = 0) (a b : C(Square,M))
    (τ : ℝ) (z : Point) (hz : z ∈ S₀) :
    StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (C.straight a) (C.straight b) τ z =
    StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph (stripMap a) (stripMap b) τ z := by
  have ha : z + (τ,0) ∈ S₀ := by change z.2 + 0 ∈ Icc (0:ℝ) 1; rwa [add_zero]
  have hb : z - (τ,0) ∈ S₀ := by change z.2 - 0 ∈ Icc (0:ℝ) 1; rwa [sub_zero]
  simp only [StripGluing.chartPreglue, TauCeti.Floer.preglue, comp_apply,
    zeroCoordinates_straight_eq C hH a ha,zeroCoordinates_straight_eq C hH b hb]

variable {x y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (hH : ∀ t x, P.hamiltonian (t,x) = 0)

include hH in
theorem negative_held_cut {input : C(ChordInterval,M)}
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    {R₀ : ℝ} (h : NegativeBreakingPreglueAt C w u R₀) :
    HeldCut C u.map w.map (fun τ ↦ compactStripShift (-τ) (negativeBreakingPreglue C w u (2*τ))) := by
  filter_upwards [eventually_ge_atTop (R₀ / 2)] with τ hτ
  have ht := h.at_length (2*τ) (by linarith)
  rintro ⟨q,t⟩
  rcases JainFirst.Unconditional.ContinuationBreakingPreglue.chordInterval_cases q with
    rfl | rfl | ⟨s,rfl⟩
  · simp only [compactifyStrip_start,compactStripShift_apply,lengthShift_start,
      ht.atOutput,u.atOutput]
  · simp only [compactifyStrip_finish,compactStripShift_apply,lengthShift_finish,
      ht.atInput,w.atInput]
  rw [compactifyStrip_finite,compactStripShift_finite]
  have hp := ht.formula (s+(-τ),t.val) t.property
  have ht' : chordParameter t.val = t := projIcc_of_mem zero_le_one t.property
  unfold stripMap at hp
  rw [ht'] at hp
  rw [hp,ChordFlowCoordinates.negativeFormula,zeroCoordinates_flow_eq C hH t.property,
    ChordFlowCoordinates.negativeSplice,show 2*τ / 2 = τ by ring,
    show (s+(-τ),t.val) + (τ,(0:ℝ)) = (s,t.val) from Prod.ext (by simp) (by simp)]
  exact end_chartPreglue C hH _ _ τ (s,t.val) t.property

include hH in
theorem positive_held_cut {output : C(ChordInterval,M)}
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    {R₀ : ℝ} (h : PositiveBreakingPreglueAt C w u R₀) :
    HeldCut C w.map u.map (fun τ ↦ compactStripShift τ (positiveBreakingPreglue C w u (2*τ))) := by
  filter_upwards [eventually_ge_atTop (R₀ / 2)] with τ hτ
  have ht := h.at_length (2*τ) (by linarith)
  rintro ⟨q,t⟩
  rcases JainFirst.Unconditional.ContinuationBreakingPreglue.chordInterval_cases q with
    rfl | rfl | ⟨s,rfl⟩
  · simp only [compactifyStrip_start,compactStripShift_apply,lengthShift_start,
      ht.atOutput,w.atOutput]
  · simp only [compactifyStrip_finish,compactStripShift_apply,lengthShift_finish,
      ht.atInput,u.atInput]
  rw [compactifyStrip_finite,compactStripShift_finite]
  have hp := ht.formula (s+τ,t.val) t.property
  have ht' : chordParameter t.val = t := projIcc_of_mem zero_le_one t.property
  unfold stripMap at hp
  rw [ht'] at hp
  rw [hp,ChordFlowCoordinates.positiveFormula,zeroCoordinates_flow_eq C hH t.property,
    ChordFlowCoordinates.positiveSplice,show 2*τ / 2 = τ by ring,
    show (s+τ,t.val) - (τ,(0:ℝ)) = (s,t.val) from Prod.ext (by simp) (by simp)]
  exact end_chartPreglue C hH _ _ τ (s,t.val) t.property

end JainFirst.Unconditional.ContinuationBreakingFrames
