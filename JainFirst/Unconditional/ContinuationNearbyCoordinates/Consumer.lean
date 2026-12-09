module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Paper

/-!
# Expanded consumer of the nearby-coordinate conclusion

This consumer makes the quantifier order, original source, exact compactified
map equality and coordinate-value bound visible without leaving them behind
the name `NearbyCoordinates`. The continuous representative is the one read
from that very source state. The conclusion makes no assertion about its
weighted Sobolev norm.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {preglue : ℝ → C(ChordInterval × ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

/-- Expanded original contract and pointwise readback of its bound.
Apply this to either component of any of the nine branches of
`paperNearbyCoordinates`. Neither the frame family nor its weight changes. -/
theorem nearby_original_contract
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (h : NearbyCoordinates T) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N : ℝ, ∃ hN : T.start ≤ N,
      ∀ (R : ℝ) (hR : N ≤ R) (v : ContinuationStrip K lower upper input output),
        dist v.map (preglue R) < η →
        ∃ y : StripW1p δ (T.frames R (hN.trans hR)).planes 4,
          y ∈ (T.frames R (hN.trans hR)).tube.region ∧
          y ∈ (T.frames R (hN.trans hR)).tube.core ∧
          (T.frames R (hN.trans hR)).tube.map y = v.map ∧
          ∃ ξ : (ℝ × ℝ) →ᵇ X,
            ξ = (T.frames R (hN.trans hR)).tube.fullBoundedValue y ∧
            ‖ξ‖ ≤ C * dist v.map (preglue R) ∧
            ∀ z : ℝ × ℝ, ‖ξ z‖ ≤ C * dist v.map (preglue R) := by
  obtain ⟨η, hη, C, hC, N, hN, hRead⟩ := h
  refine ⟨η, hη, C, hC, N, hN, ?_⟩
  intro R hR v hv
  obtain ⟨y, hyR, hyC, hyMap, hyBound⟩ := hRead R hR v hv
  refine ⟨y, hyR, hyC, hyMap, _, rfl, hyBound, ?_⟩
  intro z
  exact (BoundedContinuousFunction.norm_coe_le_norm _ z).trans hyBound

end JainFirst.Unconditional.ContinuationNearbyCoordinates
