module

public import JainFirst.Pairwise.NativeContinuationEndpointActualChain

/-!
# Integration over the actual three-piece endpoint chain

The smooth integration cochain evaluates the literal negative cap, finite
window and oppositely oriented positive cap with those same signs. Thus
the correction to the window integral is the difference of the two actual
cap integrals. This is a chain-level calculation; it does not assert an
identification with a whole-strip relative homology class.
-/

@[expose] public noncomputable section

open Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Bool → Set M} (C : SmoothCappedWindow I L)

/-- Integration of the actual smooth ambient chain, with its original
orientation, equals the sum of the three literal square integrals. -/
theorem integrationIntCochain_ambientChain (σ : SmoothForm I M ℝ 2) :
    (integrationIntCochain σ.val).hom C.ambientChain =
      (∫ z in unitSquare, planeAreaDensity σ.val C.negative z) +
        (∫ z in unitSquare, planeAreaDensity σ.val C.window z) -
        ∫ z in unitSquare, planeAreaDensity σ.val C.positive z := by
  rw [ambientChain, map_sub, map_add,
    integrationIntCochain_squareSmoothChain,
    integrationIntCochain_squareSmoothChain,
    integrationIntCochain_squareSmoothChain]

/-- The correction to the common finite window is the difference of the
integrals of the same two attached caps. -/
theorem integrationIntCochain_ambientChain_sub_window (σ : SmoothForm I M ℝ 2) :
    (integrationIntCochain σ.val).hom C.ambientChain -
        (∫ z in unitSquare, planeAreaDensity σ.val C.window z) =
      (∫ z in unitSquare, planeAreaDensity σ.val C.negative z) -
        ∫ z in unitSquare, planeAreaDensity σ.val C.positive z := by
  rw [C.integrationIntCochain_ambientChain]
  ring

/-- A bound for the absolute areas of these exact caps bounds the actual
chain correction; no new window or chain witness is substituted. -/
theorem abs_integrationIntCochain_ambientChain_sub_window_lt
    (σ : SmoothForm I M ℝ 2) {η : ℝ}
    (hCaps : |∫ z in unitSquare, planeAreaDensity σ.val C.negative z| +
      |∫ z in unitSquare, planeAreaDensity σ.val C.positive z| < η) :
    |(integrationIntCochain σ.val).hom C.ambientChain -
      (∫ z in unitSquare, planeAreaDensity σ.val C.window z)| < η := by
  rw [C.integrationIntCochain_ambientChain_sub_window]
  exact lt_of_le_of_lt (abs_sub _ _) hCaps

end JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow
