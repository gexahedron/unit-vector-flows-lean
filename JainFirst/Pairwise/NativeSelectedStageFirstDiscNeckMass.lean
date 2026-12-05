module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscSource
public import JainFirst.Pairwise.TrineHeightCriticalClassMass

/-! # Actual first-disc exterior mass

This applies the previously proved geometric neck engine to the same actual
ordinary-stage critical source, original branes and physical first-disc witness.
No target containment, neck estimate or marked-node identity is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

include φ in
omit [DecidableEq E] in
/-- The critical profile produces small physical neck energy at one
fixed normalized radius, on the original first-disc subsequence. -/
theorem physicalFirstBubble_small_fixed_exterior
    {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
    {u : ℕ → Strip D input output} (P : CriticalBoundaryProfile G u)
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi)) {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ S : Set ℂ, S ⊆ (w.fixedFootprint R n)ᶜ →
      (∫ z in S, (P.shiftedSource (w.sub n)).complexDensity z) < η :=
  w.exists_fixedFootprint_uniform_small_complement (P.physicalFirstBubble_full_area (φ := φ) w) hη


end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
