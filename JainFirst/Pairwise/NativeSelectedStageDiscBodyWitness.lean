module

public import JainFirst.Pairwise.NativeSelectedStageDiscBody
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscSource
public import JainFirst.Pairwise.TrineHeightCriticalNeckMass

/-!
# The same first-disc witness supplies the full original retained body

The critical index-two selection already determines its stationary principal,
source subsequence and longitudinal shifts. The physical first-disc witness
exhausts the source's original energy; its own footprint theorem therefore
controls the entire complement. This supplies punctured uniform convergence
on the full compactified square, including both complete Hamiltonian ends,
without a further extraction or a body-convergence assumption.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 StripCompactness NativeStageDiscBody
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
  {input output : mixedStageChord G (P.data stage) stage}
  {u : ℕ → Strip (P.data stage) input output}
  (C : CriticalBoundaryProfile G u)

/-- The selected body converges uniformly away from its actual attaching
point on the complete native compact square, on the very same first-disc
subsequence. In particular neither an entire-tail estimate nor a replacement
principal is supplied as a premise. -/
theorem physicalFirstBubble_compact_body {upper : Bool}
    (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
      upper C.point (2 * Real.pi)) :
    ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z : ChordInterval × ChordInterval,
        ρ ≤ dist z (stripParameter C.point.re, chordParameter C.point.im) →
          dist ((C.shiftedSource (w.sub n)).map z) (C.principalStrip.map z) < η := by
  apply ordinaryStage_compact_body_of_exterior_mass G φ P
    (fun n ↦ C.shiftedSource (w.sub n)) C.principalStrip C.principalStrip_stationary
    (fun n ↦ (C.shiftedSource_energy (w.sub n)).le) C.point
  · exact nativeProfileLocallyUniformOn_subsequence C.shiftedSource_local_convergence
      w.strictMono.tendsto_atTop
  · exact w.mass_outside_ball_tendsto_zero (C.physicalFirstBubble_full_area (φ := φ) w) zero_lt_one

end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
