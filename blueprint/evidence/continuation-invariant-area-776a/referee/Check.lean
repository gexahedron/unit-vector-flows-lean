module

public import JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaApplication
import Lean

/-!
# Independent consumer of the original relative invariant-area theorem

The continuation necks and both relative parameters may vary arbitrarily
along a sequence. One original chart pair serves the entire sequence. For
each supplied native strip we retain one of the theorem's actual cap records,
and then choose a diagonal cut past any requested sequence index with any
prescribed positive error tolerance. No common cut location or uniform rate
over the varying solutions is assumed.

This consumer does not identify classes at distinct cuts and does not add a
new blueprint action. It checks the quantifier order and the physical class
used by the selected relative application.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeContinuationInvariantAreaReferee

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

/-- Separate convergence for each row permits a diagonal cut; it does not
assert one cutoff uniformly for all rows. -/
theorem exists_diagonal_cut (error : ℕ → ℕ → ℝ)
    (herror : ∀ m, Tendsto (error m) atTop (𝓝 0))
    (η : ℕ → ℝ) (hη : ∀ m, 0 < η m) :
    ∃ cut : ℕ → ℕ, (∀ m, m ≤ cut m) ∧
      ∀ m, |error m (cut m)| < η m := by
  classical
  have hex : ∀ m, ∃ N : ℕ, ∀ k ≥ N, |error m k| < η m := by
    intro m
    apply eventually_atTop.1
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.1 (herror m) (η m) (hη m))
  choose N hN using hex
  exact ⟨fun m ↦ max m (N m), fun m ↦ le_max_left _ _,
    fun m ↦ hN m _ (le_max_right _ _)⟩

open Floer Floer.V4 Analysis Unconditional.ContinuationData
  GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers NativeRelativeContinuationMoving
  NativeContinuationBoundaryCollar NativeContinuationEndpointChain
  NativeCylindricalSelectedComparison

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "FixedUpper" =>
  NativeInterface.V2.BraneData.support (upperBrane edge hR s)

/-- An arbitrary sequence of original relative strips, including unbounded
necks, admits small invariant-area corrections on diagonally chosen original
cuts. The chart pair precedes the whole sequence and no geometric premise is
added to the original selected-family hypotheses. -/
theorem selectedRelative_diagonal_invariantArea_cuts
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (input output : HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack
        G edge hRef Up hUp WB axes forward chordStart) FixedUpper) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∀ (T : ℕ → ℝ) (_hT : ∀ m, 0 ≤ T m)
        (c : ℕ → HilbertParameters × HilbertParameters)
        (u : ∀ m, ContinuationStrip
          (translatedData Kfirst.family Ksecond.family bfirst bsecond (T m) (c m))
          (lowerTrack G edge hRef Up hUp WB axes forward (T m))
          (fun _ ↦ FixedUpper) input.val output.val),
        let hPhysicalClock (m : ℕ) : ContDiff ℝ ∞
            (fun r : ℝ ↦ compactClock forward (T m) (stripParameter r)) :=
          (contDiff_compactClock_stripParameter forward).comp
            (contDiff_const.prodMk contDiff_id)
        ∃ caps : ∀ m, SameEndFullProductEndpointCaps WB forward (u m) LowerFibre FixedUpper
          ψminus ψplus (fun r ↦ compactClock forward (T m) (stripParameter r))
            (-(T m)) (T m + 1),
          ∃ hSewn : ∀ m, (caps m).SewnReadbacks WB,
            ∀ (η : ℕ → ℝ), (∀ m, 0 < η m) →
            ∃ cut : ℕ → ℕ, (∀ m, m ≤ cut m) ∧
              ∀ m,
                |fixedBoundaryArea G φ edge hRef Up hUp WB s axes
                    ((caps m).cappedWindow WB (hPhysicalClock m)
                      (fun _ ↦ rfl) (fun _ ↦ rfl) (hSewn m) (cut m)).polygonClass -
                  actualStripAndCollarArea WB (compactClock forward (T m)) (u m)
                    ((caps m).negativeCut (cut m)) ((caps m).positiveCut (cut m))| < η m := by
  classical
  obtain ⟨n, ψminus, ψplus, hCaps⟩ :=
    selectedRelativeContinuation_invariantAreaCorrection_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he Kfirst Ksecond bfirst bsecond input output
  refine ⟨n, ψminus, ψplus, ?_⟩
  intro T hT c u
  dsimp only
  let hPhysicalClock (m : ℕ) : ContDiff ℝ ∞
      (fun r : ℝ ↦ compactClock forward (T m) (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp
      (contDiff_const.prodMk contDiff_id)
  have hCases (m : ℕ) := hCaps 1 zero_lt_one (T m) (hT m) (c m) (u m)
  dsimp only at hCases
  let caps (m : ℕ) := (hCases m).choose
  let hSewn (m : ℕ) : (caps m).SewnReadbacks WB := (hCases m).choose_spec.choose
  refine ⟨caps, hSewn, ?_⟩
  intro η hη
  let error (m k : ℕ) : ℝ :=
    fixedBoundaryArea G φ edge hRef Up hUp WB s axes
        ((caps m).cappedWindow WB (hPhysicalClock m)
          (fun _ ↦ rfl) (fun _ ↦ rfl) (hSewn m) k).polygonClass -
      actualStripAndCollarArea WB (compactClock forward (T m)) (u m)
        ((caps m).negativeCut k) ((caps m).positiveCut k)
  have herror (m : ℕ) : Tendsto (error m) atTop (𝓝 0) :=
    (hCases m).choose_spec.choose_spec.2.2.1
  exact exists_diagonal_cut error herror η hη

end JainFirst.Pairwise.NativeContinuationInvariantAreaReferee

#print axioms JainFirst.Pairwise.NativeContinuationInvariantAreaReferee.exists_diagonal_cut
#print axioms JainFirst.Pairwise.NativeContinuationInvariantAreaReferee.selectedRelative_diagonal_invariantArea_cuts

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[
      `JainFirst.Pairwise.NativeContinuationInvariantAreaReferee.exists_diagonal_cut,
      `JainFirst.Pairwise.NativeContinuationInvariantAreaReferee.selectedRelative_diagonal_invariantArea_cuts] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive axiom in independent consumer {name}: {axiomName}"
