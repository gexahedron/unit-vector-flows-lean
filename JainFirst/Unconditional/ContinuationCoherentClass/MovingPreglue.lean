module

public import JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClass
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClass
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts
public import JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesMoving
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces

/-!
# Original moving continuation preglue class addition

Both breaking signs and both selected moving directions use the same
physical preglue and its original chord-flow coordinates. The actual lower
track and endpoint graph are included in the already installed lower
coefficient cylinder. Its retractions and the original upper retractions
are constructed, and the selected family's exact collars supply the
geometric hypotheses. Nothing about the desired class identity is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 Analysis NativeInterface.V2 Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {r : ℝ} (hr : 0 < r) [Fact (r < 1 / 8)]
  (W : NativeCylindricalTestWindow hr) (a : Dart E → Vec3)
  (s : Finset E) (forward : Bool)

local notation "CI" => ChordInterval
local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => (upperBrane edge hr s).support
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack
  G edge hRef upper hUpper W a forward

variable {A : StripData Form}
  (K : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hr W s a A forward)
  (c : HilbertParameters)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

/-- The actual negative preglue's coefficient class is the sum of its
autonomous end class and its unchanged moving continuation class. This
holds for every original selected member, direction and full chord pair. -/
theorem eventually_selectedMoving_negativePreglue_class_add
    {input : C(CI,Target)} {middle output : HamiltonianChord A (Track chordStart) High}
    (C : ChordFlowCoordinates A (Track chordStart) High middle.val X)
    (w : ContinuationStrip (K.family.data c) Track (fun _ ↦ High) input middle.val)
    (u : Strip A middle output) :
    ∀ᶠ R : ℝ in atTop, ∀ g : NegativeBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels Low High) false true (negativeBreakingPreglue C w u R)
        (fun t ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward t (g.atLower t)) g.atUpper =
        (coefficientView (fun _ ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward chordStart) u.toContinuation).polygonClass +
        (movingStripCoefficientView G edge hRef upper hUpper hr W s a forward w).polygonClass := by
  let hLow := selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward
  obtain ⟨retr⟩ := nonempty_movingCoefficientRetracts G φ edge hRef upper hUpper a hr s
    ⟨w.map (0,0), hLow 0 (w.atLower 0)⟩ ⟨w.map (0,1), w.atUpper 0⟩
  exact eventually_negativeMovingPreglue_signedClass_add C w u (hLow chordStart) hLow retr
    (isClosed_movingCoefficientLower G edge hRef upper hUpper a)
    (isClosed_movingCoefficientUpper edge hr s)
    (movingNegativeExactCollar G φ edge hr hRef upper hUpper W a
      (K.family.exact_negative c) forward s K.lower_negative_collar)

/-- The actual positive preglue has the same original coefficient-class
sum in its positive order. The original upper support and both full
endpoint paths are retained. -/
theorem eventually_selectedMoving_positivePreglue_class_add
    {output : C(CI,Target)} {middle input : HamiltonianChord A (Track chordFinish) High}
    (C : ChordFlowCoordinates A (Track chordFinish) High middle.val X)
    (w : ContinuationStrip (K.family.data c) Track (fun _ ↦ High) middle.val output)
    (u : Strip A input middle) :
    ∀ᶠ R : ℝ in atTop, ∀ g : PositiveBreakingPreglueAtLength C w u R,
      signedSquareClass (stripLabels Low High) false true (positiveBreakingPreglue C w u R)
        (fun t ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward t (g.atLower t)) g.atUpper =
        (movingStripCoefficientView G edge hRef upper hUpper hr W s a forward w).polygonClass +
        (coefficientView (fun _ ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a W forward chordFinish) u.toContinuation).polygonClass := by
  let hLow := selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a W forward
  obtain ⟨retr⟩ := nonempty_movingCoefficientRetracts G φ edge hRef upper hUpper a hr s
    ⟨w.map (0,0), hLow 0 (w.atLower 0)⟩ ⟨w.map (0,1), w.atUpper 0⟩
  exact eventually_positiveMovingPreglue_signedClass_add C w u (hLow chordFinish) hLow retr
    (isClosed_movingCoefficientLower G edge hRef upper hUpper a)
    (isClosed_movingCoefficientUpper edge hr s)
    (movingPositiveExactCollar G φ edge hr hRef upper hUpper W a
      (K.family.exact_positive c) forward s K.lower_positive_collar)

end JainFirst.Unconditional.ContinuationCoherentClass
