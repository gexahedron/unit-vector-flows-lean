module

public import JainFirst.Pairwise.NativeCylindricalBrokenCharacters
public import JainFirst.Unconditional.ContinuationData.Interfaces
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Pairwise.HamiltonianImageStripWeights
import all JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper
import all JainFirst.Pairwise.NativeCylindricalGraphMaps
import all JainFirst.Floer.V4.Cards.Generators

/-! The already installed coefficient label on the full edge-first
cylinder is independent of the planar track.  Read both exact selected
moving tracks in that one label, retaining the actual time-one image,
all sphere factors and the unchanged upper support. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationMovingCoefficientLabels

open Floer Floer.V4 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.GraphCoefficients
open Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
open Pairwise.NativeCylindricalOriginalEnds Pairwise.CylindricalGraphBraneAttachment
open Pairwise.NativeCylindricalBroken.Characters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)

/-- The preexisting assembly retains the planar point and assembles the
two edge poles and all other coordinates in their original positions. -/
theorem originalCylinderAssembly_readback (p : CylindricalTarget edge) :
    originalCylinderAssembly edge p = (p.1.1, assemble edge (p.1.2,p.2)) := rfl

/-- The actual time-one image used by the original selected track. -/
def movingCoefficientHeightImage : Ambient E ≃ₜ Ambient E :=
  chordTimeOneHomeomorph
    (originalHeightData hRef upper hUpper a (∅,false))
    (sphereProductForm_isSymplectic (Dart E))

omit [DecidableEq E] in
/-- The actual moved graph support is the image under the same named
time-one map used by the coefficient construction. -/
theorem originalMovedLower_eq_coefficientHeightImage :
    originalMovedLower G hRef upper hUpper a =
      movingCoefficientHeightImage hRef upper hUpper a '' G.vertexConstraint := rfl

/-- Exactly the already installed coefficient label, not a new brane. -/
abbrev movingCoefficientLower : Set (CylindricalTarget edge) :=
  commonLowerLabel G edge (movingCoefficientHeightImage hRef upper hUpper a)

local notation "L" => movingCoefficientLower G edge hRef upper hUpper a

/-- The common lower coefficient brane is literally pulled back from the
moved full-dart cylinder, even on the unbounded sides. -/
theorem movingCoefficientLower_eq_preimage :
    L = originalCylinderAssembly edge ⁻¹'
      imageCylinderLabel G (movingCoefficientHeightImage hRef upper hUpper a) := rfl

/-- Any physical profile retains all original compact factors and lands in
the same coefficient support. No smoothness or finite-window restriction
on the planar profile is needed for this containment. -/
theorem physicalProfile_subset_movingCoefficientLower (prof : ℝ → ℝ) :
    cobordismFixedBoundaryLower prof
      (compactSupport edge (originalMovedLower G hRef upper hUpper a)) ⊆ L := by
  intro z hz
  change assemble edge (z.1.2,z.2) ∈ originalMovedLower G hRef upper hUpper a
  exact hz.2

/-- The enlarged coefficient support is closed, so all actual limits of
these original moving traces have the same fixed label. -/
theorem isClosed_movingCoefficientLower : IsClosed L := by
  have hc := (movingCoefficientHeightImage hRef upper hUpper a).isClosedMap _
    (isClosed_vertexConstraint G)
  exact hc.preimage (originalFullProjection edge).continuous

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The exact selected forward/reverse tracks at every compactified
source point, including the full original end paths. -/
theorem selectedTrack_subset_movingCoefficientLower (forward : Bool) (q : ChordInterval) :
    Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
      G edge hRef upper hUpper W a forward q ⊆ L :=
  physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _

/-- The original baseline K tracks use the same coefficient cylinder. -/
theorem originalTrack_subset_movingCoefficientLower (forward : Bool) (q : ChordInterval) :
    JainFirst.Unconditional.ContinuationData.movingLowerTrack G edge hRef upper hUpper W a forward q ⊆ L :=
  physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _

/-- The exact finite-neck clocks in both directions use that same fixed
label, for every original neck and all its points. -/
theorem relativeTrack_subset_movingCoefficientLower (forward : Bool) (T : ℝ)
    (q : ChordInterval) :
    Pairwise.NativeRelativeContinuationMoving.lowerTrack
      G edge hRef upper hUpper W a forward T q ⊆ L :=
  physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _

variable (hR) [Fact (R < 1 / 8)]

/-- The two attached labels are exactly the labels of the already
constructed common coefficient evaluation; the upper one was not widened. -/
theorem commonLabels_eq_nativeSupports (s : Finset E) :
    commonLabels G edge (movingCoefficientHeightImage hRef upper hUpper a) hR s =
      stripLabels L (upperBrane edge hR s).support := by
  rw [commonLabels, upperBrane_support]

end JainFirst.Unconditional.ContinuationMovingCoefficientLabels

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.selectedTrack_subset_movingCoefficientLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.selectedTrack_subset_movingCoefficientLower

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.relativeTrack_subset_movingCoefficientLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.relativeTrack_subset_movingCoefficientLower

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.commonLabels_eq_nativeSupports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.commonLabels_eq_nativeSupports
