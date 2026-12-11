module

public import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientLabelHomotopy
public import JainFirst.Unconditional.ContinuationLevelClass.PolygonClassLabelRetraction

/-!
# Injectivity of the actual graph-to-coefficient polygon map

The literal lower graph inclusion has the vertical retraction already
constructed in MovingCoefficientLabelHomotopy. The actual upper support
uses its identity map. Their labelled-chain coproduct therefore satisfies
the full polygon-class injectivity criterion, including arbitrary end
boundaries.

The target here is the exact native-support presentation of the installed
common coefficient labels. The existing commonLabels_eq_nativeSupports
identifies that presentation with the installed labels. Equality between
classes in two different original graph-labelled modules is not asserted.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
open Pairwise.CylindricalGraphBraneAttachment
open Pairwise.NativeCylindricalBroken.Characters ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000

private theorem stripLabels_inclusion_injective_of_lower_retraction
    {M : Type} [TopologicalSpace M] (lo low high : Set M)
    (h : ∀ b, stripLabels lo high b ⊆ stripLabels low high b)
    (e : ContinuousMap.HomotopyEquiv lo low)
    (hForward : e.toFun = ContinuousMap.inclusion (h false))
    (hRetraction : e.invFun.comp (ContinuousMap.inclusion (h false)) =
      ContinuousMap.id lo) :
    Function.Injective (PolygonClass.map
      (X := TopCat.of M) (Y := TopCat.of M)
      (stripLabels lo high) (stripLabels low high)
      (𝟙 (TopCat.of M)) id (by
        intro b z hz
        change z ∈ stripLabels low high b
        exact h b hz)) := by
  let E : ∀ b, ContinuousMap.HomotopyEquiv
      (stripLabels lo high b) (stripLabels low high b) :=
    fun b ↦ Bool.rec e (ContinuousMap.HomotopyEquiv.refl high) b
  apply PolygonClass.inclusion_map_injective_of_label_retractions
    (X := TopCat.of M) (stripLabels lo high) (stripLabels low high) h E
  · intro b
    cases b with
    | false => exact hForward
    | true =>
      ext z
      rfl
  · intro b
    cases b with
    | false => exact hRetraction
    | true =>
      ext z
      rfl

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)

local notation "Target" => CylindricalTarget edge
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Track" prof:max => cobordismFixedBoundaryLower prof
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))

/-- The actual label map enlarges only the lower support; it is identity
on the ambient cylinder, the two label indices, and the upper support. -/
theorem physicalProfile_coefficientLabels_subset (prof : ℝ → ℝ) :
    ∀ b, stripLabels (Track prof) High b ⊆ stripLabels Low High b := by
  intro b
  cases b with
  | false =>
    exact physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a prof
  | true => exact Set.Subset.refl High

/-- Equality after the literal coefficient inclusion implies equality
of the full original graph-labelled integral polygon classes. Neither
class is required to have zero end data. -/
theorem physicalProfile_coefficientClass_injective
    (prof : ℝ → ℝ) (hprof : Continuous prof) :
    Function.Injective (PolygonClass.map
      (X := TopCat.of Target) (Y := TopCat.of Target)
      (stripLabels (Track prof) High) (stripLabels Low High)
      (𝟙 (TopCat.of Target)) id (by
        intro b z hz
        change z ∈ stripLabels Low High b
        exact physicalProfile_coefficientLabels_subset
          G edge hRef upper hUpper a hR s prof b hz)) := by
  obtain ⟨e,hForward,hRetraction,_⟩ :=
    exists_physicalProfile_label_homotopyEquiv G edge hRef upper hUpper a prof hprof
  exact stripLabels_inclusion_injective_of_lower_retraction (Track prof) Low High
    (physicalProfile_coefficientLabels_subset G edge hRef upper hUpper a hR s prof)
    e hForward hRetraction

variable (W : NativeCylindricalTestWindow hR)

/-- The same injectivity holds for each original selected-track slice,
with continuity supplied by its actual smooth profile. -/
theorem selectedTrack_coefficientClass_injective (forward : Bool) (q : ChordInterval) :
    Function.Injective (PolygonClass.map
      (X := TopCat.of Target) (Y := TopCat.of Target)
      (stripLabels
        (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef upper hUpper W a forward q) High)
      (stripLabels Low High) (𝟙 (TopCat.of Target)) id (by
        intro b z hz
        change z ∈ stripLabels Low High b
        exact physicalProfile_coefficientLabels_subset G edge hRef upper hUpper a hR s
          (Pairwise.NativeCylindricalSelectedComparison.movingProfile W forward q) b hz)) := by
  obtain ⟨e,hForward,hRetraction,_⟩ :=
    exists_selectedTrack_label_homotopyEquiv G edge hRef upper hUpper a W forward q
  exact stripLabels_inclusion_injective_of_lower_retraction _ Low High
    (physicalProfile_coefficientLabels_subset G edge hRef upper hUpper a hR s
      (Pairwise.NativeCylindricalSelectedComparison.movingProfile W forward q))
    e hForward hRetraction

/-- Every original finite-neck relative slice has the same full-class
injectivity, for the caller's neck, direction, and compactified point. -/
theorem relativeTrack_coefficientClass_injective
    (forward : Bool) (T : ℝ) (q : ChordInterval) :
    Function.Injective (PolygonClass.map
      (X := TopCat.of Target) (Y := TopCat.of Target)
      (stripLabels
        (Pairwise.NativeRelativeContinuationMoving.lowerTrack
          G edge hRef upper hUpper W a forward T q) High)
      (stripLabels Low High) (𝟙 (TopCat.of Target)) id (by
        intro b z hz
        change z ∈ stripLabels Low High b
        exact physicalProfile_coefficientLabels_subset G edge hRef upper hUpper a hR s
          (Pairwise.NativeRelativeContinuationMoving.profile W forward T q) b hz)) := by
  obtain ⟨e,hForward,hRetraction,_⟩ :=
    exists_relativeTrack_label_homotopyEquiv G edge hRef upper hUpper a W forward T q
  exact stripLabels_inclusion_injective_of_lower_retraction _ Low High
    (physicalProfile_coefficientLabels_subset G edge hRef upper hUpper a hR s
      (Pairwise.NativeRelativeContinuationMoving.profile W forward T q))
    e hForward hRetraction

end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.physicalProfile_coefficientLabels_subset
#print axioms JainFirst.Unconditional.ContinuationLevelClass.physicalProfile_coefficientClass_injective
#print axioms JainFirst.Unconditional.ContinuationLevelClass.selectedTrack_coefficientClass_injective
#print axioms JainFirst.Unconditional.ContinuationLevelClass.relativeTrack_coefficientClass_injective
