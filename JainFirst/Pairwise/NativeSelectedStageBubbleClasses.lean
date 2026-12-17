module

public import JainFirst.Pairwise.MixedStageDiscClassDifference

/-!
# Original two-sided bubble classes and their native determinant sum

The full relative class on each original physical boundary is included in the
original closed labelled group, without replacing it by a degree vector. A
finite geometric source-minus-principal class defect retains those same
classes and computes their exact native determinant Maslov sum. This is a
class identity, without assumptions about an analytic index or energy defect.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => Dart E → UnitSphere
local notation "L" s:max => stripLabels G.vertexConstraint (edgeStage s)
local notation "A" => TopCat.of Mₛ

/-- The native determinant index on either of the original physical sides. -/
def nativeSelectedStageBoundaryMaslov (s : Finset E) (side : Bool)
    (B : DiscClass ((L s) side)) : ℤ :=
  match side with
  | false => mixedStageDiscMaslov G φ none B
  | true => mixedStageDiscMaslov G φ (some s) B

/-- Include the same full relative class into the original closed labelled
class group, preserving the physical lower/upper label. -/
def nativeSelectedStageBoundaryClosedClass (s : Finset E) (side : Bool)
    (B : DiscClass ((L s) side)) :
    (PolygonClass.boundary (X := A) (mixedStageLabels G)).ker := by
  cases side with
  | false => exact ⟨PolygonClass.disc (X := A) (mixedStageLabels G) none B,
      PolygonClass.boundary_disc (X := A) (mixedStageLabels G) none B⟩
  | true => exact ⟨PolygonClass.disc (X := A) (mixedStageLabels G) (some s) B,
      PolygonClass.boundary_disc (X := A) (mixedStageLabels G) (some s) B⟩

omit [Fintype V] [DecidableEq E] in
/-- The exact class map changes only the names of the two physical sides. -/
theorem nativeSelectedStageBoundaryClosedClass_val (s : Finset E) (side : Bool)
    (B : DiscClass ((L s) side)) :
    (nativeSelectedStageBoundaryClosedClass G s side B).val =
      mixedStagePairClassMap G s (PolygonClass.disc (X := A) (L s) side B) := by
  cases side with
  | false => exact (mixedStagePairClassMap_disc_lower G s B).symm
  | true => exact (mixedStagePairClassMap_disc_upper G s B).symm

/-- The closed and ordinary native determinant evaluations agree on the
same full boundary class. -/
theorem nativeSelectedStageBoundaryClosedClass_maslov (s : Finset E) (side : Bool)
    (B : DiscClass ((L s) side)) :
    mixedStageClosedDeterminantMaslov G φ
        (nativeSelectedStageBoundaryClosedClass G s side B) =
      nativeSelectedStageBoundaryMaslov G φ s side B := by
  cases side with
  | false => exact mixedStageClosedDeterminantMaslov_disc G φ none B
  | true => exact mixedStageClosedDeterminantMaslov_disc G φ (some s) B

variable {D : StripData (sphereProductForm (Dart E))} {s : Finset E}
  {i o : mixedStageChord G D s}

omit [Fintype V] [DecidableEq E] in
/-- The actual closed source-minus-principal class is the sum of the same
original boundary classes. Complete ordered chord ends and side labels are
unchanged; no quotient of the native relative group is used. -/
theorem nativeSelectedStage_closedClass_eq_boundary_sum
    (u v : Strip D i o) {ι : Type} [Fintype ι] (side : ι → Bool)
    (B : ∀ j, DiscClass ((L s) (side j)))
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (B j)) :
    mixedStageClosedStripDifference G u v =
      ∑ j, nativeSelectedStageBoundaryClosedClass G s (side j) (B j) := by
  classical
  apply Subtype.ext
  rw [mixedStageClosedStripDifference_val_eq_native G u v, hClass,
    add_sub_cancel_left, map_sum, Submodule.coe_sum]
  change (∑ j, mixedStagePairClassMap G s
    (PolygonClass.disc (X := A) (L s) (side j) (B j))) =
    ∑ j, (nativeSelectedStageBoundaryClosedClass G s (side j) (B j)).val
  exact Finset.sum_congr rfl fun j _ ↦
    (nativeSelectedStageBoundaryClosedClass_val G s (side j) (B j)).symm

/-- Evaluate the actual native determinant of the same class sum. This
formula derives the sum from a geometric full-class equality and makes no
assumption about the future strip-index or area calibration. -/
theorem nativeSelectedStage_closedMaslov_eq_boundary_sum
    (u v : Strip D i o) {ι : Type} [Fintype ι] (side : ι → Bool)
    (B : ∀ j, DiscClass ((L s) (side j)))
    (hClass : u.polygonClass = v.polygonClass +
      ∑ j, PolygonClass.disc (X := A) (L s) (side j) (B j)) :
    mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) =
      ∑ j, nativeSelectedStageBoundaryMaslov G φ s (side j) (B j) := by
  rw [nativeSelectedStage_closedClass_eq_boundary_sum G u v side B hClass, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    nativeSelectedStageBoundaryClosedClass_maslov G φ s (side j) (B j)

end JainFirst.Pairwise
