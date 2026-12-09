module

public import JainFirst.Floer.V4.PairExistence.SphereProductTangentSections
public import JainFirst.Native.BlockC2AreaAtlas
public import JainFirst.Floer.StripClass
import all JainFirst.Floer.V4.PairExistence.SphereProductTangentSections
import all JainFirst.Native.BlockC2Geometry

/-!
# The actual block boundary sections in one determinant line

Both compact Lagrangian supports use the complex tangent atlas of the original
three-sphere product. Their sections are constructed from their actual tangent
images; each boundary value lies in the corresponding positive determinant ray.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The actual complex tangent atlas shared by the two block labels. -/
abbrev blockComplexTangentCore := sphereProductComplexTangentCore (Fin 3)

/-- Its squared complex determinant line. -/
abbrev blockDeterminantSquareCore := squaredDeterminantCore blockComplexTangentCore

/-- The lower support tangent image in the fixed ambient complex coordinates. -/
def lowerComplexTangentPlane (t : ℝ) (p : vertexTorus t) : Submodule ℝ (Fin 3 → ℂ) :=
  letI := lowerSupportCharts t
  sphereProductLabelComplexTangentPlane UpperModel (vertexTorus t) p

/-- The upper support tangent image in the same ambient complex coordinates. -/
def upperComplexTangentPlane (p : (trine : Set (Fin 3 → UnitSphere))) :
    Submodule ℝ (Fin 3 → ℂ) :=
  letI := upperSupportCharts
  sphereProductLabelComplexTangentPlane UpperModel trine p

/-- The lower tangent image is a real form for the common complex structure. -/
theorem lowerComplexTangentPlane_isComplexRealForm (t : ℝ) (p : vertexTorus t) :
    IsComplexRealForm (lowerComplexTangentPlane t p) := by
  let := lowerSupportCharts t
  exact sphereProductLabelComplexTangentPlane_isComplexRealForm UpperModel
    (vertexTorus t) (lowerSupport_lagrangian t) p

/-- The upper tangent image is a real form for that same structure. -/
theorem upperComplexTangentPlane_isComplexRealForm
    (p : (trine : Set (Fin 3 → UnitSphere))) :
    IsComplexRealForm (upperComplexTangentPlane p) := by
  let := upperSupportCharts
  exact sphereProductLabelComplexTangentPlane_isComplexRealForm UpperModel
    trine upperSupport_lagrangian p

/-- The lower label's actual tangent determinant section. -/
def lowerTangentDeterminantSection (t : ℝ) :
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t) ⟶
      thomPair ℂ blockDeterminantSquareCore.Fiber := by
  letI := lowerSupportCharts t
  letI := lowerSupport_isManifold t
  letI := lowerSupport_compactSpace t
  exact sphereProductLabelDeterminantSquareSection UpperModel (vertexTorus t)
    (lowerSupport_lagrangian t)

/-- The upper label's actual tangent determinant section in the same line. -/
def upperTangentDeterminantSection :
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) trine ⟶
      thomPair ℂ blockDeterminantSquareCore.Fiber := by
  letI := upperSupportCharts
  letI := upperSupport_isManifold
  letI := upperSupport_compactSpace
  exact sphereProductLabelDeterminantSquareSection UpperModel trine upperSupport_lagrangian

/-- The lower section lies over the literal ambient point. -/
theorem lowerTangentDeterminantSection_proj (t : ℝ) (p : Fin 3 → UnitSphere) :
    (TopPair.Hom.fst (lowerTangentDeterminantSection t) p).proj = p := by
  let := lowerSupportCharts t
  let := lowerSupport_isManifold t
  let := lowerSupport_compactSpace t
  exact sphereProductLabelDeterminantSquareSection_proj UpperModel (vertexTorus t)
    (lowerSupport_lagrangian t) p

/-- The upper section lies over the same literal ambient point. -/
theorem upperTangentDeterminantSection_proj (p : Fin 3 → UnitSphere) :
    (TopPair.Hom.fst upperTangentDeterminantSection p).proj = p := by
  let := upperSupportCharts
  let := upperSupport_isManifold
  let := upperSupport_compactSpace
  exact sphereProductLabelDeterminantSquareSection_proj UpperModel trine upperSupport_lagrangian p

/-- The lower section represents the actual tangent determinant ray. -/
theorem lowerTangentDeterminantSection_ray (t : ℝ) (p : vertexTorus t) :
    (TopPair.Hom.fst (lowerTangentDeterminantSection t) p.val).2 ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm (Fin 3))
        (lowerComplexTangentPlane_isComplexRealForm t p) := by
  let := lowerSupportCharts t
  let := lowerSupport_isManifold t
  let := lowerSupport_compactSpace t
  exact sphereProductLabelDeterminantSquareSection_ray UpperModel (vertexTorus t)
    (lowerSupport_lagrangian t) p

/-- The upper section represents the actual tangent determinant ray. -/
theorem upperTangentDeterminantSection_ray
    (p : (trine : Set (Fin 3 → UnitSphere))) :
    (TopPair.Hom.fst upperTangentDeterminantSection p.val).2 ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm (Fin 3))
        (upperComplexTangentPlane_isComplexRealForm p) := by
  let := upperSupportCharts
  let := upperSupport_isManifold
  let := upperSupport_compactSpace
  exact sphereProductLabelDeterminantSquareSection_ray UpperModel trine upperSupport_lagrangian p

/-- The two genuine support sections, indexed by the original boundary labels. -/
def blockTangentDeterminantSection (t : ℝ) (j : Bool) :
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine j) ⟶ thomPair ℂ blockDeterminantSquareCore.Fiber :=
  match j with
  | false => lowerTangentDeterminantSection t
  | true => upperTangentDeterminantSection

theorem blockTangentDeterminantSection_proj (t : ℝ) (j : Bool) (p : Fin 3 → UnitSphere) :
    (TopPair.Hom.fst (blockTangentDeterminantSection t j) p).proj = p := by
  cases j
  · exact lowerTangentDeterminantSection_proj t p
  · exact upperTangentDeterminantSection_proj p

end JainFirst.Native.Slice.Block
