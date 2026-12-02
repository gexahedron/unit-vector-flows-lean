module

public import JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes
public import JainFirst.TangentDeterminantSection
import all JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes
import all JainFirst.DeterminantSquareSection
import all Mathlib.Topology.Category.TopPair
import all TauCeti.Topology.Category.TopPair
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame

/-!
# Actual tangent determinant sections in the common sphere-product core

The tangent image of any compact Lagrangian support is a real form in the fixed
complex sphere coordinates. Its determinant ray therefore has a continuous
nonzero representative on that support, extending to a section of the common
squared tangent determinant bundle over the ambient sphere product.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {D : Type} [Fintype D]
variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] (J : ModelWithCorners ℝ W H)
  (L : Set (D → UnitSphere)) [ChartedSpace H L] [IsManifold J ∞ L]
  (hL : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding J
    (Subtype.val : L → (D → UnitSphere)))
  [CompactSpace L]

include hL


/-- Both boundary labels may use this one squared determinant core. The
section is nonzero precisely as required along the actual Lagrangian support,
and its ray is the ray of the actual tangent image. -/
theorem exists_sphereProductLabelDeterminantSquareSection :
    ∃ σ : ∀ p : D → UnitSphere,
        (squaredDeterminantCore (sphereProductComplexTangentCore D)).Fiber p,
      Continuous (fun p ↦ (⟨p, σ p⟩ :
        (squaredDeterminantCore (sphereProductComplexTangentCore D)).TotalSpace)) ∧
      ∀ p : L, (σ p.val : ℂ) ∈
        determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
          (sphereProductLabelComplexTangentPlane_isComplexRealForm J L hL p) := by
  let : ChartedSpace H (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L).snd := inferInstanceAs (ChartedSpace H L)
  let : IsManifold J ∞ (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L).snd := inferInstanceAs (IsManifold J ∞ L)
  let : CompactSpace (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L).snd := inferInstanceAs (CompactSpace L)
  let : T2Space (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L).fst := inferInstanceAs (T2Space (D → UnitSphere))
  let : NormalSpace (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L).fst := inferInstanceAs (NormalSpace (D → UnitSphere))
  let : ParacompactSpace (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L).fst := inferInstanceAs (ParacompactSpace (D → UnitSphere))
  let : NormalSpace (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L).snd := inferInstanceAs (NormalSpace L)
  let : ParacompactSpace (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L).snd := inferInstanceAs (ParacompactSpace L)
  let e : C((TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L).fst, D → OnePoint ℂ) :=
    ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩
  have hs : ContMDiff J 𝓘(ℝ, D → ℂ) ∞
      (fun p : L ↦ potentialSphereCoordinates D p.val) :=
    (potentialSphereCoordinates D).contMDiff.comp hL.isImmersion.contMDiff
  exact exists_tangentDeterminantSquareSection (P := (TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L)) (F := D → ℂ) (J := J) e
    (isCompact_range (continuous_subtype_val : Continuous (Subtype.val : L → (D → UnitSphere)))).isClosed
    hs (sphereProductLabelComplexTangent_derivative_injective J L hL)
    (sphereProductLabelComplexTangentPlane_isComplexRealForm J L hL)
    (sphereProductComplexRealReference_isComplexRealForm D)

/-- A chosen representative of the genuine tangent determinant ray, as a map
of the actual support pair into its common Thom pair. -/
def sphereProductLabelDeterminantSquareSection :
    TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L ⟶
      thomPair ℂ (squaredDeterminantCore (sphereProductComplexTangentCore D)).Fiber :=
  determinantSquareSectionPairMap
    (P := TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) L)
    (C := squaredDeterminantCore (sphereProductComplexTangentCore D))
    (exists_sphereProductLabelDeterminantSquareSection J L hL).choose
    (exists_sphereProductLabelDeterminantSquareSection J L hL).choose_spec.1
    (fun p ↦ ne_zero_of_mem_determinantSquareRay
      ((exists_sphereProductLabelDeterminantSquareSection J L hL).choose_spec.2 p))

theorem sphereProductLabelDeterminantSquareSection_proj (p : D → UnitSphere) :
    (TopPair.Hom.fst (sphereProductLabelDeterminantSquareSection J L hL) p).proj = p := by
  rw [sphereProductLabelDeterminantSquareSection, determinantSquareSectionPairMap_fst_apply]

theorem sphereProductLabelDeterminantSquareSection_ray (p : L) :
    (TopPair.Hom.fst (sphereProductLabelDeterminantSquareSection J L hL) p.val).2 ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
        (sphereProductLabelComplexTangentPlane_isComplexRealForm J L hL p) :=
  (exists_sphereProductLabelDeterminantSquareSection J L hL).choose_spec.2 p

end JainFirst.Floer.V4
