module

public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
public import JainFirst.Native.SliceBlockGeometry
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean
import all JainFirst.DeterminantSquareSection
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Floer.V4.Cards.PotentialGeometry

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

/-- The standard real form in the complex coordinate model of the sphere
product, obtained by forgetting the Euclidean norm on the same coordinates. -/
def sphereProductComplexRealReference (D : Type) [Fintype D] : Submodule ℝ (D → ℂ) :=
  (realSubspace D).map
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : D ↦ ℂ)).toLinearEquiv.restrictScalars ℝ).toLinearMap

theorem sphereProductComplexRealReference_isComplexRealForm (D : Type) [Fintype D] :
    IsComplexRealForm (sphereProductComplexRealReference D) := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : D ↦ ℂ)).toLinearEquiv.restrictScalars ℝ
  unfold sphereProductComplexRealReference
  apply (e.isMaximalTotallyReal_map_iff ?_).2 isMaximalTotallyReal_realSubspace
  apply LinearMap.ext
  intro x
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : D ↦ ℂ)).map_smul Complex.I x |>.symm

variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] (J : ModelWithCorners ℝ W H)
  (L : Set (D → UnitSphere)) [ChartedSpace H L] [IsManifold J ∞ L]

/-- The literal tangent image of a support inclusion, read through the fixed
complex sphere coordinates. -/
def sphereProductLabelComplexTangentPlane (p : L) : Submodule ℝ (D → ℂ) :=
  (mfderiv J 𝓘(ℝ, D → ℂ)
    (fun q : L ↦ potentialSphereCoordinates D q.val) p).toLinearMap.range

variable (hL : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding J
  (Subtype.val : L → (D → UnitSphere)))

include hL

omit [FiniteDimensional ℝ W] [IsManifold J ∞ L] in
/-- In the common complex atlas, an actual Lagrangian tangent image is a real
form. This follows from the existing round compatibility and the actual
differential of the sphere coordinates. -/
theorem sphereProductLabelComplexTangentPlane_isComplexRealForm (p : L) :
    IsComplexRealForm (sphereProductLabelComplexTangentPlane J L p) := by
  let A := sphereProductComplexCoordinateFrame D p.val
  let K := (mfderiv J (sphereProductModel D) (Subtype.val : L → (D → UnitSphere)) p).range
  have hK := (SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp
    hL.isLagrangianMap p).isMaximalTotallyReal_of_compatible
      ((JainFirst.Native.Slice.Block.productStructure_compatible D).compatibleAt p.val)
  have hA : (LinearMap.lsmul ℂ (D → ℂ) Complex.I).restrictScalars ℝ ∘ₗ A.toLinearMap =
      A.toLinearMap ∘ₗ
        ((potentialProductStructure D).almostComplexStructureAt p.val).toLinearMap := by
    apply LinearMap.ext
    intro x
    change Complex.I • A x = A ((potentialProductStructure D).almostComplexStructureAt p.val x)
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact (sphereProductComplexCoordinateFrame_intertwines D p.val x).symm
  have hTR : IsComplexRealForm (K.map A.toLinearMap) :=
    (A.toLinearEquiv.isMaximalTotallyReal_map_iff hA).2 hK
  have hPlane : sphereProductLabelComplexTangentPlane J L p = K.map A.toLinearMap := by
    have hder : (mfderiv J 𝓘(ℝ, D → ℂ)
        (fun q : L ↦ potentialSphereCoordinates D q.val) p :
          TangentSpace J p →L[ℝ] (D → ℂ)) =
        A.toContinuousLinearMap.comp
          (mfderiv J (sphereProductModel D) (Subtype.val : L → (D → UnitSphere)) p) := by
      calc
        _ = (mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ)
            (potentialSphereCoordinates D) p.val).comp
            (mfderiv J (sphereProductModel D) (Subtype.val : L → (D → UnitSphere)) p) :=
          mfderiv_comp p ((potentialSphereCoordinates D).mdifferentiable (by simp) _)
            (hL.isImmersion.contMDiff.mdifferentiable (by simp) _)
        _ = _ := by
          ext z
          exact (sphereProductComplexCoordinateFrame_apply D p.val _).symm
    change (mfderiv J 𝓘(ℝ, D → ℂ)
        (fun q : L ↦ potentialSphereCoordinates D q.val) p :
          TangentSpace J p →L[ℝ] (D → ℂ)).range = K.map A.toLinearMap
    rw [hder]
    apply Submodule.ext
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨_, ⟨y, rfl⟩, ?_⟩
      rfl
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_⟩
      rfl
  rw [hPlane]
  exact hTR

omit [FiniteDimensional ℝ W] [IsManifold J ∞ L] in
/-- The complex coordinate differential of the actual support inclusion is
injective because both the support inclusion and the ambient coordinate map
are immersions. -/
theorem sphereProductLabelComplexTangent_derivative_injective (p : L) :
    Injective (mfderiv J 𝓘(ℝ, D → ℂ)
      (fun q : L ↦ potentialSphereCoordinates D q.val) p) := by
  exact ((potentialSphereCoordinates D).mfderiv_diffeomorph_comp_injective_iff
    (K := J) (by simp)).2 (hL.isImmersion.mfderiv_injective (by simp) p)


end JainFirst.Floer.V4
