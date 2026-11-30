module

public import JainFirst.Native.BlockFEnds
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
import all JainFirst.Native.BlockFEnds
import all JainFirst.TiltedTorusTransverse
import all TauCeti.Geometry.Symplectic.Coadjoint.Sphere
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all TauCeti.LinearAlgebra.TotallyReal.Basic

/-!
# The trine boundary is coupled across sphere factors

The projection of the actual trine tangent to each individual sphere tangent is
surjective. Its real dimension is two, not one. Thus product integrability alone
does not produce three rank-one totally real strip boundary problems. Diagonal
rotations give the witnesses, reusing their already proved transitivity on a sphere.
-/

public noncomputable section

open Function Matrix Module Set TauCeti WithLp
open JainFirst.Floer JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-- One diagonal infinitesimal rotation of the actual indexed sphere product. -/
def blockRotationVector (p : Fin 3 → UnitSphere) (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    TangentSpace vertexModel p := fun i ↦ sphereRotationAction A (p i)

/-- Every diagonal rotation is tangent to the trine along its actual defining equations. -/
theorem blockRotationVector_mem_upper {p : Fin 3 → UnitSphere} (hp : p ∈ trine)
    (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    blockRotationVector p A ∈ upperTangent p := by
  rw [upperTangent_eq]
  change (∑ i, sphereDerivative (p i) (sphereRotationAction A (p i))) = 0
  simp_rw [sphereDerivative, mvfderiv_sphereRotationAction_apply]
  rw [← toLp_sum, ← Matrix.mulVec_sum]
  have hsum : ∑ i, ofLp (p i : Vec3) = 0 := by
    rw [← ofLp_sum]
    exact congrArg ofLp hp
  rw [hsum, Matrix.mulVec_zero]
  rfl

/-- Each individual sphere receives every tangent vector from the actual trine tangent. -/
theorem upperTangent_coordinate_surjective {p : Fin 3 → UnitSphere} (hp : p ∈ trine)
    (i : Fin 3) :
    Surjective (fun v : upperTangent p ↦ (v.val i : TangentSpace (𝓡 2) (p i))) := by
  intro v
  have hv : v ∈ sphereRotationAction.orbitTangent (p i) := by
    rw [orbitTangent_sphereRotationAction]
    exact Submodule.mem_top
  obtain ⟨A, hA⟩ := (sphereRotationAction.mem_orbitTangent_iff (p i)).1 hv
  exact ⟨⟨blockRotationVector p A, blockRotationVector_mem_upper hp A⟩, hA⟩

/-- The image in each sphere is the full two-dimensional real tangent space. -/
theorem upperTangent_coordinate_image {p : Fin 3 → UnitSphere} (hp : p ∈ trine)
    (i : Fin 3) :
    (upperTangent p).map (ContinuousLinearMap.proj i).toLinearMap = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨u, hu⟩ := upperTangent_coordinate_surjective hp i v
  exact ⟨u.val, u.property, hu⟩

/-- In particular the upper boundary in any factor is not a real line. -/
theorem upperTangent_coordinate_finrank {p : Fin 3 → UnitSphere} (hp : p ∈ trine)
    (i : Fin 3) :
    finrank ℝ ((upperTangent p).map (ContinuousLinearMap.proj i).toLinearMap) = 2 := by
  rw [upperTangent_coordinate_image hp i, finrank_top]
  simp

/-- Rank-one boundary regularity cannot be applied to the three coordinate projections
of this actual mixed boundary problem. This includes every transverse block corner. -/
theorem upperTangent_coordinate_not_line {t : ℝ} (p : Corner t) (i : Fin 3) :
    finrank ℝ ((upperTangent p.val).map (ContinuousLinearMap.proj i).toLinearMap) ≠ 1 := by
  rw [upperTangent_coordinate_finrank p.property.2 i]
  decide

/-- The projected upper boundary is not even totally real for the actual sphere
complex structure. Rank-one strip automatic regularity has a false boundary hypothesis. -/
theorem upperTangent_coordinate_not_totallyReal {p : Fin 3 → UnitSphere}
    (hp : p ∈ trine) (i : Fin 3) :
    ¬ IsTotallyReal (sphereStructure.almostComplexStructureAt (p i)).toLinearMap
      ((upperTangent p).map (ContinuousLinearMap.proj i).toLinearMap) := by
  let J := sphereStructure.almostComplexStructureAt (p i)
  have hsurj : Surjective J.toLinearMap := by
    intro v
    refine ⟨-J v, ?_⟩
    rw [map_neg, AlmostComplexStructure.apply_apply, neg_neg]
  intro h
  rw [upperTangent_coordinate_image hp i] at h
  change Disjoint (⊤ : Submodule ℝ (TangentSpace (𝓡 2) (p i)))
    ((⊤ : Submodule ℝ (TangentSpace (𝓡 2) (p i))).map J.toLinearMap) at h
  have hmap : (⊤ : Submodule ℝ (TangentSpace (𝓡 2) (p i))).map J.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
  rw [hmap] at h
  have hd := congrArg (fun L : Submodule ℝ (TangentSpace (𝓡 2) (p i)) ↦ finrank ℝ L)
    (disjoint_self.1 h)
  rw [finrank_top, finrank_bot] at hd
  change finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 0 at hd
  norm_num at hd

end JainFirst.Native.Slice.Block
