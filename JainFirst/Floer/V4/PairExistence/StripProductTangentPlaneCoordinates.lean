module

public import JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes
public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame

/-!
# Actual boundary tangent planes in product-transport coordinates

The support tangent plane in the common complex atlas is obtained by mapping
its actual differential range. Pulling that range into the native transport
model and then applying the actual complex tangent frame recovers the same
plane exactly.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {D : Type} [Fintype D]
  {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
  (J : ModelWithCorners ℝ W H) (L : Set (D → UnitSphere)) [ChartedSpace H L]

/-- The actual complex-coordinate tangent image is the coordinate differential
applied to the literal support tangent range. -/
theorem sphereProductLabelComplexTangentPlane_eq_coordinate_map
    (hι : MDifferentiable J (sphereProductModel D) (Subtype.val : L → (D → UnitSphere)))
    (p : L) :
    sphereProductLabelComplexTangentPlane J L p =
      (mfderiv J (sphereProductModel D) (Subtype.val : L → (D → UnitSphere)) p).range.map
        (sphereProductComplexCoordinateFrame D p.val).toLinearMap := by
  have hder : (mfderiv J 𝓘(ℝ, D → ℂ)
      (fun q : L ↦ potentialSphereCoordinates D q.val) p :
        TangentSpace J p →L[ℝ] (D → ℂ)) =
      (sphereProductComplexCoordinateFrame D p.val).toContinuousLinearMap.comp
        (mfderiv J (sphereProductModel D) (Subtype.val : L → (D → UnitSphere)) p) := by
    calc
      _ = (mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ)
          (potentialSphereCoordinates D) p.val).comp
          (mfderiv J (sphereProductModel D) (Subtype.val : L → (D → UnitSphere)) p) :=
        mfderiv_comp p ((potentialSphereCoordinates D).mdifferentiable (by simp) _) (hι p)
      _ = _ := by
        ext z
        exact (sphereProductComplexCoordinateFrame_apply D p.val _).symm
  change (mfderiv J 𝓘(ℝ, D → ℂ)
      (fun q : L ↦ potentialSphereCoordinates D q.val) p :
        TangentSpace J p →L[ℝ] (D → ℂ)).range = _
  rw [hder]
  exact LinearMap.range_comp _ _

namespace StripProductTransport

variable {u : C(ChordInterval × ChordInterval, D → UnitSphere)}
  (T : StripProductTransport u)
  (e : (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (D → ℂ))
  (he : ∀ x, e (modelStructure (u := u) x) = Complex.I • e x)

/-- The actual complex tangent frame cancels the inverse native transport on
any real plane, without any phase or index identification. -/
theorem complexTangentFrame_map_transportPlane
    (q : ChordInterval × ChordInterval)
    (K : Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))) :
    (((K.map (T.tangentFromModel q).symm.toLinearMap).map e.toLinearMap).map
      ((complexTangentFrame T e he q).toLinearMap.restrictScalars ℝ)) =
        K.map (sphereProductComplexCoordinateFrame D (u q)).toLinearMap := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change complexTangentFrame T e he q (e ((T.tangentFromModel q).symm x)) = _
  rw [complexTangentFrame_apply, e.symm_apply_apply,
    (T.tangentFromModel q).apply_symm_apply]
  rfl

/-- The plane of the actual support in native transport coordinates maps to
its literal tangent plane in the common complex core. -/
theorem complexTangentFrame_map_supportTangent
    (hι : MDifferentiable J (sphereProductModel D) (Subtype.val : L → (D → UnitSphere)))
    (q : ChordInterval × ChordInterval) (hq : u q ∈ L) :
    ((((mfderiv J (sphereProductModel D) (Subtype.val : L → (D → UnitSphere))
        ⟨u q, hq⟩).range.map (T.tangentFromModel q).symm.toLinearMap).map e.toLinearMap).map
      ((complexTangentFrame T e he q).toLinearMap.restrictScalars ℝ)) =
        sphereProductLabelComplexTangentPlane J L ⟨u q, hq⟩ := by
  rw [complexTangentFrame_map_transportPlane,
    sphereProductLabelComplexTangentPlane_eq_coordinate_map J L hι]

end StripProductTransport

end JainFirst.Floer.V4
