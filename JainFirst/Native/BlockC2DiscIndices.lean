module

public import JainFirst.Native.BlockCDiscIndices
public import JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Native.BlockGDiscCoordinates

/-!
# Component index costs in the literal block boundary supports

The predecessor's two-unit disc bounds are transported into the actual strip
target and exactly the lower and upper Maslov functions consumed by the gluing
lane. Both labels and all relative classes are retained. No index balance for
a stable limit or index bound for a strip is assumed or concluded.
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

private theorem disc_bound_congr_support {L L' : Set (Fin 3 → UnitSphere)}
    (h : L = L') (μ : DiscClass L → ℤ)
    (hbound : ∀ u : HolomorphicDisc (sphereProductModel (Fin 3)) L
      (potentialProductStructure (Fin 3)), u.val.Nonconstant → 2 ≤ μ u.val.relClass) :
    ∀ u : HolomorphicDisc (sphereProductModel (Fin 3)) L'
      (potentialProductStructure (Fin 3)), u.val.Nonconstant → 2 ≤ (h ▸ μ) u.val.relClass := by
  cases h
  exact hbound

/-- Every nonconstant disc on the literal lower block label costs at least two Maslov units. -/
theorem lower_disc_two_le_maslov {t : ℝ}
    (u : HolomorphicDisc (sphereProductModel (Fin 3)) (TiltedTorus.vertexTorus t)
      (potentialProductStructure (Fin 3))) (hu : u.val.Nonconstant) :
    2 ≤ Native.BlockG.lowerMaslov t u.val.relClass := by
  exact disc_bound_congr_support (Torus.movedSupport_vertexRotations t) _
    (moved_torus_disc_two_le_maslov (Torus.vertexRotations t)) u hu

/-- Every nonconstant disc on the literal upper block label has the same two-unit cost. -/
theorem upper_disc_two_le_maslov
    (u : HolomorphicDisc (sphereProductModel (Fin 3)) trine
      (potentialProductStructure (Fin 3))) (hu : u.val.Nonconstant) :
    2 ≤ Native.BlockG.upperMaslov u.val.relClass := by
  let v : HolomorphicDisc triangleModel triangle triangleProductStructure :=
    ⟨Native.BlockG.triangleDisc u.val, Native.BlockG.mapDisc_holomorphic _ _
      (Native.BlockG.pullback_triangleProductStructure.symm ▸ u.property)⟩
  have hv : v.val.Nonconstant := by
    obtain ⟨z, w, hzw⟩ := hu
    exact ⟨z, w, fun he ↦ hzw (Native.BlockG.triangleCoordinates.injective he)⟩
  have h := triangle_disc_two_le_maslov v hv
  simpa only [v, Native.BlockG.upperMaslov, Native.BlockG.triangleDisc_class] using h

end JainFirst.Native.Slice.Block
