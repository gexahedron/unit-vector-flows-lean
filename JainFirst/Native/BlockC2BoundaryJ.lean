module

public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.NativeInterface.Data

/-!
# The frozen boundary clause identifies both block structures with J0

`BoundaryStructures` compares the strip structure with the brane structure at
every target point on each source edge. Therefore fixing the actual block pair
data already fixes both boundary structures. No extra identification conjunct
is missing from the V2 milestone.
-/

public noncomputable section

open TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

/-- The actual pair datum and the frozen boundary clause force both brane structures
to be the fixed product J0 on the entire block target. -/
theorem block_boundaryStructures_identify_J0
    {L : Bool → Set (Fin 3 → UnitSphere)}
    (D : NativeInterface.Geometry (form := sphereProductForm (Fin 3)) L)
    (J : Bool → SmoothAlmostComplexStructure (sphereProductModel (Fin 3))
      (Fin 3 → UnitSphere))
    (hD : D.pairData false true = stripData) (hJ : NativeInterface.BoundaryStructures D J) :
    J false = potentialProductStructure (Fin 3) ∧
      J true = potentialProductStructure (Fin 3) := by
  constructor
  · apply SmoothAlmostComplexStructure.toEndomorphism_injective
    ext p v
    have h := DFunLike.congr_fun (hJ.1 false true p) v
    rw [hD, stripData_complexStructure] at h
    exact h.symm
  · apply SmoothAlmostComplexStructure.toEndomorphism_injective
    ext p v
    have h := DFunLike.congr_fun (hJ.2.1 false true p) v
    rw [hD, stripData_complexStructure] at h
    exact h.symm

end JainFirst.Native.Slice.Block
