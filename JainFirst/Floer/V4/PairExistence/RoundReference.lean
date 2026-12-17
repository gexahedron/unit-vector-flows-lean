module

public import JainFirst.Native.SliceBlockGeometry
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-!
# A concrete reference structure for every ambient sphere product

The general product compatibility calculation from the vertex block gives a reference
strip for any finite index type. Its almost complex structure is the constant round
product family.
-/

public noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

/-- Zero Hamiltonian with the fixed round product almost complex structure. -/
@[expose] def roundReferenceStripData (D : Type) [Fintype D] :
    StripData (sphereProductForm D) where
  hamiltonian := 0
  complexStructure := ContMDiffAlmostComplexStructureFamily.const
    ((potentialProductStructure D).toContMDiff ⊤)
  tame := by
    intro t p v hv
    change 0 < (sphereProductForm D).eval₂ p v
      ((potentialProductStructure D).toEndomorphism p v)
    exact SmoothTwoForm.tames_iff.1
      (Native.Slice.Block.productStructure_compatible D).tames p v hv
  invariant := by
    intro t p v w
    change (sphereProductForm D).eval₂ p
      ((potentialProductStructure D).toEndomorphism p v)
      ((potentialProductStructure D).toEndomorphism p w) = _
    exact SmoothTwoForm.invariant_iff.1
      (Native.Slice.Block.productStructure_compatible D).invariant p v w

end JainFirst.Floer.V4
