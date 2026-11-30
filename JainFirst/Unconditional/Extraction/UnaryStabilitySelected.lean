module

public import JainFirst.Unconditional.Extraction.UnaryStability
public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback

/-!
# Gate 3, G3-F1 on the selected geometry and its two pullbacks

The selected geometry `D⋆ a = selectedGeometry G φ a` (Gate 2, `Polygon/Spec/SelectedPair.lean`)
has the named fact `UnaryMarkedStripData` for every seed parameter `a`, and so do its literal
source and universal pullbacks `S`, `T`. Hence `UnaryComponentStable` (G3-F1) holds on all three
geometries of the consumed endpoint, with the literal product structure, unconditionally.
-/

@[expose] public noncomputable section

open TauCeti JainFirst.Floer JainFirst.NativeInterface.V2

namespace JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : V5.Native.HamiltonianSeedParameters)

theorem unaryMarkedStripData_selectedGeometry :
    UnaryMarkedStripData (Polygon.selectedGeometry G φ a) := by
  intro x y d
  rw [Polygon.selectedGeometry_eq, blockSeedParameterGeometry_unaryMarkedData,
    blockFloerGeometry_unaryMarkedData]
  rfl

/-- G3-F1 on `D⋆ a`, unconditionally. -/
theorem unaryComponentStable_selectedGeometry
    (J : Option V2.Label → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere)) :
    UnaryComponentStable (Polygon.selectedGeometry G φ a) J :=
  unaryComponentStable_of_markedStripData (unaryMarkedStripData_selectedGeometry G φ a)

/-- G3-F1 on the literal source pullback `S` of `D⋆ a`. -/
theorem unaryComponentStable_selectedSource
    (J : V2.Label → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere)) :
    UnaryComponentStable (Floer.V2.pullbackGeometry (Polygon.selectedGeometry G φ a)
      (some : V2.Label → Option V2.Label)) J :=
  unaryComponentStable_of_markedStripData
    (unaryMarkedStripData_pullback (unaryMarkedStripData_selectedGeometry G φ a) _)

/-- G3-F1 on the literal universal pullback `T` of `D⋆ a`. -/
theorem unaryComponentStable_selectedUniversal
    (J : Unit → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere)) :
    UnaryComponentStable (Floer.V2.pullbackGeometry (Polygon.selectedGeometry G φ a)
      (fun _ : Unit ↦ (none : Option V2.Label))) J :=
  unaryComponentStable_of_markedStripData
    (unaryMarkedStripData_pullback (unaryMarkedStripData_selectedGeometry G φ a) _)

end JainFirst.Unconditional.Extraction
