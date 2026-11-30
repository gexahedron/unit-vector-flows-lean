module

public import JainFirst.Unconditional.Final.Native.Witness
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
public import JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# Positive control for the corrected interface

`finalNativeSpec_selectedGeometry`: the Gate 2 specification field `FinalNativeSpec` of the
corrected wrapper holds for the selected geometry `Polygon.selectedGeometry G φ a` of every input
and every seed parameter, by the already proved campaign theorems
`selectedGeometry_perturbationCoherence`, `selectedGeometry_boundaryStructureAt` (all four labels)
and `selectedGeometry_disjointZero`. This is a non-vacuity check: the field is inhabited by the
intended geometry, not by a junk value.
-/

public noncomputable section

namespace JainFirst.Unconditional.Final.Native

set_option autoImplicit false

/-- The specification field is inhabited by the selected geometry. -/
theorem finalNativeSpec_selectedGeometry (i : PaperFaithful.ClassesInput)
    (φ : ∀ v, Fin 3 ≃ i.graph.Incident v) (a : Floer.V5.Native.HamiltonianSeedParameters) :
    FinalNativeSpec i (Polygon.selectedGeometry i.graph φ a) :=
  ⟨Polygon.selectedGeometry_perturbationCoherence i.graph φ a,
    fun X ↦ Polygon.selectedGeometry_boundaryStructureAt i.graph φ a X,
    Polygon.selectedGeometry_disjointZero i.graph φ a⟩

end JainFirst.Unconditional.Final.Native
