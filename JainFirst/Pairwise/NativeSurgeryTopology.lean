module

public import JainFirst.Pairwise.SurgeryLoopCompression
public import JainFirst.SphereIntersection
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

@[expose] public section

/-!
# Attach the surgery cover to the native two-sphere

The sphere-side hypothesis is discharged with Tau Ceti's proved simple
connectivity of the actual native unit sphere. The remaining geometric
inputs are the handle-cover homeomorphisms/deformations themselves.
-/

noncomputable section

open Set
open scoped ContinuousMap

namespace JainFirst.Pairwise.SurgeryTopology

theorem native_unitSphere_simplyConnected : SimplyConnectedSpace UnitSphere :=
  TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)

theorem simplyConnected_of_native_sphere_equiv
    {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₕ UnitSphere) : SimplyConnectedSpace Y := by
  let : SimplyConnectedSpace UnitSphere := native_unitSphere_simplyConnected
  exact e.simplyConnectedSpace

/-- Native geometric attachment: the sphere piece retracts onto the actual
`JainFirst.UnitSphere`, while the other piece deforms onto the torus end.
The resulting surjection is on the actual Mathlib fundamental groups. -/
theorem native_end_fundamentalGroup_surjective
    {X : Type*} [TopologicalSpace X] {U V T : Set X}
    (hUopen : IsOpen U) (hVopen : IsOpen V)
    (hcover : ∀ x, x ∈ U ∨ x ∈ V)
    (eA : V ≃ₕ UnitSphere) (hUV : IsPathConnected (U ∩ V))
    (hTU : T ⊆ U) (r : C(U, U)) (hr : ∀ z, (r z : X) ∈ T)
    (H : (ContinuousMap.id U).HomotopyRel r (Subtype.val ⁻¹' T)) (x : T) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X)) x) := by
  exact end_fundamentalGroup_surjective hUopen hVopen hcover
    (simplyConnected_of_native_sphere_equiv eA) hUV hTU r hr H x

end JainFirst.Pairwise.SurgeryTopology
