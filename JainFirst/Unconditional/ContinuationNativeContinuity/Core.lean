module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Maps.Basic

/-!
# Continuity from local coordinates in the same regional family

This elementary topological step keeps the original parameter space and the
original maps. At each parameter, coordinates need only be continuous at that
parameter in one of the retained local source identifications. The regional
evaluation is continuous on its entire domain. No parameter restriction or
new choice of a map is made.
-/

@[expose] public section

open Function Set Topology

namespace JainFirst.Unconditional.ContinuationNativeContinuity

set_option autoImplicit false

variable {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]

/-- Local source coordinates and the universal regional evaluation give
continuity of the same original family on its whole parameter space. Only
continuity of each local coordinate function at its own base is required. -/
theorem continuous_of_local_regional_coordinates
    (U : P → Set P) (hOpen : ∀ p, IsOpen (U p)) (hBase : ∀ p, p ∈ U p)
    (X : P → Type*) [∀ p, TopologicalSpace (X p)]
    (region : ∀ p, Set (U p × X p))
    (coordinate : ∀ p, U p → X p)
    (hCoordinate : ∀ p, ContinuousAt (coordinate p) ⟨p, hBase p⟩)
    (hRegion : ∀ p q, (q, coordinate p q) ∈ region p)
    (readout : ∀ p, region p → Y)
    (hReadout : ∀ p, Continuous (readout p))
    (f : P → Y)
    (hExact : ∀ p q, readout p ⟨(q, coordinate p q), hRegion p q⟩ = f q.val) :
    Continuous f := by
  apply continuous_iff_continuousAt.2
  intro p
  let base : U p := ⟨p, hBase p⟩
  let lift (q : U p) : region p := ⟨(q, coordinate p q), hRegion p q⟩
  have hLift : ContinuousAt lift base :=
    (continuousAt_id.prodMk (hCoordinate p)).codRestrict (hRegion p)
  have hLocal : ContinuousAt (fun q : U p ↦ f q.val) base := by
    have h := (hReadout p).continuousAt.comp hLift
    have hEq : readout p ∘ lift = fun q : U p ↦ f q.val :=
      funext (hExact p)
    rwa [hEq] at h
  exact (hOpen p).isOpenEmbedding_subtypeVal.continuousAt_iff.mp hLocal

end JainFirst.Unconditional.ContinuationNativeContinuity
