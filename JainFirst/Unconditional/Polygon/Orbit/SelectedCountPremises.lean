module

public import JainFirst.Unconditional.Polygon.Orbit.SelectedOrbitLaws
public import JainFirst.Unconditional.Polygon.Orbit.TransportUniform

/-!
# Endpoint row M2 without the expansion hypothesis `hE`

`Orbit.selected_directCountPremises hT hE hC` with `hE := selected_hE`
(`Orbit/TransportUniform.lean`, unconditional). Remaining hypotheses, verbatim:
* `hT : TorusStripRegularity G φ` (Gate 7);
* `hC : ∃ aStar, SelectedZeroRegular G φ aStar` (centre parity + universal coverage).
INTERMEDIATE (two named inputs).
-/

public noncomputable section

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.Floer.V3 JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Endpoint row M2 for the selected geometry, `hE` discharged.** INTERMEDIATE (`hT`, `hC`). -/
theorem selected_directCountPremises_of_torus_zero (hT : TorusStripRegularity G φ)
    (hC : ∃ aStar, SelectedZeroRegular G φ aStar) :
    ∃ aStar, ∀ (fR : PositiveRigidFiniteness (selectedGeometry G φ aStar))
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (some : V2.Label → Option V2.Label)))
      (fT : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      DirectCountPremises G (selectedGeometry G φ aStar) fR fS fT :=
  selected_directCountPremises G φ hT selected_hE hC

end JainFirst.Unconditional.Polygon.Orbit
