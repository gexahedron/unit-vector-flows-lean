module

public import JainFirst.Unconditional.Polygon.Cover.LocalReduction
public import JainFirst.Unconditional.Polygon.Orbit.SelectedCountPremises

/-!
# Endpoint row M2 from the torus input and local universal coverage

`selected_directCountPremises_of_localCoverage hT hL`: `Orbit.selected_directCountPremises_of_torus_zero`
(`hE` discharged by `Orbit.selected_hE`) with `hC` from `SelectedLocalCoverage G φ`
(`exists_selectedZeroRegular_of_localCoverage`). INTERMEDIATE: remaining inputs
`hT : TorusStripRegularity G φ` (Gate 7) and `hL : SelectedLocalCoverage G φ` (centre parity of the
covering charts + neighbourhood coverage).

`selected_directCountPremises_of_exact hT hP hR`: the same with `hL` split into
`hP : SelectedExactParityCharts G φ` (centre parity, exact zeros) and `hR : SelectedTubeRecovery G φ`.
-/

public noncomputable section

namespace JainFirst.Unconditional.Polygon.Cover

open JainFirst.Floer JainFirst.Floer.V3 JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Endpoint row M2** from the torus input and local universal coverage. INTERMEDIATE. -/
theorem selected_directCountPremises_of_localCoverage (hT : TorusStripRegularity G φ)
    (hL : SelectedLocalCoverage G φ) :
    ∃ aStar, ∀ (fR : PositiveRigidFiniteness (selectedGeometry G φ aStar))
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (some : V2.Label → Option V2.Label)))
      (fT : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      DirectCountPremises G (selectedGeometry G φ aStar) fR fS fT :=
  Orbit.selected_directCountPremises_of_torus_zero G φ hT
    (exists_selectedZeroRegular_of_localCoverage G φ hL)

/-- **Endpoint row M2** from the torus input, the centre parity charts and tube recovery.
INTERMEDIATE (`hT`, `hP`, `hR`). -/
theorem selected_directCountPremises_of_exact (hT : TorusStripRegularity G φ)
    (hP : SelectedExactParityCharts G φ) (hR : SelectedTubeRecovery G φ) :
    ∃ aStar, ∀ (fR : PositiveRigidFiniteness (selectedGeometry G φ aStar))
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (some : V2.Label → Option V2.Label)))
      (fT : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      DirectCountPremises G (selectedGeometry G φ aStar) fR fS fT :=
  selected_directCountPremises_of_localCoverage G φ hT (selectedLocalCoverage_of_exact G φ hP hR)

end JainFirst.Unconditional.Polygon.Cover
