module

public import JainFirst.Unconditional.Polygon.Torus.TorusRegularity
public import JainFirst.Unconditional.Polygon.Cover.CoverCountPremises

/-!
# Endpoint row M2 with the torus input discharged (gate2-torus3)

`Torus.torusStripRegularity G φ` (no hypothesis) fed into the M2 family:

* `selected_directCountPremises_of_exact' hP hR`: M2 from the centre parity charts
  (`SelectedExactParityCharts G φ`) and tube recovery (`SelectedTubeRecovery G φ`) only;
* `selected_directCountPremises_of_localCoverage' hL`: M2 from local universal coverage only;
* `selected_directCountPremises_of_zeroRegular' hC`: M2 from `∃ aStar, SelectedZeroRegular G φ aStar` only.

All three are INTERMEDIATE results: their remaining hypotheses are exactly the parity and recovery
inputs (resp. local coverage, zero regularity); `TorusStripRegularity` is no longer a hypothesis.
-/

public noncomputable section

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V3 JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Endpoint row M2 from the centre parity charts and tube recovery** (torus input discharged).
INTERMEDIATE (`hP`, `hR`). -/
theorem selected_directCountPremises_of_exact' (hP : Cover.SelectedExactParityCharts G φ)
    (hR : Cover.SelectedTubeRecovery G φ) :
    ∃ aStar, ∀ (fR : PositiveRigidFiniteness (selectedGeometry G φ aStar))
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (some : V2.Label → Option V2.Label)))
      (fT : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      DirectCountPremises G (selectedGeometry G φ aStar) fR fS fT :=
  Cover.selected_directCountPremises_of_exact G φ (torusStripRegularity G φ) hP hR

/-- **Endpoint row M2 from local universal coverage** (torus input discharged).
INTERMEDIATE (`hL`). -/
theorem selected_directCountPremises_of_localCoverage' (hL : Cover.SelectedLocalCoverage G φ) :
    ∃ aStar, ∀ (fR : PositiveRigidFiniteness (selectedGeometry G φ aStar))
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (some : V2.Label → Option V2.Label)))
      (fT : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      DirectCountPremises G (selectedGeometry G φ aStar) fR fS fT :=
  Cover.selected_directCountPremises_of_localCoverage G φ (torusStripRegularity G φ) hL

/-- **Endpoint row M2 from zero regularity** (torus input and `hE` discharged).
INTERMEDIATE (`hC`). -/
theorem selected_directCountPremises_of_zeroRegular'
    (hC : ∃ aStar, Orbit.SelectedZeroRegular G φ aStar) :
    ∃ aStar, ∀ (fR : PositiveRigidFiniteness (selectedGeometry G φ aStar))
      (fS : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (some : V2.Label → Option V2.Label)))
      (fT : PositiveRigidFiniteness (V2.pullbackGeometry (selectedGeometry G φ aStar)
        (fun _ : Unit ↦ (none : Option V2.Label)))),
      DirectCountPremises G (selectedGeometry G φ aStar) fR fS fT :=
  Orbit.selected_directCountPremises_of_torus_zero G φ (torusStripRegularity G φ) hC

end JainFirst.Unconditional.Polygon.Torus
