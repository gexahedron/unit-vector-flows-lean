module

public import JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
import all JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundTrineDiscAmbientSlice
import all JainFirst.Floer.RoundTrineDiscAmbientFredholm

/-! The two genuine source directions in the moving marked slice carry an
exactly zero constant factor and lie in the actual product Fredholm kernel. -/

public noncomputable section

open Complex Function Set TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ENNReal NNReal

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 115000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "E(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes

/-- The actual two moving-factor normalized source orbit vectors in the
original product completion. There is no source motion on the constant sphere. -/
def roundTrineEquatorNativeOrbit (hq : 2 < q) (i : Fin 3) (j : Fin 2) :
    RoundTrineEquatorNativeGraph (q := q) i :=
  (E(i)).symm (roundTrineDiscAmbientOrbit hq i j, 0)

/-- The actual normalization reads the two ordered source directions exactly. -/
theorem roundTrineEquatorNativeSlice_orbit (hq : 2 < q) (i : Fin 3) (j : Fin 2) :
    roundTrineEquatorNativeSlice hq i (roundTrineEquatorNativeOrbit hq i j) = ![(1, 0), (0, 1)] j := by
  let E := E(i)
  change roundTrineDiscAmbientSlice hq i (E (E.symm (roundTrineDiscAmbientOrbit hq i j, 0))).1 = _
  rw [E.apply_symm_apply]
  fin_cases j
  · exact roundTrineDiscAmbientSlice_orbit_zero hq i
  · exact roundTrineDiscAmbientSlice_orbit_one hq i

/-- The same orbit directions are killed by the genuine uncut native product derivative. -/
theorem roundTrineEquatorNativeDerivative_orbit_zero (hq : 2 < q) (i : Fin 3) (j : Fin 2) :
    roundTrineEquatorNativeDerivative (q := q) i (roundTrineEquatorNativeOrbit hq i j) = 0 := by
  let E := E(i)
  let A := roundTrineAmbientResidualL (q := q) i
  let B := roundDiscEquatorNativeResidual (q := q)
  let v := roundTrineEquatorNativeOrbit hq i j
  apply (roundDiscProductResidual_eq_zero A B v).2
  change A (E v).1 = 0 ∧ B (E v).2 = 0
  have hv : E v = (roundTrineDiscAmbientOrbit hq i j, 0) := E.apply_symm_apply _
  rw [hv]
  exact ⟨roundTrineAmbientResidualL_orbit_zero hq i j, B.map_zero⟩

end JainFirst.NativeInterface.V2
