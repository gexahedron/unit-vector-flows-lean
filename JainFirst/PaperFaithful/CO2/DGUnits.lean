module

public import JainFirst.ParityDGCategory
public import JainFirst.TwistedUnits
import all JainFirst.ParityDGCategory
import all JainFirst.TwistedUnits
import all JainFirst.CurvedAInfinity

/-!
# Strict units of the actual parity DG model

Every parity DG category has strict units in the project's A-infinity sense,
including the ambient higher-operation vanishing law. This applies directly to
the matrix-factorization target and to the contractible unit DG factor.
-/

public noncomputable section

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {k : Type w} [CommRing k] [CharP k 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} k O} (D : ParityDGCategory Q)

/-- The DG identity satisfies every strict-unit law, with all higher arities included. -/
def dgStrictUnits : D.toAInfinity.StrictUnits where
  unit := D.id
  even := D.id_grade
  differential_unit X := by simp [D.d_id]
  unit_comp X Y a := by simp [D.id_comp]
  comp_unit X Y a := by simp [D.comp_id]
  higher X x _ _ _ := by
    simp [ParityLinearQuiver.Operations.extend, D.toAInfinity_higher]

/-- The strict model has precisely the DG identity as its unit cochain. -/
theorem dgStrictUnits_unit (X : O) : (dgStrictUnits D).unit X = D.id X := by
  simp [dgStrictUnits]

end JainFirst.PaperFaithful.CO2
