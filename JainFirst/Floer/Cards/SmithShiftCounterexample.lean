module

public import JainFirst.Floer.IntersectionAlgebra

/-!
# Counterexample to the unrestricted Smith shift square

The abstract shifted Hom square takes its two maps and two equivalences independently.
It can fail even when all four maps are bijective.
-/

public noncomputable section

namespace JainFirst.Floer

/-- With identity shift equivalences, the identity and Boolean negation do not commute
around the frozen Smith shift square. -/
theorem not_smithShiftCompatibility_bool :
    ¬ SmithShiftCompatibility (id : Bool → Bool) Bool.not
      (Equiv.refl Bool) (Equiv.refl Bool) := by
  intro h
  have hfalse : true = false := h false
  nomatch hfalse

end JainFirst.Floer
