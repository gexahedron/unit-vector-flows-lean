module

public import JainFirst.HomotopyUnitFunctorAssembly
public import Mathlib.LinearAlgebra.Dimension.Finite
import all JainFirst.HomotopyUnitPair
import all JainFirst.HomotopyUnitFunctorAssembly

/-!
# An acyclic pair changes chain rank but not cohomology

This checked example explains why the actual torus comparison uses a chain
quasi-isomorphism rather than requiring an isomorphism of chain modules. The
unit-pair inclusion is a quasi-isomorphism, while its source and target modules
have dimensions one and three. No geometric claim is needed for this obstruction.
-/

public noncomputable section

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k]

/-- Adding a two-generator acyclic pair cannot preserve the underlying vector space. -/
theorem no_unitPair_chain_equiv :
    ¬ Nonempty (k ≃ₗ[k] JainFirst.HomotopyUnitPair.Carrier k k) := by
  rintro ⟨e⟩
  have h := e.finrank_eq
  norm_num [JainFirst.HomotopyUnitPair.Carrier, Module.finrank_prod] at h

/-- The same inclusion nevertheless induces a bijection on cohomology. -/
theorem unitPair_inclusion_bijective :
    Function.Bijective (JainFirst.HomotopyUnitPair.cohomologyInclusion
      (0 : Module.End k k) (0 : k →ₗ[k] k) (by simp) (by simp)) :=
  JainFirst.HomotopyUnitPair.cohomologyInclusion_bijective _ _ _ _

end JainFirst.PaperFaithful.CO2
