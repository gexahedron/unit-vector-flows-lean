module

public import TauCeti.AlgebraicTopology.Cohomology.Relative

/-! The ordinary degree-two singular-cohomology type, independent of geometry. -/

public noncomputable section

namespace JainFirst

/-- Singular cohomology in degree two with integral chains and coefficient module `M`. -/
abbrev CohomologyTwo (M : ModuleCat.{0} ℤ) (X : Type) [TopologicalSpace X] :=
  (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ M 2

end JainFirst
