module

public import JainFirst.PSSComparison
public import JainFirst.Floer.LocalPearlReduction

/-!
# Applying the class-refined PSS comparison to the periodic pearl interface

These are conditional bridges to the existing `Floer.PeriodicComparison` premise. The
boundary identities must concern the actual PSS counts. The two model isomorphisms in
`periodicComparison_of_weightedBoundaryIdentities` identify scalar extension with the
complexes computed using the same specialized coefficients; neither is a pearl--chord
comparison assumed as an input.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

namespace JainFirst.PSS

variable {K : Type} [Field K]
  {P F : FloerTensor.PeriodicComplex K}

/-- Raw periodic PSS maps satisfying all six boundary identities discharge the existing
periodic-comparison premise. No PSS moduli-space construction is supplied here. -/
theorem periodicComparison_of_boundaryIdentities
    (f : ∀ i, P.X i ⟶ F.X i) (g : ∀ i, F.X i ⟶ P.X i)
    (hP : ∀ i j, P.X i ⟶ P.X j) (hF : ∀ i j, F.X i ⟶ F.X j)
    (h : BoundaryIdentities f g hP hF) : Floer.PeriodicComparison P F :=
  ⟨comparison f g hP hF h⟩

variable [CharP K 2] {Λ : Type} [AddCommMonoid Λ]
  {CP CF : CochainComplex (ModuleCat.{0} (AddMonoidAlgebra (ZMod 2) Λ)) (ZMod 2)}

/-- The class-refined identities, followed by identification of the specialized count
models, discharge the pearl--chord comparison premise used in the local Floer calculations. -/
theorem periodicComparison_of_weightedBoundaryIdentities
    (f : ∀ i, CP.X i ⟶ CF.X i) (g : ∀ i, CF.X i ⟶ CP.X i)
    (hP : ∀ i j, CP.X i ⟶ CP.X j) (hF : ∀ i j, CF.X i ⟶ CF.X j)
    (h : BoundaryIdentities f g hP hF) (w : Λ →+ Additive Kˣ)
    (eP : specialize (FloerCountData.weightSpecialization w) CP ≅ P)
    (eF : specialize (FloerCountData.weightSpecialization w) CF ≅ F) :
    Floer.PeriodicComparison P F :=
  ⟨((HomotopyEquiv.ofIso eP.symm).trans
    (specializedComparison f g hP hF h (FloerCountData.weightSpecialization w))).trans
      (HomotopyEquiv.ofIso eF)⟩

end JainFirst.PSS
