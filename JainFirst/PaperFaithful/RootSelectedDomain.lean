module

public import JainFirst.PaperFaithful.RootAssembly
import all JainFirst.PaperFaithful.RootAssembly
import all JainFirst.PaperFaithful.RootNative
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ClassesFunctor

/-!
# Nonvacuity on the exact selected geometry of the lower acceptance

The ordinary existence theorem alone gives an unspecified geometric witness.
`LowerCountedMapAcceptances` instead refers to the fixed classical selection in
`compactifiedGeometry`. This file proves the count identities and the existence of
an own-count functor for precisely that selected datum, for every `ClassesInput`.
The already inhabited theta input therefore instantiates the actual used domain.

No marked CO, OC, pearl/PSS, special-source map or comparison acceptance is used.
This is a derived DS04/DS08 conclusion, not a new existence or residual premise.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

/-- DS04/DS08/AD02: the exact datum selected by the lower acceptance has all its
ordinary count identities and an own-count functor. The construction's theta domain
is inhabited, and no arbitrary or separately chosen analytic datum is substituted. -/
theorem compactifiedGeometry_nativeCountDomain
    (hconstruction : CompactifiedConstructionExistence) (i : ClassesInput) :
    let D := compactifiedGeometry hconstruction i
    let fG := compactifiedGenerators hconstruction i
    let hN := (compactifiedGeometry_accepted hconstruction i).2
    let fR := positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1
    let fS := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1
    let fT := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2
    NativeCountConclusions i.graph i.weight i.vertexLift i.edgeLift D fG fR fS fT ∧
      NativeOwnFunctorExists i.graph i.weight i.vertexLift i.edgeLift D fG fR fS := by
  let D := compactifiedGeometry hconstruction i
  let fG := compactifiedGenerators hconstruction i
  have hA := (compactifiedGeometry_accepted hconstruction i).1
  have hN := (compactifiedGeometry_accepted hconstruction i).2
  let fR := positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1
  let fS := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1
  let fT := positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2
  have hcounts := nativeCountConclusions_of_gluing i.graph i.cubic i.weight i.vertexWeights
    i.vertexLift i.edgeLift D fG fR fS fT hA
    (nativeGluingPremises_of_graphNativeCompactifications i.graph i.cubic D hN)
  exact ⟨hcounts, nativeOwnFunctorExists_of_countConclusions i.graph i.weight
    i.vertexLift i.edgeLift D fG fR fS fT hcounts⟩

end JainFirst.PaperFaithful
