module

public import JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V2.Perturbations

/-!
# Nonvacuity of the same-count functor domain

DS04/DS08 (adaptation, discharged). The graph input domain has the theta witness.
On every actually constructed analytic/gluing datum, the domain of the universal
same-functor comparison clause is inhabited by the own mixed-polygon functor.
Functor existence is proved here, not included among the comparison assumptions.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
  (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
    (some : V2.Label → Option V2.Label)))
  (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
    (fun _ : Unit ↦ (none : Option V2.Label))))

/-- DS04/DS08, adaptation, discharged. The exact comparison domain of the residual root
contains an actual own-count functor, with fixed characters and mixed objects. -/
def NativeOwnFunctorExists : Prop :=
  letI := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  letI : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  ∃ (hdegree : CountParity S fSource)
    (hboundary : WeightedBoundary S fSource (sourceWeight G q βV βE))
    (hsquare : ∀ X : V2.Label, MixedScalarSquare D fR (completedWeight G q βV βE)
      none (some X) (completedPotential q)),
    let C := monotoneCategory S fSource (sourceWeight G q βV βE) hdegree hboundary
    ∃ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
        (w := completedPotential q)).toAInfinity)
      (hobj : ∀ X, F.obj X = ownMixedObjects D fR (completedWeight G q βV βE)
        none some (completedPotential q) hsquare X),
      V4.OwnCountFunctor D fR (completedWeight G q βV βE)
        none some (completedPotential q) hsquare C F hobj

omit [Fintype V] in
/-- DS04/DS08/AD02, adaptation. The proved native count identities imply nonvacuity
of the universal own-count comparison domain, for this very same constructed `D`. -/
theorem nativeOwnFunctorExists_of_countConclusions
    (h : NativeCountConclusions G q βV βE D fG fR fSource fTorus) :
    NativeOwnFunctorExists G q βV βE D fG fR fSource := by
  let := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  obtain ⟨hpar, hdegree, hboundary, _, _, hsquare, hpositive⟩ := h
  have hpinned := (coefficient_normalization G q βV βE).2.2.2.2.2.2
  obtain ⟨F, hobj, hcounts⟩ := V4.exists_ownCountFunctor_of_rootWeights G q βV βE
    (criticalLift G q) D fR fSource (criticalRoots q) (baseWeight G q βV βE)
    (boundaryWinding G) (completedWeight G q βV βE) hpinned hdegree hboundary
    (completedPotential q) hsquare hpar hpositive
  exact ⟨hdegree, hboundary, hsquare, F, hobj, hcounts⟩

end JainFirst.PaperFaithful
