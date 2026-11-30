module

public import JainFirst.Floer.V5_1.SourceClasses
public import JainFirst.Floer.V5.Cards.AlgebraRootWiring
import all JainFirst.Floer.V5_1.SourceClasses
import all JainFirst.Floer.V5.Cards.AlgebraRootWiring

/-!
# Reuse of the all-arity algebraic own-count construction

The new V5 algebra card proves the component equations from MixedPositiveStasheff
and coefficient compatibility, using V4's functorOfPositiveEquations. Source classes
of the K-native counts still lie in the literal source-class range. Thus the same
pinned-weight proof applies without a new component-equation hypothesis.
-/

public noncomputable section

open JainFirst.AInfinityCategory

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5_1

open V5

/-- Native K-counts, pinned weights and honest equations supply the same four count blocks.
There is no unit premise and no additional component-equation or functor hypothesis. -/
theorem exists_ownCountFunctor_of_pinnedWeights
    {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : TorusPlacement E}
    (D : HybridFloerGeometry G g) (H : InteriorHamiltonians (E := E))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (flow : FlowData (V := V) (E := E))
    (P : CountPresentation D) (fR : RigidFiniteness D P)
    [∀ X Y, Fintype (D.Generators X Y)] (roots : Dart E → Kˣ)
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ))
    (wR : HybridClass (G := G) (g := g) →+ Additive (EquatorJacobian.Completion roots)ˣ)
    (hnative : NativeCounts D H φ flow P) (hpinned : PinnedWeights G g roots w ν wR)
    (hd : CountParity D P fR) (hb : SourceBoundary D P fR w)
    (potential : EquatorJacobian.Completion roots)
    (hsquare : ∀ X, MixedScalarSquare D P fR wR X potential)
    (hpositive : MixedPositiveStasheff D P fR wR) :
    let C := sourceCategory D P fR w hd hb
    ∃ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
        (w := potential)).toAInfinity)
      (hobj : ∀ X, F.obj X = ownMixedObjects D P fR wR potential hsquare X),
      OwnCountComponents D P fR wR potential hsquare C F hobj := by
  apply V5.exists_ownCountFunctor_of_sourceWeights D P fR w wR _ hd hb
    potential hsquare hpositive
  intro n X x z u
  obtain ⟨B, hB⟩ := source_relClass_mem_range D H φ flow P hnative n X x z u
  rw [← hB]
  exact hpinned.2.1 B

end JainFirst.Floer.V5_1
