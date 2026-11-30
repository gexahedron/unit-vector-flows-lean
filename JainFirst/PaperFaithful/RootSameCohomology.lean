module

public import JainFirst.PaperFaithful.RootSameFunctor
import all JainFirst.PaperFaithful.RootSameFunctor
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.MatrixFactorizationDG
import all JainFirst.ParityAInfinityFunctor

/-!
# The same native count matrices give the same cohomology-map bijectivity

The lower root quantifies over any functor whose positive components are its own
polygon counts. A source comparison with one constructed count functor must therefore
transfer to every accepted presentation. The preceding module proves equality of
components after object transport. This file proves the induced bijectivity equivalence.

No bijectivity, split-generation or unit-preservation conclusion is a premise. The
special pearl/source comparison for one functor is still AD09/AD11, rather than being
asserted on every supplied map separately.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open JainFirst.Floer JainFirst.Floer.V3
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

private theorem transport_multilinear_heq {α : Type*} {R : Type} [CommRing R]
    {n : ℕ} (M : Fin n → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (N : α → α → ModuleCat.{0} R) {a b c d : α} (ha : a = c) (hb : b = d)
    (f : MultilinearMap (RingHom.id R) M (N a b)) :
    HEq (show MultilinearMap (RingHom.id R) M (N c d) from by
      have v := f
      rw [ha, hb] at v
      exact v) f := by
  cases ha
  cases hb
  rfl

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  (fR : PositiveRigidFiniteness D)
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, MixedScalarSquare D fR w T (j X) potential)
  (C : AInfinityCategory (sourceQuiver D k j))

set_option quotPrecheck false in
local notation "B" => (MatrixFactorization.dgCategoryOver (K := k) potential).toAInfinity

omit [∀ X Y, Fintype (D.Generators X Y)] in
private theorem cohomology_bijective_iff_of_component_heq (F G : C.ParityFunctor B)
    (hobj : F.obj = G.obj)
    (hcomp : ∀ X Y, HEq (F.component 1 ![X, Y]) (G.component 1 ![X, Y])) (X Y : P) :
    Function.Bijective (F.cohomologyMap X Y) ↔
      Function.Bijective (G.cohomologyMap X Y) := by
  rcases F with ⟨f, fc, fd, fchain, fbin, fhigher⟩
  rcases G with ⟨g, gc, gd, gchain, gbin, ghigher⟩
  change f = g at hobj
  subst g
  have he : fc 1 ![X, Y] = gc 1 ![X, Y] := eq_of_heq (hcomp X Y)
  have hfirst : fc.first X Y = gc.first X Y := by
    simp only [FunctorComponents.first, he]
  simp only [ParityFunctor.cohomologyMap, hfirst]

private theorem ownObjectComponent_heq (F : C.ParityFunctor B)
    (hobj : ∀ X, F.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (n : ℕ) (X : Fin (n + 1) → P) :
    HEq (ownObjectComponent D fR w T j potential hsquare C F hobj n X)
      (F.component n X) := by
  simpa only [ownObjectComponent] using
    transport_multilinear_heq _
      ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (hobj (X 0)) (hobj (X (Fin.last n))) (F.component n X)

/-- AD09/AD11: all accepted presentations of the SAME native count functor have
equivalent cohomology-map bijectivity, for every pair of source objects. The only
inputs are their original four count-matrix specifications and object equalities;
in particular neither native bijectivity endpoint is assumed. -/
theorem ownCountFunctor_cohomologyMap_bijective_iff
    (F G : C.ParityFunctor B)
    (hF : ∀ X, F.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (hG : ∀ X, G.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (hcF : OwnCountComponents D fR w T j potential hsquare C F hF)
    (hcG : OwnCountComponents D fR w T j potential hsquare C G hG) (X Y : P) :
    Function.Bijective (F.cohomologyMap X Y) ↔
      Function.Bijective (G.cohomologyMap X Y) := by
  apply cohomology_bijective_iff_of_component_heq D j potential C F G
    (funext fun Z ↦ (hF Z).trans (hG Z).symm) ?_ X Y
  intro A Z
  have he := ownObjectComponent_eq_of_counts D fR w T j potential hsquare C F G hF hG
    hcF hcG 1 (by decide) ![A, Z]
  exact (ownObjectComponent_heq D fR w T j potential hsquare C F hF 1 ![A, Z]).symm.trans
    ((heq_of_eq he).trans
      (ownObjectComponent_heq D fR w T j potential hsquare C G hG 1 ![A, Z]))

end JainFirst.PaperFaithful
