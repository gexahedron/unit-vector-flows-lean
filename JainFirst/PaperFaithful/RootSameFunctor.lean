module

public import JainFirst.Floer.V4.Cards.AlgebraFunctorCounts
import all JainFirst.Floer.V4.Cards.AlgebraFunctorCounts
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorization
import all JainFirst.ParityDGCategory

/-!
# Uniqueness of the actual own-count components

The lower comparison must use the same mirror functor. Its positive components are
already specified by all four native count matrices in `OwnCountComponents`.
This file proves uniqueness after the supplied object identifications, on generators
and then on arbitrary cochains. Consequently comparison with the constructed count
functor cannot silently substitute another linear map in positive arity.

This is the same-native-map part of AD09/AD11. It does not identify the native count
functor with Smith's special pearl functor, and it proves no source quasi-isomorphism.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open JainFirst.Floer JainFirst.Floer.V3
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] V3.mixedFactorization MatrixFactorization.toModuleDuplex
  FloerCountData.cochainQuiver ParityLinearQuiver.ofHom ParityLinearQuiver.restrictScalars

private theorem transport_multilinear_apply {α : Type*} {R : Type} [CommRing R]
    {n : ℕ} (M : Fin n → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (N : α → α → ModuleCat.{0} R) {a b c d : α} (ha : a = c) (hb : b = d)
    (f : MultilinearMap (RingHom.id R) M (N a b)) (x : ∀ i, M i) :
    (show MultilinearMap (RingHom.id R) M (N c d) from by
      have v := f
      rw [ha, hb] at v
      exact v) x =
    (show N c d from by
      have v := f x
      rw [ha, hb] at v
      exact v) := by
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

/-- AD09/AD11: transport only the two object equalities of the actual functor component.
No cochain equivalence or independently chosen replacement map occurs in this definition. -/
def ownObjectComponent (F : C.ParityFunctor B)
    (hobj : ∀ X, F.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (n : ℕ) (X : Fin (n + 1) → P) :
    MultilinearMap (RingHom.id k)
      (fun i : Fin n ↦ D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ k)
      (((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
        (ownMixedObjects D fR w T j potential hsquare (X 0))
        (ownMixedObjects D fR w T j potential hsquare (X (Fin.last n)))) := by
  have v := F.component n X
  rw [hobj (X 0), hobj (X (Fin.last n))] at v
  exact v

/-- AD09/AD11: all four actual generator matrices determine the transported cochain.
This is an equality of the original functors' components, not a source-map assertion. -/
theorem ownCountCochain_eq_of_counts
    (F G : C.ParityFunctor B)
    (hF : ∀ X, F.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (hG : ∀ X, G.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (hcF : OwnCountComponents D fR w T j potential hsquare C F hF)
    (hcG : OwnCountComponents D fR w T j potential hsquare C G hG)
    (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))) :
    ownCountCochain D fR w T j potential hsquare C F hF X x =
      ownCountCochain D fR w T j potential hsquare C G hG X x := by
  obtain ⟨hF00, hF11, hF01, hF10⟩ := hcF n hn X x
  obtain ⟨hG00, hG11, hG01, hG10⟩ := hcG n hn X x
  apply Prod.ext <;> apply Prod.ext <;> apply ModuleCat.hom_ext
  all_goals
    apply Finsupp.basisSingleOne.ext
    intro a
    ext z
  · exact (hF00 a z).trans (hG00 a z).symm
  · exact (hF11 a z).trans (hG11 a z).symm
  · exact (hF01 a z).trans (hG01 a z).symm
  · exact (hF10 a z).trans (hG10 a z).symm

/-- AD09/AD11: uniqueness holds on arbitrary source cochains in every positive arity.
The actual generator basis spans each source module, so no finite-table replacement
or homology dimension argument is needed. -/
theorem ownObjectComponent_eq_of_counts
    (F G : C.ParityFunctor B)
    (hF : ∀ X, F.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (hG : ∀ X, G.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (hcF : OwnCountComponents D fR w T j potential hsquare C F hF)
    (hcG : OwnCountComponents D fR w T j potential hsquare C G hG)
    (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → P) :
    ownObjectComponent D fR w T j potential hsquare C F hF n X =
      ownObjectComponent D fR w T j potential hsquare C G hG n X := by
  apply Module.Basis.ext_multilinear (fun _ ↦ Finsupp.basisSingleOne)
  intro x
  have hv (J : C.ParityFunctor B)
      (hJ : ∀ X, J.obj X = ownMixedObjects D fR w T j potential hsquare X) :
      ownObjectComponent D fR w T j potential hsquare C J hJ n X
          (fun i ↦ Finsupp.single (x i) 1) =
        ownCountCochain D fR w T j potential hsquare C J hJ X x := by
    simpa only [ownObjectComponent, ownCountCochain] using
      transport_multilinear_apply _
        ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
        (hJ (X 0)) (hJ (X (Fin.last n))) (J.component n X)
        (fun i ↦ Finsupp.single (x i) 1)
  simp only [Finsupp.coe_basisSingleOne]
  rw [hv F hF, hv G hG]
  exact ownCountCochain_eq_of_counts D fR w T j potential hsquare C F G hF hG hcF hcG
    n hn X x

/-- AD09/AD11: any accepted own-count functor has the constructed native components.
The positive component equations and count parity here are the already explicit
ordinary count inputs, not a conclusion about a special pearl source model. -/
theorem ownObjectComponent_eq_countComponents
    (F : C.ParityFunctor B)
    (hobj : ∀ X, F.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (hc : OwnCountComponents D fR w T j potential hsquare C F hobj)
    (hdegree : CountParity D fR)
    (heq : V4.AlgebraFunctor.CountComponentEquations D fR w T j potential hsquare C)
    (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → P) :
    ownObjectComponent D fR w T j potential hsquare C F hobj n X =
      V4.AlgebraFunctor.countComponents (k := k) D fR w T j potential hsquare n X :=
  ownObjectComponent_eq_of_counts D fR w T j potential hsquare C F
    (V4.AlgebraFunctor.countFunctorOfPositiveEquations D fR w T j potential hsquare
      C hdegree heq) hobj (fun _ ↦ rfl) hc
    (V4.AlgebraFunctor.countFunctor_ownCountComponents D fR w T j potential hsquare
      C hdegree heq) n hn X

end JainFirst.PaperFaithful
