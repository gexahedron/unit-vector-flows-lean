module

public import JainFirst.Floer.V3.CurvedInsertions
public import JainFirst.Floer.V4.Cards.AlgebraFunctorEquations
public import JainFirst.PaperFaithful.ClassesCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity
import all JainFirst.Floer.V4.CountFunctor
import all JainFirst.PaperFaithful.ClassesCounts

/-!
# The actual binary right action in Smith's length-zero comparison

Smith v4, Definition 3.1 and Lemma 3.4 (PDF pp.22 and 24), identify the length-zero
part of Theta with the right module action, up to the actual perturbation comparison.
In characteristic two the signs in equation (3.6) disappear. The right action below
is the native weighted binary polygon count, with one universal self-input and one
distinguished mixed input. It is not an independently supplied map named Theta.

The arity-two count identity proves its chain equation. A scalar-square mixed
differential induces a square-zero endomorphism differential, as required by the
target matrix-factorization complex. The higher mixed Hochschild carrier, all Theta
Taylor components and comparison with separately chosen marked data remain AD09.
This file does not assert Smith's quasi-isomorphism or replace it by the binary action.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

section Endomorphisms

variable {R V : Type} [CommRing R] [CharP R 2] [AddCommGroup V] [Module R V]

/-- AD09: the characteristic-two endomorphism differential of the actual mixed
module operator. Its square is proved below from the displayed scalar curvature. -/
@[expose] def smithEndDifferential (d : Module.End R V) :
    Module.End R (Module.End R V) where
  toFun f := d ∘ₗ f + f ∘ₗ d
  map_add' f g := by
    rw [LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' r f := by
    ext x
    simp [smul_add]

omit [CharP R 2] in
/-- AD09: evaluation is the literal endomorphism differential, with no parity sign
remaining over characteristic two. -/
theorem smithEndDifferential_apply (d f : Module.End R V) (x : V) :
    smithEndDifferential d f x = d (f x) + f (d x) := rfl

/-- AD09: the actual scalar-square condition on the mixed module makes the displayed
endomorphism differential square zero. No arbitrary square-zero operator is chosen. -/
theorem smithEndDifferential_sq_of_scalar (d : Module.End R V) (w : R)
    (hd : d ∘ₗ d = w • LinearMap.id) :
    smithEndDifferential d ∘ₗ smithEndDifferential d = 0 := by
  have hD (x : V) : d (d x) = w • x := LinearMap.congr_fun hd x
  have htwo (x : V) : x + x = 0 := by
    rw [← two_smul R x, CharTwo.two_eq_zero, zero_smul]
  ext f x
  change d (d (f x) + f (d x)) + (d (f (d x)) + f (d (d x))) = 0
  rw [map_add, hD, hD, map_smul]
  calc
    _ = (w • f x + w • f x) + (d (f (d x)) + d (f (d x))) := by abel
    _ = 0 := by rw [htwo, htwo, add_zero]

end Endomorphisms

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  (fR : PositiveRigidFiniteness D) {R : Type} [CommRing R] [CharP R 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T X : O)

local notation "Q" => FloerCountData.cochainQuiver (R := R) D.degree
set_option quotPrecheck false in
local notation "m" => (ringMonotoneCounts D fR w).operations D.degree

/-- AD09: the native right-action count on the actual distinguished mixed module.
The input and output modules and coefficient character are those of the same `D`. -/
@[expose] def countedSmithRightAction : (D.Generators T T →₀ R) →ₗ[R]
    Module.End R (D.Generators T X →₀ R) := (m).comp T T X

/-- AD09: the binary action is exactly the native polygon operation on this path. -/
theorem countedSmithRightAction_apply (c : D.Generators T T →₀ R)
    (x : D.Generators T X →₀ R) :
    countedSmithRightAction D fR w T X c x = (m).comp T T X c x := rfl

/-- AD02/AD09: the explicit two-input count boundary gives the chain equation of
the actual right action. Obtaining it from native compactification is the ordinary
count-boundary obligation; it is not a source quasi-isomorphism assumption. -/
theorem countedSmithRightAction_chain
    (hpositive : ∀ (c : D.Generators T T →₀ R) (x : D.Generators T X →₀ R),
      (m).positiveStasheff ![T, T, X] ![(Q).ι T T c, (Q).ι T X x] = 0) :
    smithEndDifferential ((m).differential T X) ∘ₗ countedSmithRightAction D fR w T X =
      countedSmithRightAction D fR w T X ∘ₗ (m).differential T T := by
  refine LinearMap.ext fun c ↦ LinearMap.ext fun x ↦ ?_
  change (m).differential T X ((m).comp T T X c x) +
    (m).comp T T X c ((m).differential T X x) = (m).comp T T X ((m).differential T T c) x
  rw [V4.AlgebraFunctor.mixedUnary_chain_of_positive m T T X c x (hpositive c x)]
  rw [← add_assoc, ← two_smul R, CharTwo.two_eq_zero, zero_smul, zero_add]

/-- AD02/AD09: the same native bubble-inclusive compactification supplies the exact
two-input identity required by the right-action chain equation. The identity follows
by taking the source-label map to be `id`, so the first ordinary label can itself be
the universal object. No special-source quasi-isomorphism is a hypothesis. -/
theorem countedSmithRightAction_chain_of_gluing
    (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ a, DiscClass (L a) → ℤ)
    [∀ a (p : L a), Finite (MaslovTwoEvaluationFiber (J a) (μ a) p)]
    (hglue : V2.BubbleInclusiveGluing D J μ) :
    smithEndDifferential ((m).differential T X) ∘ₗ countedSmithRightAction D fR w T X =
      countedSmithRightAction D fR w T X ∘ₗ (m).differential T T := by
  apply countedSmithRightAction_chain D fR w T X
  intro c x
  let b : ∀ i : Fin 1,
      D.Generators ((![T, X]) i.castSucc) ((![T, X]) i.succ) →₀ R :=
    Fin.snoc (fun i ↦ i.elim0) x
  have he := mixedPositiveStasheff_of_gluing D fR J μ w T (_root_.id : O → O) hglue
    0 ![T, X] c b
  dsimp only at he
  have hpath : Fin.cons T (_root_.id ∘ ![T, X]) = ![T, T, X] := by
    funext i
    fin_cases i <;> rfl
  have hinput : Fin.cons ((Q).ι T (_root_.id ((![T, X]) 0)) c)
      (fun i : Fin 1 ↦ (Q).ι (_root_.id ((![T, X]) i.castSucc))
        (_root_.id ((![T, X]) i.succ)) (b i)) =
      ![(Q).ι T T c, (Q).ι T X x] := by
    funext i
    fin_cases i <;> rfl
  rw [hpath, hinput] at he
  exact he

end JainFirst.PaperFaithful
