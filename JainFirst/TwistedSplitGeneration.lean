module

public import JainFirst.TwistedComplexComparison
public import JainFirst.ParityKaroubiCohomology
import all JainFirst.TwistedComplexComparison
import all JainFirst.TwistedComplexShifts
import all JainFirst.ParityAInfinityFunctor

/-!
# Transfer to the formal split closure

The coordinate filtration proves the comparison for finite twisted sums of the generator.
For a cohomologically unital A∞ extension that realizes the unary comparison, the
comparison on formal summands follows by restriction to idempotents and retracts.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Idempotents

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O : Type u} {O' : Type u'} {Q : ParityLinearQuiver.{u, v, w} K O}
  {Q' : ParityLinearQuiver.{u', v', w} K O'} {C : AInfinityCategory Q}
  {D : AInfinityCategory Q'} (F : C.ParityFunctor D)

private theorem homologyMap_bijective_of_agreement
    {T S : C.OneSidedTwistedComplex} {X Y X' Y' : D.OneSidedTwistedComplex}
    (hX : X = X') (hY : Y = Y')
    {d d' : Module.End K (HomCochains T S)}
    {e : Module.End K (HomCochains X Y)} {e' : Module.End K (HomCochains X' Y')}
    {f : HomCochains T S →ₗ[K] HomCochains X Y}
    {f' : HomCochains T S →ₗ[K] HomCochains X' Y'}
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (he : e ∘ₗ e = 0) (he' : e' ∘ₗ e' = 0)
    (hf : f ∘ₗ d = e ∘ₗ f) (hf' : f' ∘ₗ d' = e' ∘ₗ f')
    (h₁ : d = d') (h₂ : HEq e e') (h₃ : HEq f f')
    (h : Function.Bijective (LinearMap.homologyMap f' hd' he' hf')) :
    Function.Bijective (LinearMap.homologyMap f hd he hf) := by
  subst X'
  subst Y'
  subst d'
  have heq := eq_of_heq h₂
  have hfeq := eq_of_heq h₃
  subst e'
  subst f'
  exact h

private theorem homDifferential_heq {X Y X' Y' : D.OneSidedTwistedComplex}
    (hX : X = X') (hY : Y = Y') : HEq (homDifferential X Y) (homDifferential X' Y') := by
  subst X'
  subst Y'
  rfl

/-- The generator endomorphism comparison implies the comparison for both parities
of the formal split closure, for any cohomologically unital extension realizing the
twisted differentials and unary path formula. -/
theorem splitHomComparison_bijective_of_generator (A : O)
    (hA : Function.Bijective (F.cohomologyMap A A))
    {TC : AInfinityCategory (homQuiver C)} {TD : AInfinityCategory (homQuiver D)}
    (G : TC.ParityFunctor TD) {U : TC.CohomologicalUnits} {V : TD.CohomologicalUnits}
    (hG : G.IsCohomologicallyUnital U V)
    (hC : ∀ T S, TC.m.differential T S = homDifferential T S)
    (hD : ∀ T S, TD.m.differential T S = homDifferential T S)
    (hObj : ∀ T, G.obj T = map F T)
    (hUnary : ∀ T S, HEq (G.component.first T S) (mapHomLinear F T S))
    {P P₀ Q₀ Q₁ : Karoubi (TC.CohomologyCategory U)}
    (hP₀ : P₀.X.obj.BuiltFrom A) (hQ₁ : Q₁.X.obj.BuiltFrom A)
    (rP : Retract P P₀) (rQ : Retract Q₀ Q₁) (p : ZMod 2) :
    Function.Bijective (G.splitCohomologyMapAt hG P Q₀ p) := by
  let T := P₀.X.obj
  let S := Q₁.X.obj
  have h : Function.Bijective (G.cohomologyMap T S) := by
    have he := (heq_of_eq (hD (G.obj T) (G.obj S))).trans
      (homDifferential_heq (hObj T) (hObj S))
    have hChain : G.component.first T S ∘ₗ TC.m.differential T S =
        TD.m.differential (G.obj T) (G.obj S) ∘ₗ G.component.first T S :=
      LinearMap.ext fun x ↦ G.chain T S x
    exact homologyMap_bijective_of_agreement (T := T) (S := S)
      (f := G.component.first T S) (f' := mapHomLinear F T S) (hObj T) (hObj S)
      (TC.differential_sq T S) (homDifferential_sq T S)
      (TD.differential_sq (G.obj T) (G.obj S)) (homDifferential_sq (map F T) (map F S))
      hChain (mapHomLinear_homDifferential F T S)
      (hC T S) he (hUnary T S) (mapHomCohomology_bijective_of_builtFrom F A hA T S hP₀ hQ₁)
  exact G.splitCohomologyMapAt_bijective_of_retracts hG rP rQ p
    (G.splitCohomologyMapAt_bijective hG P₀ Q₁ p (G.cohomologyMapAt_bijective T S h p))

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
