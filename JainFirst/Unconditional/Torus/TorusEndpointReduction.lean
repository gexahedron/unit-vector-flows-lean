module

public import JainFirst.Unconditional.Final.DirectEndpoint
public import JainFirst.Unconditional.Torus.TorusPinnedMap
import all JainFirst.Floer.V4.CountFunctor

/-!
# Endpoint obligation M7 reduced to count-level statements

`DirectTorusBijectiveAt i D fG fR fS fT` (endpoint row M7) asks, for every own-count functor
`F` of the source category, that `F.cohomologyMap .torus .torus` be bijective. By M4.0
(`cohomologyMap_bijective_of_koszul`, which removes `F`) it follows from
`TorusKoszulCriterion`, a statement about the geometry's counts only:

* (step 1) a linear identification `eV` of the literal mixed factorization
  `ownMixedObjects … .torus` with the factorwise Koszul model, carrying its total differential to
  `koszulDiff t u u'` (`CarriesKoszul`), with `t` a regular sequence;
* (steps 3–4) bijectivity of the even-corner evaluation composed with the pinned triangle-count
  map `pinnedTorusMap … .torus`.

This is an intermediate result: `TorusKoszulCriterion` is open for the selected geometry.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (i : ClassesInput)
  (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
  (fG : ∀ X Y, Fintype (D.Generators X Y))
  (fR : V3.PositiveRigidFiniteness D)
  (fS : V3.PositiveRigidFiniteness (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)))
  (fT : V3.PositiveRigidFiniteness (CO.universalGeometry i.graph D))
  [DecidableEq (Dart i.Edge)]

local notation "Rhat" => EquatorJacobian.Completion (criticalRoots i.weight)
local notation "χR" => completedWeight i.graph i.weight i.vertexLift i.edgeLift
local notation "W" => completedPotential i.weight

/-- **Steps (1), (3), (4) of the M4 route, at count level**, for one proof `hsquare` of the
mixed scalar squares: a Koszul identification of the literal torus mixed factorization with a
regular sequence `t`, and bijectivity of the Koszul evaluation of the pinned triangle counts. -/
def TorusKoszulCriterion
    (hsquare : ∀ X : V2.Label, V3.MixedScalarSquare D fR χR none (some X) W) : Prop :=
  letI := fG
  ∃ (eV : ((MatrixFactorization.toModuleDuplex (R := Rhat) (w := W)
        (V3.ownMixedObjects D fR χR none some W hsquare .torus)).X₀ ×
      (MatrixFactorization.toModuleDuplex (R := Rhat) (w := W)
        (V3.ownMixedObjects D fR χR none some W hsquare .torus)).X₁) ≃ₗ[Rhat]
        ((Dart i.Edge → Bool) → Rhat))
    (t u : Dart i.Edge → Rhat) (u' : Dart i.Edge → Rhatˣ),
    CarriesKoszul (MatrixFactorization.toModuleDuplex (R := Rhat) (w := W))
        (V3.ownMixedObjects D fR χR none some W hsquare .torus) eV t u u' ∧
      (∀ (V : Finset (Dart i.Edge)) (m : Dart i.Edge), m ∉ V → ∀ s : Rhat,
        t m * s ∈ Koszul.spanOf t V → s ∈ Koszul.spanOf t V) ∧
      Function.Bijective
        (koszulEvalOver W (k := K) (V3.ownMixedObjects D fR χR none some W hsquare .torus) eV
            (Ideal.span (Set.range t)) ∘ₗ
          pinnedTorusMap D fR (k := K) χR none some W hsquare .torus)

/-- **M7 from the count-level Koszul criterion.** If `TorusKoszulCriterion` holds for every
proof of the mixed scalar squares, the endpoint obligation `DirectTorusBijectiveAt` holds. -/
theorem directTorusBijectiveAt_of_koszulCriterion
    (h : ∀ hsquare, TorusKoszulCriterion i D fG fR hsquare) :
    DirectTorusBijectiveAt i D fG fR fS fT := by
  intro hdegree hboundary _ _ hsquare C F hobj hown
  obtain ⟨eV, t, u, u', hδ, hreg, hbij⟩ := h hsquare
  obtain ⟨hcomp, -⟩ := hown
  exact cohomologyMap_bijective_of_koszul D fR χR none some W hsquare C F hobj hcomp .torus eV
    hδ hreg hbij

end JainFirst.Unconditional.Torus
