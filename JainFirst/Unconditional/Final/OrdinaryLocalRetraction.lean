module

public import JainFirst.PaperFaithful.Pearl.CountedPSSRetraction
public import JainFirst.PaperFaithful.Pearl.GraphUnaryPearlPSS

/-!
# The reduced ordinary local premise: counted PSS retractions

`Pearl.OrdinaryLocalPSSAcceptance` asks for the full `CappedCountedPSSAcceptance`
into both literal global self complexes. Local nonvanishing uses only the forward
and reverse counted chain maps and the pearl-side composite homotopy
`Ψ Φ = id + d K + K d`.

The reduced premise below keeps, for each of the two literal targets
`C.homComplex .vertex .vertex` and `C.homComplex .edge .edge`:

* the finite generator types and the specified generator bases of the pearl
  complex and of the literal target complex;
* the class-labelled forward, reverse and pearl-homotopy configuration families,
  with finite fibres;
* their counts specialized by the original character `w`, through
  `FloerCountData.weightSpecialization w`;
* the two chain-map equations, the pearl homotopy degree condition and the pearl
  composite identity, all on those counted maps.

It drops only the chord-side homotopy family, the other composite identity and the
continuation data. The local models are the same ordinary mixed trine factors and
actual antidiagonal unary complexes as in the full premise.

This is a premise, not a construction; the counted families are still Gate 6 work.
-/

public noncomputable section

open CategoryTheory
open JainFirst.Floer JainFirst.PaperFaithful JainFirst.PaperFaithful.Pearl
open scoped BigOperators

namespace JainFirst.Unconditional.Pearl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
  {Λ : Type} [AddCommMonoid Λ] (w : Λ →+ Additive Kˣ)
  {n m : ℕ} (qV : Fin n → Fin 3 → Kˣ) (hqV : ∀ v, ∑ j, ((qV v j : K)⁻¹) = 0)
  (qE : Fin m → Kˣ)

/-- The ordinary local models of `Pearl.OrdinaryLocalPSSAcceptance`, compared with
the two literal self complexes of `C` by counted forward/reverse PSS maps and a
counted pearl-side composite homotopy only. -/
@[expose] def OrdinaryLocalPSSRetraction : Prop :=
  ∃ (TV : ∀ v, MixedTrineFactor (qV v) (hqV v))
    (TE : Fin m → MapFamily (Fin 2) (Fin 2) AntidiagonalDiscClass)
    (hE : ∀ e, AntidiagonalUnaryRigidIndex (TE e)),
    CappedCountedPSSRetraction w (tensorSelfComplex n (fun v ↦ (TV v).complex))
      (C.homComplex .vertex .vertex) ∧
    CappedCountedPSSRetraction w
      (tensorSelfComplex m (fun e ↦ antidiagonalUnaryComplex (TE e) (hE e)
        (antidiagonalBackgroundBrane (qE e)).evaluate.toAddMonoidHom))
      (C.homComplex .edge .edge)

/-- The reduced ordinary local premise gives self-nonvanishing of the same `C`. -/
theorem sourceSelfNonzero_of_ordinaryLocalPSSRetraction
    (h : OrdinaryLocalPSSRetraction C w qV hqV qE) : V4.SourceSelfNonzero C := by
  obtain ⟨TV, TE, hE, hV, hE'⟩ := h
  exact sourceSelfNonzero_of_countedPeriodicRetractions w C n m _ _
    (fun v ↦ (TV v).even_nonzero)
    (fun e ↦ antidiagonalUnaryComplex_even_nonzero (TE e) (hE e)
      (antidiagonalBackgroundBrane (qE e)).evaluate.toAddMonoidHom) hV hE'

end JainFirst.Unconditional.Pearl
