module

public import JainFirst.Unconditional.OrdinaryPearl.TrineMinimalModelFactor
public import JainFirst.Unconditional.OrdinaryPearl.AntidiagonalUnaryFamily
public import JainFirst.Unconditional.OrdinaryPearl.LocalComplexCanonical

/-!
# The Gate 5 local objects, in the exact form consumed by the ordinary endpoints

For all vertex weight triples and every edge count this supplies the three local witnesses of
`Pearl.OrdinaryLocalPSSAcceptance` and `Unconditional.Pearl.OrdinaryLocalPSSRetraction`:
the trine factors (minimal model, `TrineMinimalModelFactor`) and the literal ordinary
antidiagonal unary families with their index theorem (`AntidiagonalUnaryFamily`). The two
complexes consumed downstream are the canonical zero-differential complexes. The remaining
clauses of both endpoints are the counted PSS comparisons (Gate 6).
-/

public noncomputable section

open TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful.Pearl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The local witnesses, with the antidiagonal family the literal ordinary one for the given
structure and Morse datum, and both consumed complexes identified with the canonical ones. -/
theorem exists_localObjects {n m : ℕ} (qV : Fin n → Fin 3 → Kˣ)
    (hqV : ∀ v, ∑ i, ((qV v i : K)⁻¹) = 0)
    (J : SmoothAlmostComplexStructure antidiagonalModel (UnitSphere × UnitSphere))
    (M : AntidiagonalMorseDatum) :
    ∃ (TV : ∀ v, MixedTrineFactor (qV v) (hqV v))
      (TE : Fin m → MapFamily (Fin 2) (Fin 2) AntidiagonalDiscClass)
      (hE : ∀ e, AntidiagonalUnaryRigidIndex (TE e)),
      (∀ e, TE e = ordinaryAntidiagonalUnaryFamily J M) ∧
      (∀ v, (TV v).complex = trineCanonicalComplex) ∧
      ∀ e (w : AntidiagonalDiscClass →+ Additive Kˣ),
        antidiagonalUnaryComplex (TE e) (hE e) w = antidiagonalCanonicalComplex :=
  ⟨fun v ↦ minimalMixedTrineFactor minimalTrinePoint (hqV v),
    fun _ ↦ ordinaryAntidiagonalUnaryFamily J M,
    fun _ ↦ ordinaryAntidiagonalUnary_rigidIndex J M,
    fun _ ↦ rfl,
    fun _ ↦ mixedTrineFactor_complex_eq_canonical _,
    fun _ w ↦ antidiagonalUnaryComplex_eq_canonical _ _ w⟩

end JainFirst.Unconditional.OrdinaryPearl
