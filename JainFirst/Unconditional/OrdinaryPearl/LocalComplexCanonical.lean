module

public import JainFirst.PaperFaithful.Pearl.GraphUnaryPearlPSS

/-!
# The local complexes consumed by the ordinary endpoint do not depend on the witness

`Pearl.OrdinaryLocalPSSAcceptance` (and the reduced retraction premise) consumes the
local factors only through `MixedTrineFactor.complex` and `antidiagonalUnaryComplex`.
Both are count complexes whose weighted counts are proved to vanish. Hence each equals
the fixed zero-differential complex on its labelled generators, whatever witness is
supplied.

Consequences recorded here:

* the counted PSS work of Gate 6 can be done against the two canonical complexes
  `trineCanonicalComplex` and `antidiagonalCanonicalComplex`, independently of which
  Gate 5 witness is finally chosen;
* conversely the consumed types do not certify that a witness comes from the ordinary
  pearl moduli. Provenance is certified only by separate realization theorems such as
  `ordinaryAntidiagonalUnaryRealization`.
-/

public noncomputable section

open CategoryTheory
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful.Pearl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Congr

variable {R I : Type} [CommRing R] [Finite I] (degree : I → ZMod 2)

/-- Two vanishing count complexes with equal count matrices are equal. -/
theorem vanishingUnaryCountComplex_congr {c c' : I → I → R} (hc : c = c')
    (h : ∀ i j, c i j = 0) (h' : ∀ i j, c' i j = 0) :
    vanishingUnaryCountComplex degree c h = vanishingUnaryCountComplex degree c' h' := by
  subst hc
  rfl

end Congr

section Antidiagonal

variable {k : Type} [Field k] [CharP k 2]

/-- The zero-differential complex on the two antidiagonal generators. -/
abbrev antidiagonalCanonicalComplex : FloerTensor.PeriodicComplex k :=
  vanishingUnaryCountComplex (fun i : Fin 2 ↦ (antidiagonalPearlDegree i : ZMod 2))
    (fun _ _ ↦ (0 : k)) (fun _ _ ↦ rfl)

/-- Every family satisfying the consumed index predicate has the canonical complex. -/
theorem antidiagonalUnaryComplex_eq_canonical
    (D : MapFamily (Fin 2) (Fin 2) AntidiagonalDiscClass) (h : AntidiagonalUnaryRigidIndex D)
    (w : AntidiagonalDiscClass →+ Additive kˣ) :
    antidiagonalUnaryComplex D h w = antidiagonalCanonicalComplex :=
  vanishingUnaryCountComplex_congr _
    (funext₂ fun i z ↦ antidiagonalUnary_weightedCount_eq_zero D h w i z)
    (antidiagonalUnary_weightedCount_eq_zero D h w) _

/-- **Negative control.** Any two such families have literally the same complex. -/
theorem antidiagonalUnaryComplex_eq_of_rigidIndex
    (D D' : MapFamily (Fin 2) (Fin 2) AntidiagonalDiscClass)
    (h : AntidiagonalUnaryRigidIndex D) (h' : AntidiagonalUnaryRigidIndex D')
    (w : AntidiagonalDiscClass →+ Additive kˣ) :
    antidiagonalUnaryComplex D h w = antidiagonalUnaryComplex D' h' w :=
  (antidiagonalUnaryComplex_eq_canonical D h w).trans
    (antidiagonalUnaryComplex_eq_canonical D' h' w).symm

end Antidiagonal

section Trine

/-- The zero-differential complex on the four trine generators. -/
abbrev trineCanonicalComplex : FloerTensor.PeriodicComplex K :=
  vanishingUnaryCountComplex (fun i : Fin 4 ↦ (trinePearlDegree i : ZMod 2))
    (fun _ _ ↦ (0 : K)) (fun _ _ ↦ rfl)

/-- Every mixed trine factor has the canonical complex. -/
theorem mixedTrineFactor_complex_eq_canonical {q : Fin 3 → Kˣ} {hq : ∑ i, ((q i : K)⁻¹) = 0}
    (T : MixedTrineFactor q hq) : T.complex = trineCanonicalComplex :=
  vanishingUnaryCountComplex_congr _ (funext₂ fun i z ↦
    T.data.weightedUnaryCount_eq_zero T.unaryFinite T.binaryFinite (localTrineLift q hq)
      T.accepted hq T.chosen i z)
    (T.data.weightedUnaryCount_eq_zero T.unaryFinite T.binaryFinite (localTrineLift q hq)
      T.accepted hq T.chosen) _

/-- **Negative control.** Any two mixed trine factors with the same weights have literally
the same complex. -/
theorem mixedTrineFactor_complex_eq {q : Fin 3 → Kˣ} {hq : ∑ i, ((q i : K)⁻¹) = 0}
    (T T' : MixedTrineFactor q hq) : T.complex = T'.complex :=
  (mixedTrineFactor_complex_eq_canonical T).trans (mixedTrineFactor_complex_eq_canonical T').symm

end Trine

end JainFirst.Unconditional.OrdinaryPearl
