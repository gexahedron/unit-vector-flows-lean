module

public import JainFirst.PaperFaithful.Pearl.TrineBinaryPearls
public import JainFirst.PaperFaithful.Pearl.SelectedTrineUnaryComplex
public import JainFirst.PaperFaithful.Pearl.AntidiagonalUnaryComplex
public import JainFirst.PaperFaithful.Pearl.UnaryLocalPSS
public import JainFirst.PaperFaithful.Pearl.LocalConstruction

/-!
# Two exact local unary models for the graph comparison

For each local trine one may use the ordinary mixed binary calculation or the
explicit selected unary count calculation. In both constructions the PSS
obligations refer to the resulting actual periodic differential and the
fixed graph category.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false

/-- Chosen ordinary Morse models and their mixed binary comparisons for one trine. -/
structure MixedTrineFactor (q : Fin 3 → Kˣ) (hq : ∑ i, ((q i : K)⁻¹) = 0) where
  models : Type
  data : TrineMixedPearlData models
  unaryFinite : ∀ a, (data.unary a).FiniteFibres
  binaryFinite : ∀ a, (data.binary a).FiniteFibres
  chosen : models
  accepted : data.Accepted unaryFinite binaryFinite (localTrineLift q hq)

/-- The chosen actual unary complex from the mixed trine calculation. -/
abbrev MixedTrineFactor.complex {q : Fin 3 → Kˣ} {hq : ∑ i, ((q i : K)⁻¹) = 0}
    (T : MixedTrineFactor q hq) : FloerTensor.PeriodicComplex K :=
  T.data.periodicComplex T.unaryFinite T.binaryFinite (localTrineLift q hq) T.accepted hq T.chosen

theorem MixedTrineFactor.even_nonzero {q : Fin 3 → Kˣ} {hq : ∑ i, ((q i : K)⁻¹) = 0}
    (T : MixedTrineFactor q hq) : Nontrivial (T.complex.homology 0) :=
  T.data.periodicComplex_even_nonzero T.unaryFinite T.binaryFinite (localTrineLift q hq)
    T.accepted hq T.chosen

section Graph

variable {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
  {Λ : Type} [AddCommMonoid Λ] (w : Λ →+ Additive Kˣ)
  {n m : ℕ} {qV : Fin n → Fin 3 → Kˣ} (hqV : ∀ v, ∑ i, ((qV v i : K)⁻¹) = 0)
  (qE : Fin m → Kˣ)
  (E : Fin m → MapFamily (Fin 2) (Fin 2) AntidiagonalDiscClass)
  (hE : ∀ e, AntidiagonalUnaryRigidIndex (E e))

/-- The ordinary mixed binary argument on each trine, the actual antidiagonal
indices, and both counted PSS comparisons supply the graph self nonvanishing. -/
theorem sourceSelfNonzero_of_mixedTrineCountedPSS
    (V : ∀ v, MixedTrineFactor (qV v) (hqV v))
    (compareV : CappedCountedPSSAcceptance w (tensorSelfComplex n (fun v ↦ (V v).complex))
      (C.homComplex .vertex .vertex))
    (compareE : CappedCountedPSSAcceptance w (tensorSelfComplex m (fun e ↦
      antidiagonalUnaryComplex (E e) (hE e) (antidiagonalBackgroundBrane (qE e)).evaluate.toAddMonoidHom))
      (C.homComplex .edge .edge)) :
    V4.SourceSelfNonzero C :=
  sourceSelfNonzero_of_cappedCountedPeriodicProducts w C n m _ _
    (fun v ↦ (V v).even_nonzero)
    (fun e ↦ antidiagonalUnaryComplex_even_nonzero (E e) (hE e)
      (antidiagonalBackgroundBrane (qE e)).evaluate.toAddMonoidHom) compareV compareE

open Pearl2.FirstUnaryOperationSelection Pearl2.DiagonalMorse.AdaptiveMinimum

/-- The explicit selected unary solutions give the same conditional endpoint
once the genuine PSS comparison is established for their actual complex. -/
theorem sourceSelfNonzero_of_selectedTrineCountedPSS
    (V : Fin n → Family)
    (compareV : CappedCountedPSSAcceptance w
      (tensorSelfComplex n (fun v ↦ selectedTrineUnaryComplex
        (localTrineLift (qV v) (hqV v)) (hqV v) (V v))) (C.homComplex .vertex .vertex))
    (compareE : CappedCountedPSSAcceptance w (tensorSelfComplex m (fun e ↦
      antidiagonalUnaryComplex (E e) (hE e) (antidiagonalBackgroundBrane (qE e)).evaluate.toAddMonoidHom))
      (C.homComplex .edge .edge)) :
    V4.SourceSelfNonzero C :=
  sourceSelfNonzero_of_cappedCountedPeriodicProducts w C n m _ _
    (fun v ↦ selectedTrineUnaryComplex_even_nonzero _ _ (V v))
    (fun e ↦ antidiagonalUnaryComplex_even_nonzero (E e) (hE e)
      (antidiagonalBackgroundBrane (qE e)).evaluate.toAddMonoidHom) compareV compareE

end Graph

end JainFirst.PaperFaithful.Pearl
