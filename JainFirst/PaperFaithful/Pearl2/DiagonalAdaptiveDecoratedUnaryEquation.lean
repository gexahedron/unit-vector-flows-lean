module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnaryDisc
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnaryOrder
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnarySourceDescent
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnaryDisc
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnaryOrder
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnarySource
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier

/-! The actual diagonal unary fields are pulled back from the decorated
source coordinate and descend through the physical diagonal-disc comparison. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

/-- This equation takes the decorated source as input. The target point is
only the point at which the vector field is evaluated. -/
def decoratedSharedUnaryField (R : ℝ) (d : DecoratedUnarySource) :
    ℝ → (q : TrineLevel) → TangentSpace 𝕀 q :=
  sharedBinaryInputField (sharedUnarySourceParameter R d.parameter)

theorem decoratedSharedUnaryField_transport (R : ℝ) (f : DiscAutomorphism) (d e : DecoratedUnarySource)
    (hC : f.toFun d.center = e.center) (h₁ : f.toFun d.first = e.first)
    (h₂ : f.toFun d.second = e.second) :
    decoratedSharedUnaryField R d = decoratedSharedUnaryField R e := by
  rw [decoratedSharedUnaryField, decoratedSharedUnaryField,
    DecoratedUnarySource.parameter_transport f d e hC h₁ h₂]

private theorem decoratedParameter_of_mark {i : Fin 3}
    (q : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i))
    (s : ℝ) (hm : triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 q) ⟨q, rfl⟩ = sharedUnarySecondMark s)
    (d : DecoratedUnaryDisc i) (h : Quotient.mk _ d.disc = q) :
    d.source.parameter = s := by
  let m (e : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)) :=
    triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 e) ⟨e, rfl⟩
  have hMark : d.source.normalizedSecond = sharedUnarySecondMark s :=
    d.normalizedSecond_eq.symm.trans ((congrArg m h).trans hm)
  rw [DecoratedUnarySource.parameter, hMark]
  exact phase_parameter_recover s

/-- For an actual diagonal configuration its physical phase is literally
the parameter of any of its decorated representatives. -/
theorem decoratedSharedUnary_parameter {A : ℝ → ℝ} {k z : Fin 4} {i : Fin 3}
    (u : SharedUnaryConfiguration A k z i) (d : DecoratedUnaryDisc i)
    (h : Quotient.mk _ d.disc = u.disc) :
    d.source.parameter = u.phase :=
  decoratedParameter_of_mark u.disc u.phase u.markedDomain d h

theorem DecoratedUnarySource.sourcePhase_parameter (d : DecoratedUnarySource) :
    sourcePhase d.parameter = d.normalizedSecond.val := by
  have h : (d.normalizedSecond.val : Circle) ≠ 1 := by
    intro he
    exact d.normalizedSecond.property
      (he.trans (Subtype.ext FirstUnaryMorseBoundary.firstMark_value).symm)
  obtain ⟨s, hs⟩ := sourcePhase_exhaustive d.normalizedSecond.val h
  have hr : d.parameter = s := by
    rw [DecoratedUnarySource.parameter, ← hs]
    exact phase_parameter_recover s
  rw [hr, hs]

/-- The same full field occurs in the physical diagonal quotient and
in its decorated source representation. -/
theorem decoratedSharedUnaryField_eq {k z : Fin 4} {i : Fin 3} (R : ℝ)
    (u : SharedUnaryConfiguration (sharedUnarySourceParameter R) k z i)
    (d : DecoratedUnaryDisc i) (h : Quotient.mk _ d.disc = u.disc) :
    decoratedSharedUnaryField R d.source = sharedBinaryInputField (sharedUnarySourceParameter R u.phase) := by
  rw [decoratedSharedUnaryField, decoratedSharedUnary_parameter u d h]

/-- The physical quotient with the two exterior marks interchanged. -/
def sharedUnarySwapOrbit {B : IntegralTrineRelativeSecondHomology}
    (q : DiscModuli (L := triangle) triangleProductStructure 2 B) :
    DiscModuli (L := triangle) triangleProductStructure 2 B := TopUnary.swapOrbit q

theorem sharedUnarySwapOrbit_eval {B : IntegralTrineRelativeSecondHomology}
    (q : DiscModuli (L := triangle) triangleProductStructure 2 B) (j : Fin 2) :
    DiscModuli.eval j (sharedUnarySwapOrbit q) = DiscModuli.eval (Fin.revPerm j) q :=
  TopUnary.swapOrbit_eval q j

theorem sharedUnarySwapOrbit_twice {B : IntegralTrineRelativeSecondHomology}
    (q : DiscModuli (L := triangle) triangleProductStructure 2 B) :
    sharedUnarySwapOrbit (sharedUnarySwapOrbit q) = q := TopUnary.swapOrbit_twice q

/-- Swapping the two marks of the actual physical quotient negates its
normalized phase. This assertion uses the literal quotient, with both
marks interchanged and the same interior diagonal decoration. -/
theorem sharedUnary_swappedPhase {i : Fin 3}
    (q : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)) (s : ℝ)
    (hMark : triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 q) ⟨q, rfl⟩ = sharedUnarySecondMark s) :
    (triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 (sharedUnarySwapOrbit q))
      ⟨sharedUnarySwapOrbit q, rfl⟩).val = sourcePhase (-s) := by
  obtain ⟨v, hv⟩ := (DecoratedUnaryDisc.forgetEquiv i).surjective q
  obtain ⟨d, rfl⟩ := Quotient.exists_rep v
  have hd : Quotient.mk _ d.disc = q := d.forgetEquiv_mk.symm.trans hv
  let b : DecoratedUnaryDisc i := ⟨TopUnary.swapDisc d.disc, d.center, d.incidence⟩
  have hb : Quotient.mk _ b.disc = sharedUnarySwapOrbit q := congrArg sharedUnarySwapOrbit hd
  have hs : b.source.parameter = -s :=
    (DecoratedUnarySource.parameter_swap d.source).trans (congrArg Neg.neg (decoratedParameter_of_mark q s hMark d hd))
  let f (q : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)) :=
    (triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 q) ⟨q, rfl⟩).val
  change f (sharedUnarySwapOrbit q) = sourcePhase (-s)
  rw [← hb]
  exact (congrArg Subtype.val b.normalizedSecond_eq).trans
    (b.source.sourcePhase_parameter.symm.trans (congrArg sourcePhase hs))

/-- The opposite far fields of this exact cutoff do not descend to the
bare ordered pair of marks. The decoration carries that information. -/
theorem sharedUnaryCutoff_no_bare_descent (R : ℝ) (hR : 0 ≤ R) :
    ¬ ∀ (s t : ℝ) (f : DiscAutomorphism), f.toFun 1 = 1 →
      f.toFun (sourcePhase s : ℂ) = (sourcePhase t : ℂ) →
      sharedBinaryInputField (sharedUnarySourceParameter R s) =
        sharedBinaryInputField (sharedUnarySourceParameter R t) := by
  intro h
  have he := sharedUnaryField_eq_of_undecorated_descent (sharedUnarySourceParameter R) h (-R - 1) (R + 1)
  rw [sharedUnarySourceParameter_left _ _ hR le_rfl,
    sharedUnarySourceParameter_right _ _ hR le_rfl] at he
  norm_num at he

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
