module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryWeights
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryPaperInterface
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumPaperNullary
import all JainFirst.LocalPearlCounts
import all JainFirst.FloerCountData

/-! Direct weighted vanishing from the literal selected nullary and unary fibres. -/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.FloerCountData

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection
variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]

/-- The paper's two weighted operation matrices vanish directly from the
literal counts on this selector. The outer finiteness hypothesis is used
to form the existing all-arity `OperationFamily.counts` object. -/
theorem selectedPaperLaurentOperations_zero (D : Family) (hf : (withMinimumCollisions D).FiniteFibres)
    {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (hq : ∑ j, ((q j : K)⁻¹) = 0) :
    (∀ z, (trinePearlLaurentCounts β ((withMinimumCollisions D).counts hf)).singleCoeff ![] z = 0) ∧
    ∀ i z, (trinePearlLaurentCounts β ((withMinimumCollisions D).counts hf)).singleCoeff ![i] z = 0 := by
  refine ⟨trinePearlLaurent_curvature_eq_zero β hq _ _ (triangle_evaluationCounts_equal _)
    (selectedPaperCurvature D hf), ?_⟩
  intro i z
  rw [trinePearlLaurentCounts, singleCoeff_map, selectedPaperUnaryCoeff]
  exact actualUnaryLaurent_eq_zero D β hq i z

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
