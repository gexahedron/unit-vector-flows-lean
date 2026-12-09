module

public import JainFirst.Native.StripAnalysis.StripBinaryProductCarrier
public import JainFirst.Native.StripAnalysis.StripScalarAngleFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryIncomingPlanarAngleCaps

/-! Reduction of the original binary weighted strip operator to its
compact factor once its actual incoming symbol splits. -/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Pairwise

open NativeInterface.V2 Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local instance sameFibreSymbolFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At the unchanged weight of a same-fibre chart, a block-diagonal
physical symbol is onto whenever its compact factor is onto. The
planar coefficient is exactly the original slope/horizontal trace
operator, not an extra surjectivity assumption. -/
theorem sameFibreSymbol_surjective_of_compact
    {m δ : ℝ} (hm : m < 0) (hδ : 0 ≤ δ) (hδm : δ < -Real.arctan m)
    (Q : Bool → ℝ → Submodule ℝ V)
    (A : Lp (((ℂ × V) × (ℂ × V) × (ℂ × V)) →L[ℝ] (ℂ × V)) ∞ μ)
    (D : Lp ((V × V × V) →L[ℝ] V) ∞ μ)
    (hs : ∀ᵐ z ∂μ, ∀ q : (ℂ × V) × (ℂ × V) × (ℂ × V),
      A z q = (q.2.1.1 + scalarStripComplexStructure q.2.2.1, D z (q.1.2, q.2.1.2, q.2.2.2)))
    (hD : Surjective (stripJetOperator δ Q 4 D)) :
    Surjective (stripJetOperator δ (stripBinaryPlanes (incomingPlanarSlopePlanes m) Q) 4 A) := by
  apply stripBinaryJetOperator_surjective δ (incomingPlanarSlopePlanes m) Q 4 A
    scalarStripPrincipalSymbol D _ _ hD
  · filter_upwards [hs, scalarStripPrincipalSymbol_ae] with z hA hB
    intro q
    rw [hA, hB]
  · rw [← stripConstantPrincipal_scalar_eq_jetOperator]
    exact (isInvertible_incomingPlanarSlope_of_weight_lt hm hδ hδm).surjective

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.sameFibreSymbol_surjective_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.sameFibreSymbol_surjective_of_compact
