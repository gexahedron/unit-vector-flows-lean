module

public import JainFirst.Native.StripAnalysis.StripJetPotentialCore
public import TauCeti.Analysis.Fredholm.CompactPerturbation

/-! Compact value-slot changes preserve the integer index on the actual
completed weighted strip domain. -/

public noncomputable section

open Filter MeasureTheory TauCeti
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- Unlike the principal symbol, a zeroth-order difference can be removed
when its action on the weighted value component is compact. This does not
require either individual potential to converge to zero. -/
theorem fredholm_index_stripJetOperator_of_compact_potential_difference
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M N : Lp (V × V × V →L[ℝ] V) ∞ μ) (S : Lp (V →L[ℝ] V) ∞ μ)
    (hcoeff : ∀ᵐ z ∂μ, ∀ q : V × V × V, M z q = N z q + S z q.1)
    (hcomp : IsCompactOperator ((Lp.operatorMultiplication p S).comp
      (((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ).comp
        (StripW1p δ P p).subtypeL)))
    (hFred : (stripJetOperator δ P p N).IsFredholm) :
    (stripJetOperator δ P p M).IsFredholm ∧
      (stripJetOperator δ P p M).index = (stripJetOperator δ P p N).index := by
  let : CompleteSpace (StripW1p δ P p) := Submodule.topologicalClosure.completeSpace _
  rw [stripJetOperator_eq_add_weightedValue δ P p M N S hcoeff]
  exact ⟨hFred.add_of_isCompactOperator hcomp,
    ContinuousLinearMap.index_add_of_isCompactOperator hFred hcomp⟩

end JainFirst.Native.StripAnalysis
