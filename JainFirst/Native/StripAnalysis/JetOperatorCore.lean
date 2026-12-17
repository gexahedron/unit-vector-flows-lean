module

public import JainFirst.NativeInterface.V2.StripSpaces
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# The literal strip operator with a bounded jet coefficient
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

section JetOperator

variable (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A bounded coefficient acts on the literal two-ended raw V2 jet completion. -/
def stripJetOperator
    (M : Lp (V × V × V →L[ℝ]
      V) ∞ (volume.restrict Floer.openStrip)) :
    StripW1p δ planes p →L[ℝ] StripLp (E := V) p :=
  (Lp.operatorMultiplication p M).comp (StripW1p δ planes p).subtypeL

/-- The completed operator is the displayed coefficient on the actual raw jet. -/
theorem stripJetOperator_ae
    (M : Lp (V × V × V →L[ℝ]
      V) ∞ (volume.restrict Floer.openStrip))
    (v : StripW1p δ planes p) :
    stripJetOperator δ planes p M v =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ M z (v.val z) :=
  Lp.operatorMultiplication_ae M v.val

/-- The essential coefficient bound controls the actual completed operator norm. -/
theorem norm_stripJetOperator_le
    (M : Lp (V × V × V →L[ℝ]
      V) ∞ (volume.restrict Floer.openStrip)) :
    ‖stripJetOperator δ planes p M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro v
  exact Lp.norm_operatorMultiplication_apply_le M v.val

end JetOperator

end JainFirst.Native.StripAnalysis
