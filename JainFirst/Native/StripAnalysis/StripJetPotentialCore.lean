module

public import JainFirst.Native.StripAnalysis.JetOperatorCore

/-! A zeroth-order difference on the weighted value slot of the actual
completed strip operator. No regularity or Fredholm assumption is needed. -/

public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- A difference on the weighted value slot gives exactly the corresponding
multiplication operator on the actual completed strip domain. -/
theorem stripJetOperator_eq_add_weightedValue
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M N : Lp (V × V × V →L[ℝ] V) ∞ μ) (S : Lp (V →L[ℝ] V) ∞ μ)
    (hcoeff : ∀ᵐ z ∂μ, ∀ q : V × V × V, M z q = N z q + S z q.1) :
    stripJetOperator δ P p M = stripJetOperator δ P p N +
      (Lp.operatorMultiplication p S).comp
        (((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ).comp
          (StripW1p δ P p).subtypeL) := by
  ext1 v
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  apply Lp.ext
  let w := (ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ v.val
  let r := Lp.operatorMultiplication p S w
  change stripJetOperator δ P p M v =ᵐ[μ] (stripJetOperator δ P p N v + r : StripLp p)
  have hw : w =ᵐ[μ] fun z ↦ (v.val z).1 :=
    (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL v.val
  filter_upwards [stripJetOperator_ae δ P p M v, stripJetOperator_ae δ P p N v,
    Lp.operatorMultiplication_ae S w, hw,
    Lp.coeFn_add (stripJetOperator δ P p N v) r, hcoeff] with z hM hN hS hv hadd hc
  change stripJetOperator δ P p M v z = M z (v.val z) at hM
  change stripJetOperator δ P p N v z = N z (v.val z) at hN
  change r z = S z (w z) at hS
  change w z = (v.val z).1 at hv
  rw [hadd, Pi.add_apply, hM, hN, hS, hv, hc]

end JainFirst.Native.StripAnalysis
