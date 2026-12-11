module

public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy

/-!
# Fredholm index under an exact bounded change of strip frame

Actual inverse fibre maps transport the original weighted completed source
and the equation target.  If the full first-jet identity intertwines the
operators exactly, ordinary composition with these two equivalences gives
Fredholmness and equality of indices.  No decay estimate for a compact
operator defect is needed.

The geometric construction of the fibre maps and their exact first-jet
identity remain inputs to this general transfer theorem.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Point" => (ℝ × ℝ)
local notation "Coefficient" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

/-- Exact completed conjugacy preserves Fredholmness and the integer index
at the original weight and the two literal trace-plane fields. -/
theorem fredholm_index_stripJetOperator_of_exact_fibreGauge
    (δ : ℝ) (hδ : 0 ≤ δ) (P Q : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : StripFibreMap P Q) (B : StripFibreMap Q P)
    (hBA : ∀ᵐ z ∂μStrip, ∀ v, B.toFun z (A.toFun z v) = v)
    (hAB : ∀ᵐ z ∂μStrip, ∀ v, A.toFun z (B.toFun z v) = v)
    (M M' : Lp Coefficient ∞ μStrip)
    (h : ∀ᵐ z ∂μStrip, ∀ v : V × V × V,
      M' z (stripFibreJetField A.toFun z v) = A.toFun z (M z v))
    (hFred : (stripJetOperator δ P p M).IsFredholm) :
    (stripJetOperator δ Q p M').IsFredholm ∧
      (stripJetOperator δ Q p M').index = (stripJetOperator δ P p M).index := by
  let : CompleteSpace (StripW1p δ P p) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ Q p) := Submodule.topologicalClosure.completeSpace _
  let e := A.sourceEquiv B hBA hAB δ hδ p
  let t := A.targetEquiv B hBA hAB p
  let D := stripJetOperator δ P p M
  let D' := stripJetOperator δ Q p M'
  let T := t.toContinuousLinearMap.comp D
  let U := D'.comp e.toContinuousLinearMap
  have hUT : U = T := by
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun
      (stripJetOperator_intertwines_fibreMap δ P Q p A M M' h) x
  have hT : T.IsFredholm := t.isFredholm.comp hFred
  have hU : U.IsFredholm := hUT.symm ▸ hT
  have hD' : D'.IsFredholm := ContinuousLinearMap.isFredholm_comp_equiv.mp hU
  have hindex : U.index = T.index :=
    congrArg (fun L : StripW1p δ P p →L[ℝ] StripLp (E := V) p ↦ L.index) hUT
  have hLeft : U.index = D'.index := by
    have hLeft' : U.index = D'.index + e.toContinuousLinearMap.index := by
      simpa only [U, ContinuousLinearMap.index_def] using hD'.index_comp e.isFredholm
    rw [e.index_eq_zero, add_zero] at hLeft'
    exact hLeft'
  have hRight : T.index = D.index := by
    have hRight' : T.index = t.toContinuousLinearMap.index + D.index := by
      simpa only [T, D, ContinuousLinearMap.index_def] using t.isFredholm.index_comp hFred
    rw [t.index_eq_zero, zero_add] at hRight'
    exact hRight'
  exact ⟨hD', hLeft.symm.trans (hindex.trans hRight)⟩

end JainFirst.Native.StripAnalysis
