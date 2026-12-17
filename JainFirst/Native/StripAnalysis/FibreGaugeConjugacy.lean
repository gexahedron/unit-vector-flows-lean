module

public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Native.StripAnalysis.FibrePartition

/-!
# Exact completed conjugacy from the geometric first-jet identity

This is the surjectivity bridge for two coordinate descriptions of the
same actual linearized equation. It retains all three weighted raw-jet
slots and the exact moving trace planes.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreFieldTransport_ae)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Coefficient" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

/-- A pointwise product-rule identity gives exact equality of the actual
completed operators, not only agreement on the classical smooth core. -/
theorem stripJetOperator_intertwines_fibreMap
    (δ : ℝ) (P Q : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : StripFibreMap P Q)
    (M M' : Lp Coefficient ∞ μStrip)
    (h : ∀ᵐ z ∂μStrip, ∀ v : V × V × V,
      M' z (stripFibreJetField A.toFun z v) = A.toFun z (M z v)) :
    (stripJetOperator δ Q p M').comp (A.sourceMap δ p) =
      (A.targetMap p).comp (stripJetOperator δ P p M) := by
  ext1 x
  let y := A.sourceMap δ p x
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ Q p M' y,
    stripJetOperator_ae δ P p M x,
    stripFibreFieldTransport_ae A.toFun A.smooth A.jetBound δ P Q A.mapsPlanes p x,
    A.targetMap_ae p (stripJetOperator δ P p M x), h] with z hy hx hA ht hz
  change stripJetOperator δ Q p M' y z = A.targetMap p (stripJetOperator δ P p M x) z
  change y.val z = stripFibreJetField A.toFun z (x.val z) at hA
  rw [hy, hA, ht, hx]
  exact hz _

variable [CompleteSpace V]

/-- Surjectivity transfers through an actual invertible smooth bounded
change of the solution frame when its full first-jet formula intertwines
the two geometric differential operators. -/
theorem surjective_stripJetOperator_iff_of_fibreGauge
    (δ : ℝ) (hδ : 0 ≤ δ) (P Q : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : StripFibreMap P Q) (B : StripFibreMap Q P)
    (hBA : ∀ᵐ z ∂μStrip, ∀ v, B.toFun z (A.toFun z v) = v)
    (hAB : ∀ᵐ z ∂μStrip, ∀ v, A.toFun z (B.toFun z v) = v)
    (M M' : Lp Coefficient ∞ μStrip)
    (h : ∀ᵐ z ∂μStrip, ∀ v : V × V × V,
      M' z (stripFibreJetField A.toFun z v) = A.toFun z (M z v)) :
    Surjective (stripJetOperator δ Q p M') ↔ Surjective (stripJetOperator δ P p M) := by
  let e := A.sourceEquiv B hBA hAB δ hδ p
  let t := A.targetEquiv B hBA hAB p
  let D := stripJetOperator δ P p M
  let D' := stripJetOperator δ Q p M'
  have hc := stripJetOperator_intertwines_fibreMap δ P Q p A M M' h
  have heq (x : StripW1p δ P p) : D' (e x) = t (D x) :=
    DFunLike.congr_fun hc x
  constructor
  · intro hD' y
    obtain ⟨x, hx⟩ := hD' (t y)
    obtain ⟨v, rfl⟩ := e.surjective x
    exact ⟨v, t.injective ((heq v).symm.trans hx)⟩
  · intro hD y
    obtain ⟨z, rfl⟩ := t.surjective y
    obtain ⟨x, hx⟩ := hD z
    exact ⟨e x, (heq x).trans (congrArg t hx)⟩

end JainFirst.Native.StripAnalysis
