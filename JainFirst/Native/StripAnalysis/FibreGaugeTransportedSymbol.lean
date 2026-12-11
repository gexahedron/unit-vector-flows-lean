module

public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all JainFirst.Native.StripAnalysis.FibrePartition

/-!
# The bounded coefficient in a prescribed frame

The same bounded value map and full product-rule jet map construct the
transported coefficient in L-infinity. Its completed operator is exactly
the original operator between those two maps. A geometric reverse-jet
identity identifies this coefficient with the target raw jet, without
assuming a new target coefficient bound.

The geometric raw-jet identities are explicit here. Their application to
a prescribed transport requires the original physical derivations; this
generic algebra alone is not a gluing or regularity theorem.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreFieldTransport_ae)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Coefficient" => (Jet →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

namespace StripFibreMap

variable {P Q : Bool → ℝ → Submodule ℝ V}
  (A : StripFibreMap P Q) (B : StripFibreMap Q P)

/-- The literal coefficient A · M · J(B), using the complete first jet
of the reverse frame and the original bounded coefficient M. -/
def transportedSymbol (M : Lp Coefficient ∞ μStrip) : Lp Coefficient ∞ μStrip :=
  (ContinuousLinearMap.compL ℝ Jet V V).holderL μStrip ∞ ∞ ∞
    (A.valueBound.toLp A.toFun)
    ((ContinuousLinearMap.compL ℝ Jet Jet V).holderL μStrip ∞ ∞ ∞ M
      (B.jetBound.toLp (stripFibreJetField B.toFun)))

/-- The constructed L-infinity symbol has the exact raw product-rule
formula, not only an equality on the smooth core. -/
theorem transportedSymbol_ae (M : Lp Coefficient ∞ μStrip) :
    A.transportedSymbol B M =ᵐ[μStrip] fun z ↦
      (A.toFun z).comp ((M z).comp (stripFibreJetField B.toFun z)) := by
  let K : Lp Coefficient ∞ μStrip :=
    (ContinuousLinearMap.compL ℝ Jet Jet V).holderL μStrip ∞ ∞ ∞ M
      (B.jetBound.toLp (stripFibreJetField B.toFun))
  have hK : K =ᵐ[μStrip] fun z ↦
      (M z).comp ((B.jetBound.toLp (stripFibreJetField B.toFun)) z) := by
    simpa only [K, ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.compL_apply] using
      (ContinuousLinearMap.compL ℝ Jet Jet V).coeFn_holder (r := ∞) M
        (B.jetBound.toLp (stripFibreJetField B.toFun))
  have hN : A.transportedSymbol B M =ᵐ[μStrip] fun z ↦
      ((A.valueBound.toLp A.toFun) z).comp (K z) := by
    simpa only [transportedSymbol, K, ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.compL_apply] using
      (ContinuousLinearMap.compL ℝ Jet V V).coeFn_holder (r := ∞)
        (A.valueBound.toLp A.toFun) K
  filter_upwards [hN, hK, A.valueBound.coeFn_toLp,
    B.jetBound.coeFn_toLp] with z hNz hKz hAz hBz
  rw [hNz, hKz, hAz, hBz]

/-- A reverse geometric raw-jet identity and the actual value inverse
identify the bounded constructed symbol with the target geometric jet.
The target's essential bound is supplied by construction, not assumed. -/
theorem transportedSymbol_eq_geometricJet
    (M : Lp Coefficient ∞ μStrip) (J K : Point → Jet → V)
    (hM : ∀ᵐ z ∂μStrip, ∀ j : Jet, M z j = J z j)
    (hReverse : ∀ᵐ z ∂μStrip, ∀ j : Jet,
      J z (stripFibreJetField B.toFun z j) = B.toFun z (K z j))
    (hAB : ∀ᵐ z ∂μStrip, ∀ v : V, A.toFun z (B.toFun z v) = v) :
    ∀ᵐ z ∂μStrip, ∀ j : Jet, A.transportedSymbol B M z j = K z j := by
  filter_upwards [A.transportedSymbol_ae B M, hM, hReverse, hAB] with z hN hm hR hI j
  simp only [hN, ContinuousLinearMap.comp_apply, hm, hR, hI]

end StripFibreMap

/-- Exact factorization on the original completed raw-jet spaces.
No inverse assumption is needed for this algebraic identity. -/
theorem stripJetOperator_transportedSymbol
    (δ : ℝ) (P Q : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : StripFibreMap P Q) (B : StripFibreMap Q P)
    (M : Lp Coefficient ∞ μStrip) :
    stripJetOperator δ Q p (A.transportedSymbol B M) =
      (A.targetMap p).comp
        ((stripJetOperator δ P p M).comp (B.sourceMap δ p)) := by
  ext1 x
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ Q p (A.transportedSymbol B M) x,
    stripJetOperator_ae δ P p M (B.sourceMap δ p x),
    stripFibreFieldTransport_ae B.toFun B.smooth B.jetBound
      δ Q P B.mapsPlanes p x,
    A.targetMap_ae p (stripJetOperator δ P p M (B.sourceMap δ p x)),
    A.transportedSymbol_ae B M] with z hN hM hB hA hSymbol
  change (B.sourceMap δ p x).val z =
    stripFibreJetField B.toFun z (x.val z) at hB
  change stripJetOperator δ Q p (A.transportedSymbol B M) x z =
    A.targetMap p (stripJetOperator δ P p M (B.sourceMap δ p x)) z
  rw [hN, hA, hM, hB]
  simpa only [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun hSymbol (x.val z)

end JainFirst.Native.StripAnalysis
