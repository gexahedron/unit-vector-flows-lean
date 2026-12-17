module

public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import JainFirst.Native.StripAnalysis.JetOperatorCore
import all JainFirst.Native.BlockF2FibreTransport

/-!
# Genuine time-end weights are independent of the constant fibre frame

The same real linear equivalence transports each of the three exact
completed jet slots and the equation target, while carrying the two
literal boundary planes. The resulting conjugacy preserves invertibility
at the same weight for the full nonautonomous symbol.
-/

@[expose] public noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Pairwise

open NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripFibreTransport stripFibreTransport_ae stripFibreTargetTransport)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" V:max => (V × V × V)
local notation "Symbol" V:max => (Jet V →L[ℝ] V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The bounded symbol map before passing to the essential norm. -/
def cobordismFixedBoundary_endWeightSymbolTransportL (e : V ≃L[ℝ] W) :
    Symbol V →L[ℝ] Symbol W :=
  let ej := e.prodCongr (e.prodCongr e)
  (ContinuousLinearMap.compL ℝ (Jet W) V W e.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (Jet W) (Jet V) V).flip ej.symm.toContinuousLinearMap)

/-- Transport the exact essential bounded zero-, longitudinal and
angular coefficient slots by the constant tangent frame. -/
def cobordismFixedBoundary_endWeightSymbolTransport (e : V ≃L[ℝ] W)
    (M : Lp (Symbol V) ∞ ν) : Lp (Symbol W) ∞ ν :=
  (cobordismFixedBoundary_endWeightSymbolTransportL e).compLpL ∞ ν M

/-- All raw slots of the conjugated symbol agree with direct application
of the same change of physical fibre coordinates. -/
theorem cobordismFixedBoundary_endWeightSymbolTransport_ae (e : V ≃L[ℝ] W)
    (M : Lp (Symbol V) ∞ ν) :
    ∀ᵐ z ∂ν, ∀ v : Jet V,
      cobordismFixedBoundary_endWeightSymbolTransport e M z (e v.1, e v.2.1, e v.2.2) = e (M z v) := by
  filter_upwards [(cobordismFixedBoundary_endWeightSymbolTransportL e).coeFn_compLpL M] with z hz
  intro v
  let ej := e.prodCongr (e.prodCongr e)
  unfold cobordismFixedBoundary_endWeightSymbolTransport
  rw [hz]
  change e (M z (ej.symm (e v.1, e v.2.1, e v.2.2))) = _
  rw [show (e v.1, e v.2.1, e v.2.2) = ej v from rfl, ej.symm_apply_apply]

/-- At each weight the completed operator on the physically transported
planes is exactly conjugate; in particular, its allowable weight interval
is independent of the chosen constant tangent frame. -/
theorem cobordismFixedBoundary_endWeightTransport_isInvertible (e : V ≃L[ℝ] W)
    (P : Bool → ℝ → Submodule ℝ V) (M : Lp (Symbol V) ∞ ν) (δ : ℝ) :
    let Q := fun b s ↦ (P b s).map e.toLinearMap
    (stripJetOperator δ Q 4 (cobordismFixedBoundary_endWeightSymbolTransport e M)).IsInvertible ↔
      (stripJetOperator δ P 4 M).IsInvertible := by
  let Q := fun b s ↦ (P b s).map e.toLinearMap
  let N := cobordismFixedBoundary_endWeightSymbolTransport e M
  have he (b : Bool) (s : ℝ) : MapsTo e (P b s) (Q b s) := fun v hv ↦ ⟨v, hv, rfl⟩
  have hInv (b : Bool) (s : ℝ) : MapsTo e.symm (Q b s) (P b s) := by
    rintro _ ⟨v, hv, rfl⟩
    change e.symm (e v) ∈ P b s
    rwa [e.symm_apply_apply]
  let g := stripFibreTransport e δ P Q he hInv 4
  let f := stripFibreTargetTransport e 4
  let D := stripJetOperator δ P 4 M
  let D' := stripJetOperator δ Q 4 N
  have hEq : D'.comp g.toContinuousLinearMap = f.toContinuousLinearMap.comp D := by
    ext1 x
    let y := g x
    apply Lp.ext
    filter_upwards [stripJetOperator_ae δ Q 4 N y, stripJetOperator_ae δ P 4 M x,
      stripFibreTransport_ae e δ P Q he hInv 4 x,
      e.toContinuousLinearMap.coeFn_compLpL (D x),
      cobordismFixedBoundary_endWeightSymbolTransport_ae e M] with z h₁ h₂ hy hf hz
    change D' y z = (e.toContinuousLinearMap.compLpL 4 ν (D x)) z
    change y.val z = _ at hy
    change D' y z = _ at h₁
    change D x z = _ at h₂
    rw [h₁, hf, h₂, hy]
    exact hz (x.val z)
  have h := congrArg ContinuousLinearMap.IsInvertible hEq
  rw [ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv] at h
  exact Iff.of_eq h

end JainFirst.Pairwise
