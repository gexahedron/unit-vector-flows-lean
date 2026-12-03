module

public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Native.StripAnalysis.FibrePartition

/-!
# Weighted CR gauges between two different finite-dimensional model fibres

The original product tangent model and the Euclidean complex model need
not be definitionally the same normed space. These maps retain the literal
weighted moving-plane completion on each side.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreFieldTransport stripFibreFieldTransport_ae
  stripFibreJetField stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
abbrev TypedPlanes (X : Type) [AddCommGroup X] [Module ℝ X] := Bool → ℝ → Submodule ℝ X
abbrev TypedField (X Y : Type) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] := Point → X →L[ℝ] Y
abbrev TypedCoeff (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  (X × X × X) →L[ℝ] X

/-- A bounded fibre map between different model types that carries the exact
native trace conditions into their Euclidean images. -/
structure StripTypedFibreMap (P : TypedPlanes V) (Q : TypedPlanes W) where
  /-- The actual field. -/
  toFun : TypedField V W
  /-- The actual closed-strip regularity. -/
  smooth : ContDiffOn ℝ ∞ toFun Floer.closedStrip
  /-- The actual product-rule first-jet multiplier. -/
  jetBound : MemLp (stripFibreJetField toFun) ∞ μ
  /-- The actual value multiplier. -/
  valueBound : MemLp toFun ∞ μ
  /-- Exact transport of the two trace planes. -/
  mapsPlanes : ∀ s, MapsTo (toFun (s, 0)) (P false s) (Q false s) ∧
    MapsTo (toFun (s, 1)) (P true s) (Q true s)

namespace StripTypedFibreMap

variable {P : TypedPlanes V} {Q : TypedPlanes W} (A : StripTypedFibreMap P Q)

/-- Carry the full raw first jet to the target strip space. -/
def sourceMap (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ P p →L[ℝ] StripW1p δ Q p :=
  stripFibreFieldTransport A.toFun A.smooth A.jetBound δ P Q A.mapsPlanes p

/-- Carry the equation value to the target fibre. -/
def targetMap (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := V) p →L[ℝ] StripLp (E := W) p :=
  Lp.operatorMultiplication p (A.valueBound.toLp A.toFun)

theorem targetMap_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripLp (E := V) p) :
    A.targetMap p x =ᵐ[μ] fun z ↦ A.toFun z (x z) := by
  filter_upwards [Lp.operatorMultiplication_ae (A.valueBound.toLp A.toFun) x,
    A.valueBound.coeFn_toLp] with z hx hA
  change A.targetMap p x z = _ at hx
  rw [hx, hA]

theorem sourceMap_value_ae (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    stripGrowingValueL δ Q p (A.sourceMap δ p x) =ᵐ[μ]
      fun z ↦ A.toFun z (stripGrowingValueL δ P p x z) := by
  let y := A.sourceMap δ p x
  filter_upwards [stripGrowingValueL_ae δ Q p y, stripGrowingValueL_ae δ P p x,
    stripFibreFieldTransport_ae A.toFun A.smooth A.jetBound δ P Q A.mapsPlanes p x]
    with z hy hx hA
  change y.val z = _ at hA
  rw [hy, hx, hA, stripFibreJetField_apply]

variable (B : StripTypedFibreMap Q P)
  (hBA : ∀ᵐ z ∂μ, ∀ v, B.toFun z (A.toFun z v) = v)
  (hAB : ∀ᵐ z ∂μ, ∀ w, A.toFun z (B.toFun z w) = w)

include hBA in
theorem targetMap_leftInverse (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LeftInverse (B.targetMap p) (A.targetMap p) := by
  intro x
  apply Lp.ext
  filter_upwards [B.targetMap_ae p (A.targetMap p x), A.targetMap_ae p x, hBA]
    with z hb ha h
  rw [hb, ha]
  exact h _

/-- Inverse typed gauges give the actual equation-space equivalence. -/
def targetEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := V) p ≃L[ℝ] StripLp (E := W) p :=
  ContinuousLinearEquiv.equivOfInverse (A.targetMap p) (B.targetMap p)
    (A.targetMap_leftInverse B hBA p) (B.targetMap_leftInverse A hAB p)

variable [CompleteSpace V] [CompleteSpace W]

omit [CompleteSpace W] in
include hBA in
theorem sourceMap_leftInverse (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LeftInverse (B.sourceMap δ p) (A.sourceMap δ p) := by
  intro x
  apply stripGrowingValueL_injective δ hδ P p
  apply Lp.ext
  filter_upwards [B.sourceMap_value_ae δ p (A.sourceMap δ p x),
    A.sourceMap_value_ae δ p x, hBA] with z hb ha h
  rw [hb, ha]
  exact h _

/-- Inverse typed gauges give the actual weighted source equivalence. -/
def sourceEquiv (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ P p ≃L[ℝ] StripW1p δ Q p :=
  ContinuousLinearEquiv.equivOfInverse (A.sourceMap δ p) (B.sourceMap δ p)
    (A.sourceMap_leftInverse B hBA δ hδ p) (B.sourceMap_leftInverse A hAB δ hδ p)

end StripTypedFibreMap

/-- The typed product-rule correction on the strip values, without modifying
either weighted principal operator or the boundary condition. -/
@[expose] def stripTypedFibreCRCorrection (A : TypedField V W) (J' : TypedField W W)
    (S : TypedField V V) (S' : TypedField W W) (z : Point) : V →L[ℝ] W :=
  (S' z).comp (A z) - (A z).comp (S z) +
    fderiv ℝ A z (1, 0) + (J' z).comp (fderiv ℝ A z (0, 1))

/-- The typed fibre map cancels both raw first-derivative slots exactly.
The operator difference is the multiplication by the displayed correction. -/
theorem stripJetOperator_typedFibreField_defect
    (δ : ℝ) (P : TypedPlanes V) (Q : TypedPlanes W) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : StripTypedFibreMap P Q)
    (J : TypedField V V) (J' : TypedField W W) (S : TypedField V V) (S' : TypedField W W)
    (M : Lp (TypedCoeff V) ∞ μ) (M' : Lp (TypedCoeff W) ∞ μ)
    (hM : ∀ᵐ z ∂μ, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hM' : ∀ᵐ z ∂μ, ∀ q : W × W × W, M' z q = q.2.1 + J' z q.2.2 + S' z q.1)
    (hJ : ∀ᵐ z ∂μ, ∀ v, J' z (A.toFun z v) = A.toFun z (J z v))
    (hC : MemLp (stripTypedFibreCRCorrection A.toFun J' S S') ∞ μ) :
    (stripJetOperator δ Q p M').comp (A.sourceMap δ p) -
      (A.targetMap p).comp (stripJetOperator δ P p M) =
        (Lp.operatorMultiplication p (hC.toLp _)).comp (stripGrowingValueL δ P p) := by
  ext1 x
  apply Lp.ext
  let y := A.sourceMap δ p x
  let D := stripJetOperator δ P p M
  let D' := stripJetOperator δ Q p M'
  let T := A.targetMap p
  let C := hC.toLp (stripTypedFibreCRCorrection A.toFun J' S S')
  let v := stripGrowingValueL δ P p x
  change D' y - T (D x) =ᵐ[μ] Lp.operatorMultiplication p C v
  filter_upwards [Lp.coeFn_sub (D' y) (T (D x)), stripJetOperator_ae δ Q p M' y,
    stripJetOperator_ae δ P p M x, hM, hM', hJ, A.targetMap_ae p (D x),
    stripFibreFieldTransport_ae A.toFun A.smooth A.jetBound δ P Q A.mapsPlanes p x,
    Lp.operatorMultiplication_ae C v, hC.coeFn_toLp,
    stripGrowingValueL_ae δ P p x] with z hsub hd' hd hm hm' hj ht hy hc hc' hv
  change D' y z = _ at hd'
  change D x z = _ at hd
  change T (D x) z = _ at ht
  change y.val z = _ at hy
  change C z = _ at hc'
  change v z = _ at hv
  rw [hsub, Pi.sub_apply, hd', ht, hd, hm', hm, hy, hc, hc', hv]
  simp only [stripFibreJetField_apply, map_add, stripTypedFibreCRCorrection,
    add_apply, sub_apply, ContinuousLinearMap.comp_apply, hj]
  abel

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The Fredholm index transports between the genuinely different original
and Euclidean models when the explicit correction is exponentially decaying. -/
theorem fredholm_index_stripJetOperator_of_typedFibreGauge
    (δ : ℝ) (hδ : 0 ≤ δ) (P : TypedPlanes V) (Q : TypedPlanes W)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (A : StripTypedFibreMap P Q) (B : StripTypedFibreMap Q P)
    (hBA : ∀ᵐ z ∂μ, ∀ v, B.toFun z (A.toFun z v) = v)
    (hAB : ∀ᵐ z ∂μ, ∀ w, A.toFun z (B.toFun z w) = w)
    (J : TypedField V V) (J' : TypedField W W) (S : TypedField V V) (S' : TypedField W W)
    (M : Lp (TypedCoeff V) ∞ μ) (M' : Lp (TypedCoeff W) ∞ μ)
    (hM : ∀ᵐ z ∂μ, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hM' : ∀ᵐ z ∂μ, ∀ q : W × W × W, M' z q = q.2.1 + J' z q.2.2 + S' z q.1)
    (hJ : ∀ᵐ z ∂μ, ∀ v, J' z (A.toFun z v) = A.toFun z (J z v))
    (hC : MemLp (stripTypedFibreCRCorrection A.toFun J' S S') ∞ μ)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ)
    (hdecay : ∀ᵐ z ∂μ, ‖stripTypedFibreCRCorrection A.toFun J' S S' z‖ ≤
      K * Real.exp (-κ * |z.1|))
    (hFred : (stripJetOperator δ P p M).IsFredholm) :
    (stripJetOperator δ Q p M').IsFredholm ∧
      (stripJetOperator δ Q p M').index = (stripJetOperator δ P p M).index := by
  let : CompleteSpace (StripW1p δ P (p : ℝ≥0∞)) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ Q (p : ℝ≥0∞)) := Submodule.topologicalClosure.completeSpace _
  let e := A.sourceEquiv B hBA hAB δ hδ p
  let t := A.targetEquiv B hBA hAB p
  let D := stripJetOperator δ P p M
  let D' := stripJetOperator δ Q p M'
  let T := t.toContinuousLinearMap.comp D
  let U := D'.comp e.toContinuousLinearMap
  have hcompact : IsCompactOperator (U - T :
      StripW1p δ P (p : ℝ≥0∞) →L[ℝ] StripLp (E := W) (p : ℝ≥0∞)) := by
    change IsCompactOperator ((stripJetOperator δ Q p M').comp (A.sourceMap δ p) -
      (A.targetMap p).comp (stripJetOperator δ P p M))
    rw [stripJetOperator_typedFibreField_defect δ P Q p A J J' S S' M M' hM hM' hJ hC]
    apply isCompactOperator_stripGrowingValue_mul_of_exp_decay δ hδ P hp _ hK hκ
    filter_upwards [hC.coeFn_toLp, hdecay] with z hz h
    rw [hz]
    exact h
  have hT : T.IsFredholm := t.isFredholm.comp hFred
  have hsum : T + (U - T) = U := by abel
  have hU : U.IsFredholm := by
    rw [← hsum]
    exact hT.add_of_isCompactOperator hcompact
  have hindex : U.index = T.index := by
    rw [← hsum]
    exact ContinuousLinearMap.index_add_of_isCompactOperator hT hcompact
  have hD' : D'.IsFredholm := ContinuousLinearMap.isFredholm_comp_equiv.mp hU
  have hLeft : U.index = D'.index := by
    have h : U.index = D'.index + e.toContinuousLinearMap.index := by
      simpa only [U, ContinuousLinearMap.index_def] using hD'.index_comp e.isFredholm
    rw [e.index_eq_zero, add_zero] at h
    exact h
  have hRight : T.index = D.index := by
    have h : T.index = t.toContinuousLinearMap.index + D.index := by
      simpa only [T, ContinuousLinearMap.index_def] using t.isFredholm.index_comp hFred
    rw [t.index_eq_zero, zero_add] at h
    exact h
  exact ⟨hD', hLeft.symm.trans (hindex.trans hRight)⟩

end JainFirst.Native.StripAnalysis
