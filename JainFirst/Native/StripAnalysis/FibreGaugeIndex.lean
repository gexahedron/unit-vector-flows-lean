module

public import JainFirst.Native.StripAnalysis.FibrePartition
public import JainFirst.Native.StripAnalysis.FibreDefect
public import TauCeti.Analysis.Fredholm.CompactPerturbation
import all JainFirst.Native.StripAnalysis.FibrePartition

/-!
# Actual weighted gauge equivalences and the Fredholm index

Pointwise inverse smooth bounded fibre fields induce inverse maps on the
literal completed strip source and target. The explicit product-rule defect
then gives index invariance whenever it decays at both ends.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "Coefficient" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

namespace StripFibreMap

variable {P Q : Bool → ℝ → Submodule ℝ V}
  (A : StripFibreMap P Q) (B : StripFibreMap Q P)
  (hBA : ∀ᵐ z ∂μStrip, ∀ v, B.toFun z (A.toFun z v) = v)
  (hAB : ∀ᵐ z ∂μStrip, ∀ v, A.toFun z (B.toFun z v) = v)

include hBA in
/-- Pointwise inverses give actual inverse maps on the equation target. -/
theorem targetMap_leftInverse (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LeftInverse (B.targetMap p) (A.targetMap p) := by
  have h := stripFibrePartition_target (ι := Unit) (fun _ ↦ A) (fun _ ↦ B) p (by
    filter_upwards [hBA] with z hz
    intro v
    simpa only [Finset.univ_unique, Finset.sum_singleton] using hz v)
  have hc : (B.targetMap p).comp (A.targetMap p) = ContinuousLinearMap.id ℝ _ := by
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h
  exact fun x ↦ DFunLike.congr_fun hc x

/-- The actual target equivalence is multiplication by the original field. -/
@[expose] def targetEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := V) p ≃L[ℝ] StripLp (E := V) p :=
  ContinuousLinearEquiv.equivOfInverse (A.targetMap p) (B.targetMap p)
    (A.targetMap_leftInverse B hBA p) (B.targetMap_leftInverse A hAB p)

variable [CompleteSpace V]

include hBA in
/-- The weak value reader is injective, so the pointwise inverse identity
recovers every slot of the completed raw first jet. -/
theorem sourceMap_leftInverse (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LeftInverse (B.sourceMap δ p) (A.sourceMap δ p) := by
  have h := stripFibrePartition_source (ι := Unit) (fun _ ↦ A) (fun _ ↦ B) p δ hδ (by
    filter_upwards [hBA] with z hz
    intro v
    simpa only [Finset.univ_unique, Finset.sum_singleton] using hz v)
  have hc : (B.sourceMap δ p).comp (A.sourceMap δ p) = ContinuousLinearMap.id ℝ _ := by
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h
  exact fun x ↦ DFunLike.congr_fun hc x

/-- The actual source equivalence retains the growing weight and transports
the precise moving trace planes, including both derivative slots. -/
@[expose] def sourceEquiv (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ P p ≃L[ℝ] StripW1p δ Q p :=
  ContinuousLinearEquiv.equivOfInverse (A.sourceMap δ p) (B.sourceMap δ p)
    (A.sourceMap_leftInverse B hBA δ hδ p) (B.sourceMap_leftInverse A hAB δ hδ p)

end StripFibreMap

variable [FiniteDimensional ℝ V]

/-- An actual smooth bounded gauge with a decaying CR defect preserves the
integer Fredholm index between the literal weighted moving-plane domains. -/
theorem fredholm_index_stripJetOperator_of_fibreGauge
    (δ : ℝ) (hδ : 0 ≤ δ) (P Q : Bool → ℝ → Submodule ℝ V)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (A : StripFibreMap P Q) (B : StripFibreMap Q P)
    (hBA : ∀ᵐ z ∂μStrip, ∀ v, B.toFun z (A.toFun z v) = v)
    (hAB : ∀ᵐ z ∂μStrip, ∀ v, A.toFun z (B.toFun z v) = v)
    (J J' S S' : Point → Endomorphism) (M M' : Lp Coefficient ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hM' : ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M' z q = q.2.1 + J' z q.2.2 + S' z q.1)
    (hJ : ∀ᵐ z ∂μStrip, ∀ v, J' z (A.toFun z v) = A.toFun z (J z v))
    (hC : MemLp (stripFibreCRCorrection A.toFun J' S S') ∞ μStrip)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ)
    (hdecay : ∀ᵐ z ∂μStrip, ‖stripFibreCRCorrection A.toFun J' S S' z‖ ≤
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
  have hcompact := isCompactOperator_stripJetOperator_fibreField_defect_of_exp_decay
    δ hδ P Q hp A.toFun A.smooth A.jetBound A.valueBound A.mapsPlanes
    J J' S S' M M' hM hM' hJ hC hK hκ hdecay
  change IsCompactOperator (U - T : StripW1p δ P (p : ℝ≥0∞) →L[ℝ]
    StripLp (E := V) (p : ℝ≥0∞)) at hcompact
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
      simpa only [T, D, ContinuousLinearMap.index_def] using t.isFredholm.index_comp hFred
    rw [t.index_eq_zero, zero_add] at h
    exact h
  exact ⟨hD', hLeft.symm.trans (hindex.trans hRight)⟩

end JainFirst.Native.StripAnalysis
