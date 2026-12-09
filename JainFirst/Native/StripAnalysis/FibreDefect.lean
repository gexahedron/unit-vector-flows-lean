module

public import JainFirst.Native.BlockF2FibreFieldTransport
public import JainFirst.Native.StripAnalysis.Rellich
public import JainFirst.Native.StripAnalysis.JetOperator

/-!
# The variable-frame defect of the actual completed strip operator

Matching the principal parts cancels both first derivative slots. Only the
derivative of the fibre field and the transported zeroth-order terms remain.
-/

public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreFieldTransport stripFibreFieldTransport_ae
  stripFibreJetField stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 100000

local notation "Point" => (ℝ × ℝ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "Coefficient" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- The zeroth-order coefficient produced by changing a pointwise CR frame. -/
def stripFibreCRCorrection (A J' S S' : (ℝ × ℝ) → V →L[ℝ] V) (z : ℝ × ℝ) :
    V →L[ℝ] V :=
  (S' z).comp (A z) - (A z).comp (S z) +
    fderiv ℝ A z (1, 0) + (J' z).comp (fderiv ℝ A z (0, 1))

/-- The actual completed CR operators intertwine under the variable fibre map up
to precisely the pointwise value coefficient given by the product rule. -/
theorem stripJetOperator_fibreField_defect
    (δ : ℝ) (P Q : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A Floer.closedStrip)
    (hAb : MemLp (stripFibreJetField A) ∞ μStrip) (hAv : MemLp A ∞ μStrip)
    (hP : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s))
    (J J' S S' : Point → Endomorphism)
    (M M' : Lp Coefficient ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hM' : ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M' z q = q.2.1 + J' z q.2.2 + S' z q.1)
    (hJ : ∀ᵐ z ∂μStrip, ∀ v, J' z (A z v) = A z (J z v))
    (hC : MemLp (stripFibreCRCorrection A J' S S') ∞ μStrip) :
    (stripJetOperator δ Q p M').comp (stripFibreFieldTransport A hA hAb δ P Q hP p) -
      (Lp.operatorMultiplication p (hAv.toLp A)).comp (stripJetOperator δ P p M) =
        (Lp.operatorMultiplication p (hC.toLp (stripFibreCRCorrection A J' S S'))).comp
          (stripGrowingValueL δ P p) := by
  ext1 x
  apply Lp.ext
  let y := stripFibreFieldTransport A hA hAb δ P Q hP p x
  let D := stripJetOperator δ P p M
  let D' := stripJetOperator δ Q p M'
  let T := Lp.operatorMultiplication p (hAv.toLp A)
  let C := hC.toLp (stripFibreCRCorrection A J' S S')
  let v := stripGrowingValueL δ P p x
  change D' y - T (D x) =ᵐ[μStrip] Lp.operatorMultiplication p C v
  filter_upwards [Lp.coeFn_sub (D' y) (T (D x)), stripJetOperator_ae δ Q p M' y,
    stripJetOperator_ae δ P p M x, hM, hM', hJ,
    Lp.operatorMultiplication_ae (hAv.toLp A) (D x), hAv.coeFn_toLp,
    stripFibreFieldTransport_ae A hA hAb δ P Q hP p x,
    Lp.operatorMultiplication_ae C v, hC.coeFn_toLp,
    stripGrowingValueL_ae δ P p x] with z hsub hd' hd hm hm' hj ht ha hy hc hc' hv
  change D' y z = _ at hd'
  change D x z = _ at hd
  change T (D x) z = _ at ht
  change y.val z = _ at hy
  change C z = _ at hc'
  change v z = _ at hv
  rw [hsub, Pi.sub_apply, hd', ht, hd, hm', hm, ha, hy, hc, hc', hv]
  simp only [stripFibreJetField_apply, map_add,
    stripFibreCRCorrection, add_apply, sub_apply, ContinuousLinearMap.comp_apply, hj]
  abel

variable [FiniteDimensional ℝ V]

/-- Exponential decay of the explicit frame defect yields a compact operator
on the actual moving-plane completion with nonnegative weight. -/
theorem isCompactOperator_stripJetOperator_fibreField_defect_of_exp_decay
    (δ : ℝ) (hδ : 0 ≤ δ) (P Q : Bool → ℝ → Submodule ℝ V)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (A : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A Floer.closedStrip)
    (hAb : MemLp (stripFibreJetField A) ∞ μStrip) (hAv : MemLp A ∞ μStrip)
    (hP : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s))
    (J J' S S' : Point → Endomorphism)
    (M M' : Lp Coefficient ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hM' : ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M' z q = q.2.1 + J' z q.2.2 + S' z q.1)
    (hJ : ∀ᵐ z ∂μStrip, ∀ v, J' z (A z v) = A z (J z v))
    (hC : MemLp (stripFibreCRCorrection A J' S S') ∞ μStrip)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ)
    (hdecay : ∀ᵐ z ∂μStrip, ‖stripFibreCRCorrection A J' S S' z‖ ≤
      K * Real.exp (-κ * |z.1|)) :
    IsCompactOperator
      (((stripJetOperator δ Q p M').comp
        (stripFibreFieldTransport A hA hAb δ P Q hP p) -
        (Lp.operatorMultiplication p (hAv.toLp A)).comp (stripJetOperator δ P p M)) :
          StripW1p δ P (p : ℝ≥0∞) →L[ℝ] StripLp (E := V) (p : ℝ≥0∞)) := by
  rw [stripJetOperator_fibreField_defect δ P Q p A hA hAb hAv hP J J' S S' M M' hM hM' hJ hC]
  apply isCompactOperator_stripGrowingValue_mul_of_exp_decay δ hδ P hp _ hK hκ
  filter_upwards [hC.coeFn_toLp, hdecay] with z hz h
  rw [hz]
  exact h

end JainFirst.Native.StripAnalysis
