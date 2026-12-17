module

public import JainFirst.Native.StripAnalysis.StripScalarDiagonalIndex
public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
import all JainFirst.Native.StripAnalysis.StripScalarAngleGauge
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.Native.BlockF2FibreFieldBounds

/-! The constant angled end inverses on the original growing strip completion. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripFibreJetField
  stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "J" => scalarStripComplexStructure
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Endomorphism" => (ℂ →L[ℝ] ℂ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem constant_modes_card_zero (a : ℝ) :
    Nat.card (scalarStripForwardModes a a) = 0 := by
  have : IsEmpty (scalarStripForwardModes a a) :=
    ⟨fun x ↦ (not_lt_of_gt x.property.2) x.property.1⟩
  exact Nat.card_of_isEmpty

/-- The original growing weighted flat-trace operator with a constant scalar
potential is invertible throughout its entire modal gap. -/
theorem isInvertible_scalarStripOperator_const_of_weight_gap
    (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hGap : ∀ k : ℤ, δ < |scalarStripModeRate k + a|) :
    (scalarStripOperator (BoundedContinuousFunction.const ℝ a) δ 4).IsInvertible := by
  let q := BoundedContinuousFunction.const ℝ a
  have hq : ContDiff ℝ ∞ (q : ℝ → ℝ) := contDiff_const
  have hqval (s : ℝ) : q s = a := rfl
  obtain ⟨hF, hI⟩ := fredholm_index_scalarStripOperator_of_weight_gap q hq
    (R := 0) (left := a) (right := a) le_rfl hδ
    (fun s _ ↦ hqval s) (fun s _ ↦ hqval s) hGap hGap
  have hk := finrank_ker_scalarStripOperator q hq hδ (R := 0)
    (fun s _ ↦ hqval s) (fun s _ ↦ hqval s) hGap hGap
  have hcard := constant_modes_card_zero a
  rw [hcard] at hk
  have := hF.finite_ker
  refine hF.isInvertible_of_injective_of_index_eq_zero ?_ ?_
  · exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
  · simpa only [scalarStripReverseModes, hcard, Nat.cast_zero, sub_zero] using hI

/-- Physical constant transverse angle, with the full growing weighted native
domain and every weight strictly within the actual modal gap. -/
theorem isInvertible_scalarStripAngled_const_of_weight_gap
    (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hGap : ∀ k : ℤ, δ < |scalarStripModeRate k + a|) :
    (stripConstantPrincipal J δ
      (scalarStripAngledPlanes (BoundedContinuousFunction.const ℝ a)) 4).IsInvertible := by
  let q := BoundedContinuousFunction.const ℝ a
  have hq : ContDiff ℝ ∞ (q : ℝ → ℝ) := contDiff_const
  have hqval (s : ℝ) : q s = a := rfl
  have hDeriv (s : ℝ) : deriv (q : ℝ → ℝ) s = 0 := deriv_const s a
  have hB : ∀ s, ‖deriv (q : ℝ → ℝ) s‖ ≤ 0 := fun s ↦ by rw [hDeriv, norm_zero]
  let A := forwardGauge q hq 0 hB
  let B := backwardGauge q hq 0 hB
  let P := scalarStripAngledPlanes q
  let Q := scalarStripRealPlanes
  let M := scalarStripPrincipalSymbol
  let M' := (exists_scalarStripCoefficient q).choose
  let S := scalarStripPotential q
  have hBA : ∀ᵐ z ∂μ, ∀ v, B.toFun z (A.toFun z v) = v :=
    ae_of_all _ fun z v ↦ (angleGauge_inverse q z v).1
  have hAB : ∀ᵐ z ∂μ, ∀ v, A.toFun z (B.toFun z v) = v :=
    ae_of_all _ fun z v ↦ (angleGauge_inverse q z v).2
  have hJ (z : Point) (v : ℂ) : J (A.toFun z v) = A.toFun z (J v) := by
    change J (angleGauge q z v) = angleGauge q z (J v)
    have hj (w : ℂ) : J w = I * w := TauCeti.AlmostComplexStructure.ofComplexModule_apply w
    rw [hj, angleGauge_apply, angleGauge_apply, hj]
    ring
  have hC (z : Point) : stripFibreCRCorrection A.toFun (fun _ ↦ J) 0 S z = 0 := by
    change stripFibreCRCorrection (angleGauge q) (fun _ ↦ J) 0 S z = 0
    rw [angleGauge_CRCorrection_eq q hq, (fderiv_angleGauge_partials hq z).1, hDeriv]
    simp
  have hM : ∀ᵐ z ∂μ, ∀ u : ℂ × ℂ × ℂ, M z u = u.2.1 + J u.2.2 :=
    scalarStripPrincipalSymbol_ae
  have hM' : ∀ᵐ z ∂μ, ∀ u : ℂ × ℂ × ℂ, M' z u = u.2.1 + J u.2.2 + S z u.1 :=
    (exists_scalarStripCoefficient q).choose_spec
  have hJet : ∀ᵐ z ∂μ, ∀ u : ℂ × ℂ × ℂ,
      M' z (stripFibreJetField A.toFun z u) = A.toFun z (M z u) := by
    filter_upwards [hM, hM'] with z hm hm'
    intro u
    have hz := DFunLike.congr_fun (hC z) u.1
    simp only [stripFibreCRCorrection, Pi.zero_apply, ContinuousLinearMap.comp_zero,
      sub_zero, add_apply, ContinuousLinearMap.comp_apply, zero_apply] at hz
    rw [hm', hm, stripFibreJetField_apply]
    simp only [map_add, hJ]
    linear_combination hz
  let e := A.sourceEquiv B hBA hAB δ hδ 4
  let t := A.targetEquiv B hBA hAB 4
  let D := stripJetOperator δ P 4 M
  let D' := scalarStripOperator q δ 4
  have hEq (x : StripW1p δ P 4) : D' (e x) = t (D x) :=
    DFunLike.congr_fun (stripJetOperator_intertwines_fibreMap δ P Q 4 A M M' hJet) x
  have hD' := (isInvertible_scalarStripOperator_const_of_weight_gap a hδ hGap).bijective
  have hD : Bijective D := by
    constructor
    · intro x y h
      exact e.injective (hD'.injective ((hEq x).trans ((congrArg t h).trans (hEq y).symm)))
    · intro y
      obtain ⟨x, hx⟩ := hD'.surjective (t y)
      obtain ⟨w, hw⟩ := e.surjective x
      exact ⟨w, t.injective ((hEq w).symm.trans (hw ▸ hx))⟩
  have hF := (fredholm_index_scalarStripAngled_of_weight_gap q hq (R := 0)
    le_rfl hδ (fun s _ ↦ hqval s) (fun s _ ↦ hqval s) hGap hGap).1
  change (stripConstantPrincipal J δ P 4).IsInvertible
  exact ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr
    ⟨hF, by rw [stripConstantPrincipal_scalar_eq_jetOperator]; exact hD⟩

variable {ι : Type} [Fintype ι]

/-- The finite diagonal constant-angle end operator is invertible on the
literal growing product completion throughout the common modal gap. -/
theorem isInvertible_scalarStripDiagonal_const_of_weight_gap
    (a : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hGap : ∀ (i : ι) (k : ℤ), δ < |scalarStripModeRate k + a i|) :
    (stripConstantPrincipal scalarStripDiagonalPrincipal δ
      (scalarStripDiagonalPlanes (fun i ↦ BoundedContinuousFunction.const ℝ (a i))) 4).IsInvertible := by
  classical
  let P (i : ι) := scalarStripAngledPlanes (BoundedContinuousFunction.const ℝ (a i))
  let d (i : ι) := stripConstantPrincipal J δ (P i) 4
  let D := stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripPiPlanes P) 4
  let e := stripPiSourceEquiv δ P 4
  let t := stripPiTargetEquiv (V := fun _ : ι ↦ ℂ) 4
  have h (i : ι) : (d i).IsInvertible :=
    isInvertible_scalarStripAngled_const_of_weight_gap (a i) hδ (hGap i)
  have hEq (x : StripW1p δ (stripPiPlanes P) 4) (i : ι) : t (D x) i = d i (e x i) :=
    congrFun (DFunLike.congr_fun (stripConstantPrincipal_piMap_components δ P (fun _ ↦ J) 4) x) i
  have hF := (fredholm_index_stripConstantPrincipal_piMap δ P
    (fun _ ↦ J) 4 (fun i ↦ (h i).isFredholm)).1
  apply ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr
  refine ⟨hF, ?_, ?_⟩
  · intro x y hxy
    apply e.injective
    funext i
    apply (h i).bijective.injective
    rw [← hEq, ← hEq, hxy]
  · intro y
    choose x hx using fun i ↦ (h i).bijective.surjective (t y i)
    refine ⟨e.symm x, t.injective ?_⟩
    funext i
    rw [hEq, e.apply_symm_apply, hx]

end JainFirst.Native.StripAnalysis
