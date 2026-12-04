module

public import JainFirst.Pairwise.NativeCylindricalTestConfiguration
public import JainFirst.Native.StripAnalysis.StripConstantAngleInverse
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.Native.StripAnalysis.ScalarStripOperator
import all TauCeti.Geometry.Symplectic.Complex.Line

/-! A common growing-weight cap for the scalar models of the two literal
incoming crossing slopes. The physical tangent-domain comparison is separate. -/

public noncomputable section

open Set TauCeti
open scoped ENNReal

namespace JainFirst.Pairwise

open Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The non-normalized tangent vector of the original graph of slope
`m` has the same real line as the scalar angle generator. -/
theorem incomingPlanarAngleVector_slope (m : ℝ) :
    (↑(Real.sqrt (1 + m ^ 2)) : ℂ) * scalarStripAngleVector (-Real.arctan m) =
      1 + (m : ℂ) * Complex.I := by
  have hs : Real.sqrt (1 + m ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [scalarStripAngleVector, neg_neg]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.one_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [Real.cos_arctan]
    field_simp
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.one_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rw [Real.sin_arctan]
    field_simp

/-- The constant unitary rotation sending the incoming graph tangent
to a positive real vector sends the horizontal unit to the upper
generator of the exact signed angle model. -/
theorem incomingPlanarAngleVector_rotate_slope (m : ℝ) :
    scalarStripAngleVector (Real.arctan m) * (1 + (m : ℂ) * Complex.I) =
      (↑(Real.sqrt (1 + m ^ 2)) : ℂ) := by
  have he (θ : ℝ) : scalarStripAngleVector θ * scalarStripAngleVector (-θ) = 1 := by
    simp only [scalarStripAngleVector, neg_neg, Complex.ofReal_neg, neg_mul,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    _ = scalarStripAngleVector (Real.arctan m) *
        ((↑(Real.sqrt (1 + m ^ 2)) : ℂ) * scalarStripAngleVector (-Real.arctan m)) := by
          rw [incomingPlanarAngleVector_slope]
    _ = (↑(Real.sqrt (1 + m ^ 2)) : ℂ) *
        (scalarStripAngleVector (Real.arctan m) * scalarStripAngleVector (-Real.arctan m)) := by ring
    _ = _ := by rw [he, mul_one]

/-- Constant complex multiplication realizes the exact trace-plane
identification between the physical slope model and the scalar-angle
boundary problem. -/
theorem exists_incomingPlanarAngle_fibreEquiv (m : ℝ) :
    ∃ e : ℂ ≃L[ℝ] ℂ,
      (∀ z : ℂ, e (Complex.I * z) = Complex.I * e z) ∧
      (Submodule.span ℝ ({1 + (m : ℂ) * Complex.I} : Set ℂ)).map e.toLinearMap =
        Submodule.span ℝ ({1} : Set ℂ) ∧
      (Submodule.span ℝ ({1} : Set ℂ)).map e.toLinearMap =
        Submodule.span ℝ ({scalarStripAngleVector (Real.arctan m)} : Set ℂ) := by
  let u := scalarStripAngleVector (Real.arctan m)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 u hu)
  have he (z : ℂ) : e z = u * z := rfl
  refine ⟨e,fun z ↦ ?_,?_,?_⟩
  · rw [he,he]; ring
  · rw [Submodule.map_span,Set.image_singleton]
    change Submodule.span ℝ ({e (1 + (m : ℂ) * Complex.I)} : Set ℂ) = _
    rw [he,incomingPlanarAngleVector_rotate_slope]
    have hs : Real.sqrt (1 + m ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simpa [Algebra.smul_def] using
      (Submodule.span_singleton_smul_eq (hs.isUnit) (1 : ℂ))
  · rw [Submodule.map_span,Set.image_singleton]
    change Submodule.span ℝ ({e 1} : Set ℂ) = _
    rw [he,mul_one]

private theorem abs_modeRate_add_ge_of_angle
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (k : ℤ) :
    θ ≤ |scalarStripModeRate k + θ| := by
  unfold scalarStripModeRate
  by_cases hk : 0 ≤ k
  · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hh := mul_nonneg Real.pi_pos.le hk'
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hk' : k ≤ -1 := by omega
    have hk'' : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
    have hh := mul_le_mul_of_nonneg_left hk'' Real.pi_pos.le
    rw [abs_of_nonpos (by linarith)]
    linarith

private theorem neg_angle_le_abs_modeRate_add
    {θ : ℝ} (hθ₀ : 0 < -θ) (hθ₁ : -θ < Real.pi / 2) (k : ℤ) :
    -θ ≤ |scalarStripModeRate k + θ| := by
  have h := abs_modeRate_add_ge_of_angle hθ₀ hθ₁ (-k)
  have he : scalarStripModeRate (-k) + -θ = -(scalarStripModeRate k + θ) := by
    simp [scalarStripModeRate, mul_neg, add_comm]
  rwa [he, abs_neg] at h

/-- Unrotated constant real trace planes, with lower slope `m` and
the horizontal upper cylinder. -/
def incomingPlanarSlopePlanes (m : ℝ) (b : Bool) (_s : ℝ) : Submodule ℝ ℂ :=
  if b then scalarStripRealLine else Submodule.span ℝ ({1 + (m : ℂ) * Complex.I} : Set ℂ)

/-- The lower line in the scalar model is written in the unrotated
physical graph frame. -/
theorem incomingPlanarSlopePlanes_lower (m s : ℝ) :
    incomingPlanarSlopePlanes m false s =
      Submodule.span ℝ ({1 + (m : ℂ) * Complex.I} : Set ℂ) := by
  rfl

/-- On the horizontal cylinder the original upper line is independent
of both the lower graph slope and the longitudinal coordinate. -/
theorem incomingPlanarSlopePlanes_upper (m s : ℝ) :
    incomingPlanarSlopePlanes m true s = scalarStripRealLine := by
  rfl

/-- Invertibility for the unrotated slope problem on its own physical
growing weighted source and target. The full ambient direct-sum
identification is a separate step. -/
theorem isInvertible_incomingPlanarSlope_of_weight_lt {m δ : ℝ}
    (hm : m < 0) (hδ : 0 ≤ δ) (hδm : δ < -Real.arctan m) :
    (stripConstantPrincipal scalarStripComplexStructure δ (incomingPlanarSlopePlanes m) 4).IsInvertible := by
  obtain ⟨e,he,hLower,hUpper⟩ := exists_incomingPlanarAngle_fibreEquiv m
  have heJ (z : ℂ) : e (scalarStripComplexStructure z) = scalarStripComplexStructure (e z) := by
    simpa only [scalarStripComplexStructure, LinearMap.coe_toContinuousLinearMap',
      AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul] using he z
  have hTrace : (fun b s ↦ (incomingPlanarSlopePlanes m b s).map e.toLinearMap) =
      scalarStripAngledPlanes (BoundedContinuousFunction.const ℝ (Real.arctan m)) := by
    funext b s
    cases b
    · exact hLower
    · exact hUpper
  have hGap (k : ℤ) : δ < |scalarStripModeRate k + Real.arctan m| := by
    apply hδm.trans_le
    exact neg_angle_le_abs_modeRate_add (neg_pos.mpr (Real.arctan_lt_zero.mpr hm))
      (by rw [← Real.arctan_neg]; exact Real.arctan_lt_pi_div_two _) k
  obtain ⟨_,_,h⟩ := stripConstantPrincipal_properties_of_constantFibreEquiv e
    scalarStripComplexStructure scalarStripComplexStructure heJ δ (incomingPlanarSlopePlanes m) 4
  apply h.mpr
  rw [hTrace]
  exact isInvertible_scalarStripAngled_const_of_weight_gap (Real.arctan m) hδ hGap

/-- After rotating the lower tangent line to the real axis, the two
scalar angle models have a positive common cap, with no change of
the test window or its crossing positions. -/
theorem exists_incomingCrossing_scalarWeightCap {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) :
    let θ₀ := Real.arctan (deriv W.incomingProfile W.torusCrossing)
    let θ₁ := Real.arctan (deriv W.incomingProfile W.antidiagonalCrossing)
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε →
      (stripConstantPrincipal scalarStripComplexStructure δ
        (scalarStripAngledPlanes (BoundedContinuousFunction.const ℝ θ₀)) 4).IsInvertible ∧
      (stripConstantPrincipal scalarStripComplexStructure δ
        (scalarStripAngledPlanes (BoundedContinuousFunction.const ℝ θ₁)) 4).IsInvertible := by
  let θ₀ := Real.arctan (deriv W.incomingProfile W.torusCrossing)
  let θ₁ := Real.arctan (deriv W.incomingProfile W.antidiagonalCrossing)
  have hθ₀ : 0 < -θ₀ := neg_pos.mpr (Real.arctan_lt_zero.mpr W.crossing_derivatives_neg.2.1)
  have hθ₁ : 0 < -θ₁ := neg_pos.mpr (Real.arctan_lt_zero.mpr W.crossing_derivatives_neg.2.2)
  have hθsmall (x : ℝ) : -Real.arctan x < Real.pi / 2 := by
    rw [← Real.arctan_neg]
    exact Real.arctan_lt_pi_div_two _
  refine ⟨min (-θ₀) (-θ₁),lt_min hθ₀ hθ₁,fun δ hδ hsmall ↦ ⟨?_,?_⟩⟩
  · exact isInvertible_scalarStripAngled_const_of_weight_gap θ₀ hδ (fun k ↦
      (hsmall.trans_le (min_le_left _ _)).trans_le
        (neg_angle_le_abs_modeRate_add hθ₀ (hθsmall _) k))
  · exact isInvertible_scalarStripAngled_const_of_weight_gap θ₁ hδ (fun k ↦
      (hsmall.trans_le (min_le_right _ _)).trans_le
        (neg_angle_le_abs_modeRate_add hθ₁ (hθsmall _) k))

/-- A single positive weight cap works for both unrotated physical
planar slope models, without changing either incoming crossing. -/
theorem exists_incomingCrossing_planarSlopeWeightCap {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) :
    let m₀ := deriv W.incomingProfile W.torusCrossing
    let m₁ := deriv W.incomingProfile W.antidiagonalCrossing
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε →
      (stripConstantPrincipal scalarStripComplexStructure δ
        (incomingPlanarSlopePlanes m₀) 4).IsInvertible ∧
      (stripConstantPrincipal scalarStripComplexStructure δ
        (incomingPlanarSlopePlanes m₁) 4).IsInvertible := by
  let m₀ := deriv W.incomingProfile W.torusCrossing
  let m₁ := deriv W.incomingProfile W.antidiagonalCrossing
  have hm₀ : m₀ < 0 := W.crossing_derivatives_neg.2.1
  have hm₁ : m₁ < 0 := W.crossing_derivatives_neg.2.2
  have h₀ : 0 < -Real.arctan m₀ := neg_pos.mpr (Real.arctan_lt_zero.mpr hm₀)
  have h₁ : 0 < -Real.arctan m₁ := neg_pos.mpr (Real.arctan_lt_zero.mpr hm₁)
  refine ⟨min (-Real.arctan m₀) (-Real.arctan m₁), lt_min h₀ h₁,
    fun δ hδ hsmall ↦ ⟨?_,?_⟩⟩
  · exact isInvertible_incomingPlanarSlope_of_weight_lt hm₀ hδ
      (hsmall.trans_le (min_le_left _ _))
  · exact isInvertible_incomingPlanarSlope_of_weight_lt hm₁ hδ
      (hsmall.trans_le (min_le_right _ _))

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.exists_incomingPlanarAngle_fibreEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_incomingPlanarAngle_fibreEquiv

/-- info: 'JainFirst.Pairwise.isInvertible_incomingPlanarSlope_of_weight_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.isInvertible_incomingPlanarSlope_of_weight_lt

/-- info: 'JainFirst.Pairwise.exists_incomingCrossing_scalarWeightCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_incomingCrossing_scalarWeightCap

/-- info: 'JainFirst.Pairwise.exists_incomingCrossing_planarSlopeWeightCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_incomingCrossing_planarSlopeWeightCap

/-- info: 'JainFirst.Pairwise.incomingPlanarSlopePlanes_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarSlopePlanes_lower

/-- info: 'JainFirst.Pairwise.incomingPlanarSlopePlanes_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.incomingPlanarSlopePlanes_upper
