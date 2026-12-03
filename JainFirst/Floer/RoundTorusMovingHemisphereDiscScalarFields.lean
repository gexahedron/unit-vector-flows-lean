module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFiniteCoordinate
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarNative
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFredholm
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.DiscSobolev

/-! Literal smooth native fields in the moving sphere line.  In particular
the two automorphism variations and the remaining evaluation direction
are actual boundary-compatible raw fields, not constructed in a separate
weak graph and silently identified with real native tangent fields. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 145000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundTorusMovingHemisphereDiscScalarPlanes
local notation "W" => CompactDiscW1p (p := (q : ℝ≥0∞)) P
local notation "D" => compactDiscResidualL (p := (q : ℝ≥0∞)) P
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "V" => roundTorusMovingHemisphereDiscScalarValue
local notation "G" => roundTorusMovingHemisphereDiscScalarWeakEquiv

/-- Smooth literal raw-jet generation with the full admissible pointwise
boundary condition.  The writer uses the actual compact support cutoff. -/
theorem exists_roundTorusMovingHemisphereDiscScalarField (hq : 2 < q) (ξ : ℂ → ℂ)
    (hξ : ContDiff ℝ ∞ ξ) (htrace : ∀ w : Circle, ξ w ∈ rotatingLine 2 w) :
    ∃ x : W, (x.val : ℂ → ℂ × ℂ × ℂ) =ᵐ[μ] jet ξ ∧
      (∀ z : K, V hq x z = ξ z) ∧ (Differentiable ℂ ξ → D x = 0) := by
  obtain ⟨u, hu, hd⟩ := exists_of_contDiff (E := ℂ) (p := (q : ℝ≥0∞)) (hξ.of_le (by simp))
  have hb (z : ℂ) (hz : z ∈ discBoundary) : ξ z ∈ P z := by
    let w : Circle := ⟨z, hz⟩
    change ξ (w : ℂ) ∈ P (w : ℂ)
    rw [roundTorusMovingHemisphereDiscScalarPlanes_circle]
    exact htrace w
  have h := compactDiscRawJetL_mem_of_smooth_representative P u ξ isOpen_univ
    (subset_univ _) hξ.contDiffOn hb hu
  let x : W := ⟨compactDiscRawJetL u, h⟩
  have hx : compactDiscWeakL P x = u := compactDiscWeakL_compactDiscRawJetL P u h
  have hraw : (x.val : ℂ → ℂ × ℂ × ℂ) =ᵐ[μ] jet ξ := by
    apply (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_eq
    have H := (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure.symm)).ae_eq
      (compactDiscRawJetL_ae u)
    filter_upwards [H, hu, hd, ae_restrict_mem disc.isOpen.measurableSet] with z h₀ h₁ h₂ hz
    have hn : Floer.closedDisc ∈ 𝓝 z :=
      mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    change compactDiscRawJetL u z = _
    rw [h₀, h₁, h₂]
    simp [surfaceJet, compactDiscNorm, fderivWithin_of_mem_nhds hn]
  refine ⟨x, hraw, ?_, ?_⟩
  · intro z
    exact representativeL_compactDiscWeakL_of_represented P hq x ξ hξ.continuous.continuousOn hraw z
  · intro hhol
    have hD : HasWeakConjWirtingerDerivOn volume disc ξ 0 :=
      hhol.differentiableOn.hasWeakConjWirtingerDerivOn_zero
    have hz : dbarL u = 0 := by
      apply Lp.ext
      exact (hasWeakConjWirtingerDerivOn u).ae_eq <|
        (hD.congr_ae hu.symm).congr_ae_deriv (Lp.coeFn_zero _ _ _).symm
    apply (roundTorusMovingHemisphereDiscScalarResidual_zero_iff hq x).2
    change dbarL (compactDiscWeakL P x) = 0
    rwa [hx]

/-- Pullbacks of the two literal boundary-mark-fixing automorphism
directions through the vertical derivative `a i`. -/
def roundTorusMovingHemisphereDiscScalarOrbitField : Fin 2 → ℂ → ℂ :=
  fun j z ↦ if j = 0 then -I * (1 - z ^ 2) else (1 - z) ^ 2

theorem differentiable_roundTorusMovingHemisphereDiscScalarOrbitField (j : Fin 2) :
    Differentiable ℂ (roundTorusMovingHemisphereDiscScalarOrbitField j) := by
  classical
  by_cases hj : j = 0
  · have he : roundTorusMovingHemisphereDiscScalarOrbitField j = fun z : ℂ ↦ -I * (1 - z ^ 2) := by
      funext z
      simp only [roundTorusMovingHemisphereDiscScalarOrbitField, ite_eq_left hj]
    rw [he]
    fun_prop
  · have he : roundTorusMovingHemisphereDiscScalarOrbitField j = fun z : ℂ ↦ (1 - z) ^ 2 := by
      funext z
      simp only [roundTorusMovingHemisphereDiscScalarOrbitField, ite_eq_right hj]
    rw [he]
    fun_prop

theorem roundTorusMovingHemisphereDiscScalarOrbitField_boundary (j : Fin 2) (z : Circle) :
    roundTorusMovingHemisphereDiscScalarOrbitField j z ∈ rotatingLine 2 z := by
  have hz : (z : ℂ) * conj (z : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  rw [mem_rotatingLine, zpow_ofNat]
  by_cases hj : j = 0
  · simp only [roundTorusMovingHemisphereDiscScalarOrbitField, ite_eq_left hj, map_mul, map_neg,
      Complex.conj_I, neg_neg, map_sub, map_one, map_pow]
    linear_combination I * ((z : ℂ) * conj (z : ℂ) + 1) * (hz)
  · simp only [roundTorusMovingHemisphereDiscScalarOrbitField, ite_eq_right hj, map_pow, map_sub, map_one]
    linear_combination ((2 : ℂ) * (z : ℂ) - (z : ℂ) * conj (z : ℂ) - 1) * (hz)

theorem exists_roundTorusMovingHemisphereDiscScalarOrbit (hq : 2 < q) (j : Fin 2) :
    ∃ x : W, (x.val : ℂ → ℂ × ℂ × ℂ) =ᵐ[μ] jet (roundTorusMovingHemisphereDiscScalarOrbitField j) ∧
      (∀ z : K, V hq x z = roundTorusMovingHemisphereDiscScalarOrbitField j z) ∧ D x = 0 := by
  have hs := differentiable_roundTorusMovingHemisphereDiscScalarOrbitField j
  obtain ⟨x, hraw, hv, hzero⟩ := exists_roundTorusMovingHemisphereDiscScalarField hq _
    (hs.contDiff.restrict_scalars ℝ) (roundTorusMovingHemisphereDiscScalarOrbitField_boundary j)
  exact ⟨x, hraw, hv, hzero hs⟩

/-- The nonzero real kernel direction after slicing. -/
theorem exists_roundTorusMovingHemisphereDiscScalarMarkDirection (hq : 2 < q) :
    ∃ x : W, (∀ z : K, V hq x z = z.val) ∧ D x = 0 := by
  obtain ⟨x, _, hv, hzero⟩ := exists_roundTorusMovingHemisphereDiscScalarField hq (fun z ↦ z)
    contDiff_id (fun z ↦ (roundTorusMovingHemisphereDisc_scalar_boundary z _).2 ⟨1, by simp⟩)
  exact ⟨x, hv, hzero differentiable_id⟩

end JainFirst.NativeInterface.V2
