module

public import JainFirst.Pairwise.TrineEndpointFlow
public import JainFirst.Pairwise.TrineConstantOperator
public import JainFirst.Pairwise.TrineConstantSection
public import JainFirst.Pairwise.TrineArcComplexCoordinates
public import JainFirst.Native.StripAnalysis.StripSmallWeightInverse
import all JainFirst.Pairwise.TrineConstantOperator
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import TauCeti.Geometry.Manifold.Flow.Complete

/-! The exact end-angle model obtained by undoing the balanced Hamiltonian at
an actual trine chord. The original clean tangent direction becomes transverse
without replacing its nonzero Hessian by a decaying coefficient. -/

public noncomputable section

open Complex Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1300000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The first angle is the actual critical tangent potential; the normal
angles remain the two right angles of the trine boundary conditions. -/
def trineNormalizedEndAngle (ε : ℝ) (input : Bool) (i : Fin 3) : ℝ :=
  if i = 0 then trineConstantPotential ε input else Real.pi / 2

/-- The upper trace has just the three normalized angles; the lower is real. -/
def trineNormalizedEndPlanes (ε : ℝ) (input : Bool) :
    Bool → ℝ → Submodule ℝ (Fin 3 → ℂ) :=
  scalarStripDiagonalPlanes (fun i ↦ BoundedContinuousFunction.const ℝ
    (trineNormalizedEndAngle ε input i))

private theorem autonomous_chordFlow_eq_trineFlow (P : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, P.hamiltonian (t, x) = globalHamiltonian ε x) (s t : ℝ) :
    chordFlow P s t = trineInterpolatedFlow ε 0 (t - s) := by
  let X (x : TrineProduct) := trineProductForm.hamiltonianVectorField (globalHamiltonian ε) x
  have hX : ContMDiff I₃ (I₃).tangent 1
      (fun p ↦ (⟨p, X p⟩ : TangentBundle I₃ TrineProduct)) :=
    ambientForm_nondegenerate.contMDiff_hamiltonianVectorField (n := 1) (by simp)
      ((contMDiff_globalHamiltonian ε).of_le (by norm_num))
  have hcomp := isCompleteVectorField_of_compactSpace hX
  have hflow (r q : ℝ) : timeDependentFlowOf (fun _ ↦ X) r q = flowOf X (q - r) := by
    simpa only [one_smul, mul_one] using timeDependentFlowOf_const_smul hX hcomp 1 r q
  have hv : chordVectorField P = fun _ ↦ X := by
    funext r p
    unfold chordVectorField X
    rw [show (fun x ↦ P.hamiltonian (r, x)) = globalHamiltonian ε from funext (hH r)]
  have h0 : trineInterpolatedHamiltonian ε 0 = globalHamiltonian ε := by
    funext x
    simp [trineInterpolatedHamiltonian]
  unfold chordFlow trineInterpolatedFlow
  rw [hv, h0, hflow, hflow, sub_zero]

private theorem spaceComplex_flow_zero (k t : ℝ) (v : Space) (i : Fin 3) :
    trineArcSpaceComplexCoordinates (TrineHeightInterpolation.linearFlow k 0 t v) i =
      (if i = 0 then Complex.exp ((k * t : ℝ) * Complex.I) else 1) *
        trineArcSpaceComplexCoordinates v i := by
  rw [Complex.exp_ofReal_mul_I]
  fin_cases i <;> apply Complex.ext <;>
    simp [trineArcSpaceComplexCoordinates, TrineHeightInterpolation.linearFlow,
      Complex.equivRealProdCLM_symm_apply, Complex.mul_re, Complex.mul_im,
      -Complex.ofReal_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

private theorem spaceComplex_mem_physical (side : Bool) (s : ℝ) (v : Space) :
    trineArcSpaceComplexCoordinates v ∈ stripPiPlanes trineArcScalarPlanes side s ↔
      v ∈ trineArcCoordinatePlane side := by
  have h := trineArcComplexCoordinates_mem_planes side s (trineArcCoordinates.symm v)
  change trineArcSpaceComplexCoordinates (trineArcCoordinates (trineArcCoordinates.symm v)) ∈
    stripPiPlanes trineArcScalarPlanes side s ↔
    trineArcCoordinates (trineArcCoordinates.symm v) ∈ trineArcCoordinatePlane side at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

private theorem angle_mul_mem_span (q : ℝ) (z : ℂ) :
    scalarStripAngleVector q * z ∈ Submodule.span ℝ {scalarStripAngleVector q} ↔
      z ∈ scalarStripRealLine := by
  rw [Submodule.mem_span_singleton, scalarStripRealLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have hne : scalarStripAngleVector q ≠ 0 := Complex.exp_ne_zero _
    refine ⟨r, mul_left_cancel₀ hne ?_⟩
    rw [← hr, Complex.real_smul, Complex.real_smul]
    ring
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [Complex.real_smul, Complex.real_smul]
    ring

/-- In the actual endpoint frame, the inverse time map transports precisely
the original upper tangent plane to the normalized upper trace plane. -/
theorem trineEndAngle_upper_iff (P : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, P.hamiltonian (t, x) = globalHamiltonian ε x)
    (other input : Bool) (s : ℝ) (v : Space) :
    trineArcSpaceComplexCoordinates ((trineEndpointDerivative other input).symm
      (mfderiv I₃ I₃ (chordFlow P 1 0) (globalArcEndPoint other input)
        (trineEndpointDerivative other input v))) ∈ trineNormalizedEndPlanes ε input true s ↔
    (trineArcBrane true).TangentAt (globalArcEndPoint other input)
      (trineEndpointDerivative other input v) := by
  rw [autonomous_chordFlow_eq_trineFlow P ε hH 1 0, zero_sub,
    trineInterpolatedFlow_mfderiv_endpoint, ContinuousLinearEquiv.symm_apply_apply,
    trineEndpointDerivative_mem_tangentAt, ← spaceComplex_mem_physical true s]
  change trineArcSpaceComplexCoordinates
      (TrineHeightInterpolation.linearFlow (trineConstantPotential ε input) 0 (-1) v) ∈
      trineNormalizedEndPlanes ε input true s ↔ _
  simp only [trineNormalizedEndPlanes, scalarStripDiagonalPlanes, stripPiPlanes,
    Submodule.mem_pi, mem_univ, true_implies, spaceComplex_flow_zero]
  apply forall_congr'
  intro i
  by_cases hi : i = 0
  · subst i
    rw [trineArcScalarPlanes_true, ite_eq_left rfl, scalarStripAngledPlanes_true,
      BoundedContinuousFunction.const_apply, trineNormalizedEndAngle, ite_eq_left rfl,
      ite_eq_left rfl, mul_neg_one]
    exact angle_mul_mem_span _ _
  · simp only [ite_eq_right hi, one_mul, trineNormalizedEndAngle]
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => rfl

/-- The lower tangent plane does not move under the Hamiltonian untwisting. -/
theorem trineEndAngle_lower_iff (other input : Bool) (ε s : ℝ) (v : Space) :
    trineArcSpaceComplexCoordinates v ∈ trineNormalizedEndPlanes ε input false s ↔
    (trineArcBrane false).TangentAt (globalArcEndPoint other input)
      (trineEndpointDerivative other input v) := by
  rw [trineEndpointDerivative_mem_tangentAt, ← spaceComplex_mem_physical false s]
  simp only [trineNormalizedEndPlanes, scalarStripDiagonalPlanes, stripPiPlanes,
    Submodule.mem_pi, mem_univ, true_implies, scalarStripAngledPlanes_false,
    trineArcScalarPlanes_false]

/-- The literal normalized endpoint angles have a common spectral gap equal
to the Hamiltonian scale, simultaneously for both critical signs. -/
theorem trineNormalizedEndAngle_mode_gap {ε : ℝ}
    (hε : 0 ≤ ε) (hπ : 2 * ε ≤ Real.pi) (input : Bool) (i : Fin 3) (k : ℤ) :
    ε ≤ |scalarStripModeRate k + trineNormalizedEndAngle ε input i| := by
  by_cases hi : i = 0
  · rw [trineNormalizedEndAngle, ite_eq_left hi]
    have hp : |trineConstantPotential ε input| = ε := by
      rw [abs_trineConstantPotential, abs_of_nonneg hε]
    exact hp.symm.le.trans
      (abs_le_trineConstant_mode_gap (by simpa only [hp] using hπ) k)
  · rw [trineNormalizedEndAngle, ite_eq_right hi]
    exact (show ε ≤ Real.pi / 2 by linarith).trans (half_pi_le_constant_normal_mode_gap k)

/-- The two normalized native end models are invertible for every common
nonnegative growing weight below `ε`. -/
theorem trineNormalizedEndOperator_invertible {ε δ : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) (hδ : 0 ≤ δ) (hδε : δ < ε) (input : Bool) :
    (stripConstantPrincipal scalarStripDiagonalPrincipal δ
      (trineNormalizedEndPlanes ε input) 4).IsInvertible := by
  apply isInvertible_scalarStripDiagonal_const_of_weight_gap _ hδ
  exact fun i k ↦ hδε.trans_le (trineNormalizedEndAngle_mode_gap hε.le hπ input i k)

/-- Both actual untwisted end-plane pairs have inverses on one symmetric
weight interval. In particular this supplies the negative-weight tests used
to compare the full integer strip indices; they are not extra hypotheses. -/
theorem exists_trineNormalizedEndOperator_invertible_small_weights {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (input : Bool) (δ : ℝ), |δ| < κ →
      (stripConstantPrincipal scalarStripDiagonalPrincipal δ
        (trineNormalizedEndPlanes ε input) 4).IsInvertible := by
  have hend (input : Bool) :
      ∃ κ > (0 : ℝ), ∀ δ : ℝ, |δ| < κ →
        (stripConstantPrincipal scalarStripDiagonalPrincipal δ
          (trineNormalizedEndPlanes ε input) 4).IsInvertible := by
    exact exists_stripConstantPrincipal_invertible_small_weights
      (fun side ↦ trineNormalizedEndPlanes ε input side 0) scalarStripDiagonalPrincipal 4
      (trineNormalizedEndOperator_invertible hε hπ le_rfl hε input)
  obtain ⟨κ₀, hκ₀, h₀⟩ := hend false
  obtain ⟨κ₁, hκ₁, h₁⟩ := hend true
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, fun input δ hδ ↦ ?_⟩
  cases input
  · exact h₀ δ (hδ.trans_le (min_le_left _ _))
  · exact h₁ δ (hδ.trans_le (min_le_right _ _))

end JainFirst.Pairwise.TrineAmbient
