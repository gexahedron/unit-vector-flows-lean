module

public import JainFirst.Pairwise.TrineHeightGluingCorrection
public import JainFirst.Pairwise.TrineSpatialGluingRegular
public import JainFirst.Pairwise.TrineSpatialGluingSmoothInverse

/-!
# Regularity of the actual weak gluing corrections

The exponential correction bound makes the derivative at the corrected
zero a small perturbation of the central native operator. Its canonical
Neumann right inverse is uniformly bounded and has the same range as the
original inverse. The source retains the original weight and moving trace
conditions, and the derivative is taken from the restored physical equation.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct Floer.V5.NativeGluing
open NativeInterface.V2 JainFirst.Analysis JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "Target" => StripLp (E := Fibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace TrineGluingWholeFeatures := FiniteDimensional.proper ℝ _

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Source" => (fun ℓ : ℝ ↦ StripW1p δ
  (chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate ψ
    L.component.tube R.component.tube I.left_alignment I.right_alignment B ℓ) 4)
local notation "G" => trineSpatialGluingWholePrincipal
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport L.component.background R.component.background

namespace TrineHeightGluingCorrectionData

variable {L R ψ B I} {rate K ρ ℓ : ℝ}

/-- The derivative of the same restored physical section that vanishes
at the completed correction. -/
@[expose] def correctedLinearization
    (C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) :
    Source ℓ →L[ℝ] Target :=
  fderiv ℝ (C.tube_data.tube.spatialOffsetSection (background ℓ)
    I.whole_data.domain I.whole_data.domain_isOpen G F
    C.tube_data.principal_smooth C.tube_data.residual_smooth C.offset) C.correction

/-- The explicit correction of the existing right inverse at the actual
nonlinear zero. Its range and uniform bound are proved below. -/
@[expose] def correctedRightInverse
    (C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) :
    Target →L[ℝ] Source ℓ :=
  neumannRightInverse C.correctedLinearization C.right_inverse

end TrineHeightGluingCorrectionData

/-- All sufficiently long-neck corrections, on any of the original
Newton balls, have exponentially small derivative perturbation. No
regularity assertion at the corrected zero is assumed here. -/
theorem TrineHeightGluingInverseFamily.eventually_correctedLinearization_estimate
    (hδ : 0 ≤ δ) (rate : ℝ) (hrate : 0 < rate) (K ρ : ℝ) :
    ∃ a ≥ (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
      ∀ C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ,
        ‖C.correctedLinearization -
          C.tube_data.tube.spatialLinearization (background ℓ)
            I.whole_data.domain I.whole_data.domain_isOpen G F
            C.tube_data.principal_smooth C.tube_data.residual_smooth‖ ≤ a*‖C.correction‖ ∧
        ‖C.correctedLinearization -
          C.tube_data.tube.spatialLinearization (background ℓ)
            I.whole_data.domain I.whole_data.domain_isOpen G F
            C.tube_data.principal_smooth C.tube_data.residual_smooth‖ ≤
          (a*(2*I.inverse_bound*K))*Real.exp (-(rate*ℓ)) ∧
        ‖C.correctedLinearization.comp C.right_inverse - ContinuousLinearMap.id ℝ Target‖ ≤ 1/2 := by
  obtain ⟨C₀,hC₀,η,hη,hSmall,hBounds⟩ :=
    exists_trineGluing_uniform_derivativeBounds L.component R.component ψ B
      I.left_alignment I.right_alignment I.middle_data I.whole_data
      I.radius I.neighbourhood I.chart_radius hδ I.radius_pos
      I.inverse_bound I.inverse_bound_pos.le
  let a := 4*I.whole_data.bound*C₀
  have ha : 0 ≤ a :=
    mul_nonneg (mul_nonneg (by norm_num) I.whole_data.bound_nonneg) hC₀.le
  refine ⟨a,ha,?_⟩
  have hDecay : Tendsto (fun ℓ : ℝ ↦ Real.exp (-(rate*ℓ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate)
  have hSize : Tendsto (fun ℓ : ℝ ↦ (2*I.inverse_bound*K)*Real.exp (-(rate*ℓ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hDecay
  filter_upwards [hSize.eventually (gt_mem_nhds hη)] with ℓ hSmallCorrection C
  have hx : C.correction ∈ ball (0 : Source ℓ) η :=
    mem_ball_zero_iff.mpr (C.correction_norm.trans_lt hSmallCorrection)
  obtain ⟨hDerivative,hApprox⟩ := (hBounds ℓ C.tube_data).2 C.correction hx
  have hOffset := C.tube_data.tube.spatialOffsetSection_fderiv_eq
    (background ℓ) I.whole_data.domain I.whole_data.domain_isOpen G F
    C.tube_data.principal_smooth C.tube_data.residual_smooth
    C.tube_data.background_mem C.offset C.correction_region
  have hPerturb : ‖C.correctedLinearization -
      C.tube_data.tube.spatialLinearization (background ℓ)
        I.whole_data.domain I.whole_data.domain_isOpen G F
        C.tube_data.principal_smooth C.tube_data.residual_smooth‖ ≤ a*‖C.correction‖ := by
    simpa only [TrineHeightGluingCorrectionData.correctedLinearization, hOffset, a] using hDerivative
  refine ⟨hPerturb,?_,?_⟩
  · exact hPerturb.trans ((mul_le_mul_of_nonneg_left C.correction_norm ha).trans_eq (by ring))
  · simpa only [TrineHeightGluingCorrectionData.correctedLinearization, hOffset] using
      hApprox C.right_inverse C.inverse_eq C.inverse_norm

/-- The actual derivative at every sufficiently long-neck weak correction
is surjective. A single explicit inverse has at most twice the original
uniform inverse bound and preserves the original inverse range. -/
theorem TrineHeightGluingInverseFamily.eventually_regularCorrections
    (hδ : 0 ≤ δ) (rate : ℝ) (hrate : 0 < rate) (K ρ : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop,
      ∀ C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ,
        C.correctedLinearization.comp C.correctedRightInverse = ContinuousLinearMap.id ℝ Target ∧
        ‖C.correctedRightInverse‖ ≤ 2*I.inverse_bound ∧
        C.correctedRightInverse.range = C.right_inverse.range ∧
        Surjective C.correctedLinearization := by
  obtain ⟨a,ha,hEstimates⟩ := I.eventually_correctedLinearization_estimate L R ψ B
    hδ rate hrate K ρ
  filter_upwards [hEstimates] with ℓ hC C
  have hHalf := (hC C).2.2
  have hOne : ‖C.correctedLinearization.comp C.right_inverse -
      ContinuousLinearMap.id ℝ Target‖ < 1 := lt_of_le_of_lt hHalf (by norm_num)
  have hInverse : C.correctedLinearization.comp C.correctedRightInverse =
      ContinuousLinearMap.id ℝ Target :=
    (neumannRightInverse_spec C.correctedLinearization C.right_inverse hOne).1
  refine ⟨hInverse,?_,?_,?_⟩
  · exact (neumannRightInverse_norm_le C.correctedLinearization C.right_inverse hHalf).trans
      (mul_le_mul_of_nonneg_left C.inverse_norm (by norm_num))
  · exact GluingSmoothInverse.neumannRightInverse_range_eq
      C.correctedLinearization C.right_inverse hOne
  · intro y
    refine ⟨C.correctedRightInverse y, ?_⟩
    exact DFunLike.congr_fun hInverse y

end JainFirst.Pairwise.TrineAmbient
