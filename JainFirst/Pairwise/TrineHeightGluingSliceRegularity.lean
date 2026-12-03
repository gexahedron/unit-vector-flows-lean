module

public import JainFirst.Pairwise.TrineHeightGluingCorrection
public import JainFirst.Pairwise.TrineSpatialGluingRegular
public import JainFirst.Pairwise.TrineSpatialGluingSmoothInverse
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-!
# Smooth local inverses on the actual trine Newton slices

The physical coefficients supply a uniform source ball on which the
derivative of the restored equation has a canonical smooth field of
right inverses. Every inverse has the original Newton range. At the
actual exponentially small corrections, the equation therefore admits
a smooth local inverse in this range, with both local inverse identities.
The neck is fixed in each of these statements about smoothness.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis JainFirst.StripGluing
open Floer.V5.NativeGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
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

local notation "Packet" => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data
  I.radius I.neighbourhood I.chart_radius
local notation "Source" => (fun ℓ : ℝ ↦ StripW1p δ
  (chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate ψ
    L.component.tube R.component.tube I.left_alignment I.right_alignment B ℓ) 4)
local notation "G" => trineSpatialGluingWholePrincipal
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background

/-- All state derivatives on one produced source ball have the explicit
Neumann right inverse. The field is smooth in the original completed
state, uniformly bounded, and has exactly the original inverse range.
No estimate or smooth inverse choice is supplied as additional data. -/
theorem TrineHeightGluingInverseFamily.exists_smoothRightInverse_radius
    (hδ : 0 ≤ δ) :
    ∃ η > (0 : ℝ), ∀ (ℓ : ℝ) (Z : Packet ℓ),
      closedBall (0 : Source ℓ) η ⊆ Z.tube.region ∧
      ∀ Q : Target →L[ℝ] Source ℓ,
        (Z.tube.spatialLinearization (background ℓ)
          I.whole_data.domain I.whole_data.domain_isOpen G F
          Z.principal_smooth Z.residual_smooth).comp Q = ContinuousLinearMap.id ℝ Target →
        ‖Q‖ ≤ I.inverse_bound → ∀ e : Target,
        let f := Z.tube.spatialOffsetSection (background ℓ)
          I.whole_data.domain I.whole_data.domain_isOpen G F
          Z.principal_smooth Z.residual_smooth e
        let J := fun x ↦ neumannRightInverse (fderiv ℝ f x) Q
        ContDiffOn ℝ ∞ J (ball (0 : Source ℓ) η) ∧
        ∀ x ∈ ball (0 : Source ℓ) η,
          ‖(fderiv ℝ f x).comp Q-ContinuousLinearMap.id ℝ Target‖ ≤ 1/2 ∧
          (fderiv ℝ f x).comp (J x) = ContinuousLinearMap.id ℝ Target ∧
          ‖J x‖ ≤ 2*I.inverse_bound ∧ (J x).range = Q.range := by
  obtain ⟨C,hC,η,hη,hSmall,hBounds⟩ :=
    exists_trineGluing_uniform_derivativeBounds L.component R.component ψ B
      I.left_alignment I.right_alignment I.middle_data I.whole_data
      I.radius I.neighbourhood I.chart_radius hδ I.radius_pos
      I.inverse_bound I.inverse_bound_pos.le
  refine ⟨η,hη,fun ℓ Z ↦ ?_⟩
  obtain ⟨hRegion,hDerivative⟩ := hBounds ℓ Z
  refine ⟨hRegion,fun Q hQ hNorm e ↦ ?_⟩
  let f := Z.tube.spatialOffsetSection (background ℓ)
    I.whole_data.domain I.whole_data.domain_isOpen G F
    Z.principal_smooth Z.residual_smooth e
  let J := fun x ↦ neumannRightInverse (fderiv ℝ f x) Q
  change ContDiffOn ℝ ∞ J (ball (0 : Source ℓ) η) ∧ _
  have hSmooth (x : Source ℓ) (hx : x ∈ ball (0 : Source ℓ) η) :
      ContDiffAt ℝ ∞ f x := by
    have hs := (Z.tube.spatialSection_smooth (background ℓ)
      I.whole_data.domain I.whole_data.domain_isOpen G F
      Z.principal_smooth Z.residual_smooth Z.background_mem).contDiffAt
      (Z.tube.region_isOpen.mem_nhds (hRegion (ball_subset_closedBall hx)))
    exact contDiffAt_const.add hs
  have hDefect (x : Source ℓ) (hx : x ∈ ball (0 : Source ℓ) η) :
      ‖(fderiv ℝ f x).comp Q-ContinuousLinearMap.id ℝ Target‖ ≤ 1/2 := by
    rw [show fderiv ℝ f x = fderiv ℝ (Z.tube.spatialSection (background ℓ)
      I.whole_data.domain I.whole_data.domain_isOpen G F
      Z.principal_smooth Z.residual_smooth) x from
      Z.tube.spatialOffsetSection_fderiv_eq (background ℓ)
        I.whole_data.domain I.whole_data.domain_isOpen G F
        Z.principal_smooth Z.residual_smooth Z.background_mem e
        (hRegion (ball_subset_closedBall hx))]
    exact (hDerivative x hx).2 Q hQ hNorm
  constructor
  · intro x hx
    exact (GluingSmoothInverse.contDiffAt_neumannRightInverse
      ((hSmooth x hx).fderiv_right (by simp)) contDiffAt_const
      (by linarith only [hDefect x hx])).contDiffWithinAt
  · intro x hx
    have hlt : ‖(fderiv ℝ f x).comp Q-ContinuousLinearMap.id ℝ Target‖ < 1 :=
      lt_of_le_of_lt (hDefect x hx) (by norm_num)
    refine ⟨hDefect x hx, (neumannRightInverse_spec _ _ hlt).1, ?_,
      GluingSmoothInverse.neumannRightInverse_range_eq _ _ hlt⟩
    exact (neumannRightInverse_norm_le _ _ (hDefect x hx)).trans
      (mul_le_mul_of_nonneg_left hNorm (by norm_num))

/-- At every sufficiently long neck, every produced actual correction
has a smooth local inverse to the restored equation on its original
Newton slice. The inverse stays in the physical tube near the zero,
and its derivative has the same uniform bound as the Neumann field. -/
theorem TrineHeightGluingInverseFamily.eventually_smoothSliceInverse
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    ∀ᶠ ℓ in atTop,
      ∀ C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ,
      let f := C.tube_data.tube.spatialOffsetSection (background ℓ)
        I.whole_data.domain I.whole_data.domain_isOpen G F
        C.tube_data.principal_smooth C.tube_data.residual_smooth C.offset
      ∃ g : Target → Source ℓ,
        ContDiffAt ℝ ∞ g 0 ∧ g 0 = C.correction ∧
        HasFDerivAt g
          (neumannRightInverse (fderiv ℝ f C.correction) C.right_inverse) 0 ∧
        ‖fderiv ℝ g 0‖ ≤ 2*I.inverse_bound ∧
        (∀ y, g y ∈ C.right_inverse.range) ∧
        (∀ᶠ y in 𝓝 0, g y ∈ C.tube_data.tube.region ∧ f (g y) = y) ∧
        ∀ᶠ z in 𝓝 C.correction, z ∈ C.right_inverse.range → g (f z) = z := by
  obtain ⟨η,hη,hBounds⟩ := I.exists_smoothRightInverse_radius L R ψ B hδ
  have hDecay : Tendsto (fun ℓ : ℝ ↦ (2*I.inverse_bound*K)*Real.exp (-(rate*ℓ)))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hRate)).const_mul (2*I.inverse_bound*K)
  filter_upwards [hDecay.eventually_lt_const hη] with ℓ hSmall C
  let f := C.tube_data.tube.spatialOffsetSection (background ℓ)
    I.whole_data.domain I.whole_data.domain_isOpen G F
    C.tube_data.principal_smooth C.tube_data.residual_smooth C.offset
  change ∃ g : Target → Source ℓ, ContDiffAt ℝ ∞ g 0 ∧ _
  have hx : C.correction ∈ ball (0 : Source ℓ) η :=
    mem_ball_zero_iff.mpr (C.correction_norm.trans_lt hSmall)
  have hField := ((hBounds ℓ C.tube_data).2 C.right_inverse C.inverse_eq
    C.inverse_norm C.offset).2 C.correction hx
  have hSmooth : ContDiffAt ℝ ∞ f C.correction := by
    have hs := (C.tube_data.tube.spatialSection_smooth (background ℓ)
      I.whole_data.domain I.whole_data.domain_isOpen G F
      C.tube_data.principal_smooth C.tube_data.residual_smooth
      C.tube_data.background_mem).contDiffAt
      (C.tube_data.tube.region_isOpen.mem_nhds C.correction_region)
    exact contDiffAt_const.add hs
  have hZero : f C.correction = 0 := C.equation_zero
  obtain ⟨g,hgSmooth,hgZero,hgDerivative,hgRange,hgRight,hgLeft⟩ :=
    GluingSmoothInverse.exists_smooth_sliceInverse f C.right_inverse C.correction_range
      hSmooth (lt_of_le_of_lt hField.1 (by norm_num))
  rw [hZero] at hgSmooth hgZero hgDerivative hgRight
  refine ⟨g,hgSmooth,hgZero,hgDerivative,?_,hgRange,?_,hgLeft⟩
  · rw [hgDerivative.fderiv]
    exact hField.2.2.1
  · have hgRegion : ∀ᶠ y in 𝓝 (0 : Target), g y ∈ C.tube_data.tube.region := by
      apply hgSmooth.continuousAt.preimage_mem_nhds
      exact C.tube_data.tube.region_isOpen.mem_nhds (hgZero.symm ▸ C.correction_region)
    exact hgRegion.and hgRight

/-- The actual corrected zero is isolated in the original Newton range.
This is a local statement about the fixed-neck completed equation. -/
theorem TrineHeightGluingInverseFamily.eventually_zero_locallyUniqueInRange
    (hδ : 0 ≤ δ) {rate K ρ : ℝ} (hRate : 0 < rate) :
    ∀ᶠ ℓ in atTop,
      ∀ C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ,
      ∀ᶠ z in 𝓝 C.correction, z ∈ C.right_inverse.range →
        C.tube_data.tube.spatialOffsetSection (background ℓ)
          I.whole_data.domain I.whole_data.domain_isOpen G F
          C.tube_data.principal_smooth C.tube_data.residual_smooth C.offset z = 0 →
        z = C.correction := by
  filter_upwards [I.eventually_smoothSliceInverse L R ψ B hδ hRate (K := K) (ρ := ρ)]
    with ℓ hℓ C
  obtain ⟨g,_,hgZero,_,_,_,_,hgLeft⟩ := hℓ C
  filter_upwards [hgLeft] with z hz hRange hZero
  have hleft := hz hRange
  rw [hZero,hgZero] at hleft
  exact hleft.symm

end JainFirst.Pairwise.TrineAmbient
