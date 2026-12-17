module

public import JainFirst.Pairwise.TrineHeightGluingInverse
public import JainFirst.Pairwise.TrineHeightGluingOffsetUniform
public import JainFirst.Pairwise.TrineHeightGluingNonlinearNewton

/-!
# Actual weak corrections of the original weighted spatial splice

The actual whole-strip inverse, the restored exponential offset, and the
uniform nonlinear estimates belong to one retained family of physical
tubes. Newton's theorem therefore supplies a correction in the original
moving-trace completion. Its norm decays exponentially with the neck,
and it is unique on the fixed source ball in the chosen inverse range.
The resulting coordinate value satisfies the weak Cauchy--Riemann
equation. Smooth finite-energy recovery and coherent gluing collars are
separate conclusions.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "μ" => (volume.restrict openStrip : Measure Point)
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

/-- A corrected actual tube, with all witnesses of the original
completed equation retained. Its uniqueness is stated in the chosen
right-inverse range, not on the translation quotient. -/
structure TrineHeightGluingCorrectionData (rate K ρ ℓ : ℝ) where
  tube_data : Packet ℓ
  right_inverse : Target →L[ℝ] Source ℓ
  inverse_eq : (tube_data.tube.spatialLinearization (background ℓ)
    I.whole_data.domain I.whole_data.domain_isOpen G F
    tube_data.principal_smooth tube_data.residual_smooth).comp right_inverse =
      ContinuousLinearMap.id ℝ Target
  inverse_norm : ‖right_inverse‖ ≤ I.inverse_bound
  offset : Target
  offset_eq : (offset : Point → Fibre) =ᵐ[μ]
    (fun z ↦ Real.exp (δ*|z.1|) • F (background ℓ z,0))
  offset_norm : ‖offset‖ ≤ K*Real.exp (-(rate*ℓ))
  correction : Source ℓ
  correction_mem : correction ∈ closedBall (0 : Source ℓ) ρ
  correction_region : correction ∈ tube_data.tube.region
  correction_range : correction ∈ right_inverse.range
  equation_zero : tube_data.tube.spatialOffsetSection (background ℓ)
    I.whole_data.domain I.whole_data.domain_isOpen G F
    tube_data.principal_smooth tube_data.residual_smooth offset correction = 0
  norm_by_offset : ‖correction‖ ≤ 2*I.inverse_bound*‖offset‖
  correction_norm : ‖correction‖ ≤ (2*I.inverse_bound*K)*Real.exp (-(rate*ℓ))
  unique_in_range : ∀ y ∈ closedBall (0 : Source ℓ) ρ, y ∈ right_inverse.range →
    tube_data.tube.spatialOffsetSection (background ℓ)
      I.whole_data.domain I.whole_data.domain_isOpen G F
      tube_data.principal_smooth tube_data.residual_smooth offset y = 0 → y = correction
  weak_equation : IsWeakCauchyRiemannOn 4 JainFirst.Native.StripAnalysis.complexClosedStrip
    (fun z w ↦ G (background ℓ (z.re,z.im),w))
    (fun z w ↦ -F (background ℓ (z.re,z.im),w))
    (fun z ↦ tube_data.tube.fullBoundedValue correction (z.re,z.im))

/-- An actual uniform offset estimate closes the Newton smallness
condition at all sufficiently large necks. No inverse, Morrey bound,
nonlinear radius, or commutator estimate is supplied to this consumer. -/
theorem TrineHeightGluingInverseFamily.exists_weakCorrections
    (hδ : 0 ≤ δ) (rate : ℝ) (hrate : 0 < rate) (K : ℝ)
    (hOffsets : ∀ᶠ ℓ : ℝ in atTop, ∀ _Z : Packet ℓ,
      ∃ e : Target, (e : Point → Fibre) =ᵐ[μ]
        (fun z ↦ Real.exp (δ*|z.1|) • F (background ℓ z,0)) ∧
        ‖e‖ ≤ K*Real.exp (-(rate*ℓ))) :
    ∃ ρ > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
      Nonempty (TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) := by
  obtain ⟨ρ,hρ,hNewton⟩ := exists_trineGluing_nativeNewton_radius
    L.component R.component ψ B I.left_alignment I.right_alignment I.middle_data
    I.whole_data I.radius I.neighbourhood I.chart_radius hδ I.radius_pos
    I.inverse_bound I.inverse_bound_pos.le
  have hExp : Tendsto (fun ℓ : ℝ ↦ Real.exp (-(rate*ℓ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate)
  have hLimit : Tendsto (fun ℓ : ℝ ↦ I.inverse_bound*(K*Real.exp (-(rate*ℓ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (hExp.const_mul K).const_mul I.inverse_bound
  have hSmall : ∀ᶠ ℓ : ℝ in atTop,
      I.inverse_bound*(K*Real.exp (-(rate*ℓ))) ≤ ρ/2 :=
    (hLimit.eventually (gt_mem_nhds (half_pos hρ))).mono fun _ h ↦ h.le
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [I.eventual_inverse,hOffsets,hSmall] with ℓ hInverse hOffset hSmallℓ
  obtain ⟨Z⟩ := hInverse.1
  obtain ⟨Q,hQ,hQNorm⟩ := hInverse.2 Z
  obtain ⟨e,he,hENorm⟩ := hOffset Z
  have hSize : I.inverse_bound*‖e‖ ≤ ρ/2 :=
    (mul_le_mul_of_nonneg_left hENorm I.inverse_bound_pos.le).trans hSmallℓ
  obtain ⟨x,hx,hRegion,hRange,hZero,hEstimate,hUnique,hWeak⟩ :=
    hNewton ℓ Z Q hQ hQNorm e he hSize
  refine ⟨{
    tube_data := Z
    right_inverse := Q
    inverse_eq := hQ
    inverse_norm := hQNorm
    offset := e
    offset_eq := he
    offset_norm := hENorm
    correction := x
    correction_mem := hx
    correction_region := hRegion
    correction_range := hRange
    equation_zero := hZero
    norm_by_offset := hEstimate
    correction_norm := ?_
    unique_in_range := hUnique
    weak_equation := hWeak }⟩
  calc
    ‖x‖ ≤ 2*I.inverse_bound*‖e‖ := hEstimate
    _ ≤ 2*I.inverse_bound*(K*Real.exp (-(rate*ℓ))) :=
      mul_le_mul_of_nonneg_left hENorm (mul_nonneg (by norm_num) I.inverse_bound_pos.le)
    _ = (2*I.inverse_bound*K)*Real.exp (-(rate*ℓ)) := by ring

end JainFirst.Pairwise.TrineAmbient
