module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredCentreFlatten

/-! The exact finite zeroth coefficient is the original transported
centre representative, with its inverse square-root density factor.
The proof retains the literal cutoff support and actual conformal measure. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue TrineFace DiscResidual

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞ω) M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq,M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε

/-- Evaluating the already checked all-region formula at the native
zero state kills the actual zero source's value and both measured jets. -/
theorem equation_centre_ae_zeroth_of_actual_measured_coefficients {B : Type}
    (bg : Point → B) (G : B × E → E →L[ℝ] E) (Z : B × E → E)
    (hEq : ∀ d ∈ Q.region, (Q.equation d : Point → E) =ᵐ[μa] fun z ↦
      (Q.measuredJets d z).2.1 + G (bg z,Q.readValue d z) (Q.measuredJets d z).2.2 +
      Real.exp (δ * |z.1|) • Z (bg z,Q.readValue d z)) :
    (Q.equation 0 : Point → E) =ᵐ[μa]
      fun z ↦ Real.exp (δ * |z.1|) • Z (bg z,0) := by
  have hJ0 : (Q.measuredJets (0 : X) : Point → E × E × E) =ᵐ[μa] 0 := by
    have hz : Q.measuredJets (0 : X) = 0 := by
      change (faceConformalLpIsometry (E := E × E × E) side node Q.scale_pos).symm 0 = 0
      exact map_zero _
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  have hR00 : Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (0:X)) = 0 := by
    rw [Q.sourceEquiv.symm.map_zero,Q.native.tube.fullBoundedValue.map_zero]
  have hR0 (z : Point) : Q.readValue 0 z = 0 :=
    congrArg (fun v : Point →ᵇ E ↦ v z) hR00
  filter_upwards [hEq 0 Q.zero_mem_region,hJ0] with z h00 hj₀
  have hj : Q.measuredJets (0 : X) z = (0 : E × E × E) := hj₀
  have hs : (Q.measuredJets (0 : X) z).2.1 = 0 :=
    congrArg (fun j : E × E × E ↦ j.2.1) hj
  have ht : (Q.measuredJets (0 : X) z).2.2 = 0 :=
    congrArg (fun j : E × E × E ↦ j.2.2) hj
  rw [hR0 z,hs,ht] at h00
  simpa only [map_zero,zero_add] using h00

/-- Convert an exact measured representative of the original centre to
its compactly supported representative in the flat target. -/
theorem equation_centre_flatten_isometry_ae_indicator_of_measured
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M]
    (hω : form.IsNondegenerate) (disc : AttachedDisc x side)
    (hCentre : centre = compactifiedMap hω disc node Q.scale_pos)
    (g : Point → E) (hg : (Q.equation 0 : Point → E) =ᵐ[μa] g) :
    ((faceConformalLpIsometry side node Q.scale_pos (Q.equation 0) :
      StripLp (E := E) 4) : Point → E) =ᵐ[ν]
      (discCentreInsertionSupport side node).indicator
        (fun z ↦ (faceSqrtFactor side node ε z)⁻¹ • g z) := by
  let den (z : Point) : ℝ≥0∞ :=
    ENNReal.ofReal (conformalDensity ε (sideCoordinate side node z))
  have hDen : Measurable den :=
    (ENNReal.continuous_ofReal.comp
      ((contDiff_conformalDensity Q.scale_pos).continuous.comp
        (sideCoordinate_contDiff side node).continuous)).measurable
  have hn (z : Point) : den z ≠ 0 :=
    (ENNReal.ofReal_pos.2 (conformalDensity_pos Q.scale_pos (sideCoordinate side node z))).ne'
  have hRead := (Q.equation_centre_actual_readback.2).symm.trans hg
  rw [faceConformalMeasure_exact side node Q.scale_pos] at hRead
  have hRead' : ∀ᵐ z ∂ν, faceSourceFactor side node ε z •
      (Real.exp (δ*|z.1|) • Q.frame 0 z (stripResidual A (Q.map 0) z)) = g z :=
    ((ae_withDensity_iff hDen).1 hRead).mono fun z hz ↦ hz (hn z)
  filter_upwards [Q.equation_centre_flatten_isometry_ae_indicator hω disc hCentre,hRead']
    with z hz hcz
  by_cases h : z ∈ discCentreInsertionSupport side node
  · simp only [Set.indicator_of_mem h] at hz ⊢
    have hk : faceSqrtFactor side node ε z ≠ 0 :=
      (faceSqrtFactor_pos side node Q.scale_pos z).ne'
    have hs : (faceSqrtFactor side node ε z)^2 = faceSourceFactor side node ε z :=
      Real.sq_sqrt (faceSourceFactor_pos side node Q.scale_pos z).le
    have hm : (faceSqrtFactor side node ε z)⁻¹ * faceSourceFactor side node ε z =
        faceSqrtFactor side node ε z := by
      rw [← hs,pow_two,← mul_assoc,inv_mul_cancel₀ hk,one_mul]
    have hScale (v : E) : (faceSqrtFactor side node ε z)⁻¹ •
        (faceSourceFactor side node ε z • v) = faceSqrtFactor side node ε z • v := by
      rw [smul_smul,hm]
    rw [hz,← hcz,hScale]
  · simp only [Set.indicator_of_notMem h] at hz ⊢
    exact hz

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_centre_ae_zeroth_of_actual_measured_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equation_centre_ae_zeroth_of_actual_measured_coefficients

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_centre_flatten_isometry_ae_indicator_of_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equation_centre_flatten_isometry_ae_indicator_of_measured

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection
