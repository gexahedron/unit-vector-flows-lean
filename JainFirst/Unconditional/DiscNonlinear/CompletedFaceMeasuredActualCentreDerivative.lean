module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredEquation
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceWeakRegionReadback
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData

/-! The actual centre derivative of the measured section on the same
retained tube reads as the centre principal coefficient and the fibre
derivative of its physical zeroth coefficient. No auxiliary derivative
or replacement of the original native operator is required. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε
local notation "a" => faceSourceFactor side node ε

/-- The full native linearization on every measured source vector, in
the original same-S tube, derived from the realized section. -/
theorem derivative_ae_actual_scaled_slots
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 Q.native.tube.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 Q.native.tube.radius))
    (hBg : bg ∈ boundedCompositionDomain U)
    (hCoe : ∀ z ∈ openStrip, ∀ v ∈ ball (0 : E) Q.native.tube.radius,
      G (bg z,v) = Q.native.tube.pairPrincipalInFrame A z v ∧
      F (bg z,v) = Q.native.tube.pairZerothResidualInFrame A z v)
    (b : X) :
    (Q.derivative b : Point → E) =ᵐ[μa] fun z ↦
      ((Q.measuredJets b) z).2.1 + G (bg z,0) ((Q.measuredJets b) z).2.2 +
        a z • fderiv ℝ (fun v : E ↦ F (bg z,v)) 0 ((Q.measuredJets b) z).1 := by
  obtain ⟨_, _, _, _, ho, hc, _⟩ := Q.native.realized
  have h0 := hc Q.native.zero_core
  let e := Q.native.chart.sectionMap 0
  have he : (e : Point → E) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) • F (bg z,0) := by
    have hJet : ((0 : StripW1p δ Q.native.chart.planes 4).val : Point → E × E × E) =ᵐ[μ] 0 :=
      Lp.coeFn_zero (E × E × E) 4 μ
    filter_upwards [Q.native.weak_section 0 h0,openStrip_ae,hJet] with z hz hStrip hJ
    have hv : Q.native.tube.fullBoundedValue (0 : StripW1p δ Q.native.chart.planes 4) z = 0 := by
      simp
    have hj : (0 : StripW1p δ Q.native.chart.planes 4).val z = (0 : E × E × E) := hJ
    have hs : ((0 : StripW1p δ Q.native.chart.planes 4).val z).2.1 = 0 :=
      congrArg (fun v : E × E × E ↦ v.2.1) hj
    have ht : ((0 : StripW1p δ Q.native.chart.planes 4).val z).2.2 = 0 :=
      congrArg (fun v : E × E × E ↦ v.2.2) hj
    rw [hv,hs,ht] at hz
    simp only [map_zero,zero_add] at hz
    exact hz.trans (congrArg (fun v : E ↦ Real.exp (δ * |z.1|) • v)
      (hCoe z hStrip 0 (mem_ball_self Q.native.tube.radius_pos)).2.symm)
  have heq : Q.native.chart.sectionMap =ᶠ[𝓝 (0 : StripW1p δ Q.native.chart.planes 4)]
      Q.native.tube.spatialOffsetSection bg U hU G F hG hF e := by
    filter_upwards [ho.mem_nhds (hc Q.native.zero_core)] with v hv
    have hTube : v ∈ Q.native.tube.region := by rwa [Q.native.region_eq]
    apply Lp.ext
    exact (Q.native.weak_section v hv).trans
      (Q.native.tube.spatialOffsetSection_ae_original_pair_coefficients A
        bg U hU G F hG hF hBg hCoe e he v hTube).symm
  have hOuter := Q.native.tube.spatialOffsetSection_hasFDerivAt_zero bg U hU G F hG hF e hBg
  have hLin := Q.native.linearization_eq.unique (hOuter.congr_of_eventuallyEq heq)
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact side node Q.scale_pos]
    exact withDensity_absolutelyContinuous _ _
  let x₀ := Q.sourceEquiv.symm b
  have hOld := (Q.native.tube.spatialLinearization_ae bg U hU G F hG hF hBg x₀).filter_mono
    hAC.ae_le
  have hMeas := faceMeasuredResidualEquiv_ae side node Q.scale_pos (Q.native.linearization x₀)
  change (Q.derivative b : Point → E) =ᵐ[μa] _ at hMeas
  rw [hLin] at hMeas
  have hJets := faceConformalMeasuredJetReadback_ae side node Q.scale_pos δ Q.native.chart.planes x₀
  change (Q.measuredJets (Q.sourceEquiv (Q.sourceEquiv.symm b)) : Point → E × E × E) =ᵐ[μa] _ at hJets
  rw [Q.sourceEquiv.apply_symm_apply b] at hJets
  filter_upwards [hMeas,hOld,hJets] with z hz hOldz hJz
  rw [hz,hOldz,hJz]
  simp only [smul_add,map_smul]

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.derivative_ae_actual_scaled_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.derivative_ae_actual_scaled_slots
