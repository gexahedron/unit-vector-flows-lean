module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffCommutator

/-! Bounds for the exact physical cutoff in the prescribed measured
norms. The conformal factor is taken from the row, not estimated by a
scale-dependent equivalence norm. Off the actual transition the previous
exact zero statement applies. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_scaledCutoffCoefficient_le {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (D : Point →L[ℝ] ℝ) {e : Point} (he : ‖e‖ = 1) :
    ‖α * D e‖ ≤ ‖D‖ := by
  rw [norm_mul,Real.norm_of_nonneg hα]
  exact (mul_le_of_le_one_left (norm_nonneg _) hα₁).trans
    (by simpa only [he,mul_one] using D.le_opNorm e)

theorem norm_scaled_cutoff_slots_le {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (c : ℝ) (D : Point →L[ℝ] ℝ) (j : E × E × E) :
    ‖(c • j.1, c • j.2.1 + (α * D (1,0)) • j.1,
      c • j.2.2 + (α * D (0,1)) • j.1)‖ ≤ (‖c‖ + ‖D‖) * ‖j‖ := by
  have h₀ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have hₛ : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
  have hₜ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have hval (w : E) (hw : ‖w‖ ≤ ‖j‖) : ‖c • w‖ ≤ ‖c‖ * ‖j‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have hcor (e : Point) (he : ‖e‖ = 1) : ‖(α * D e) • j.1‖ ≤ ‖D‖ * ‖j‖ := by
    rw [norm_smul]
    exact mul_le_mul (norm_scaledCutoffCoefficient_le hα hα₁ D he) h₀ (norm_nonneg _) (norm_nonneg _)
  refine norm_prod_le_iff.mpr ⟨(hval _ h₀).trans ?_,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hval _ hₛ) (hcor (1,0) (by simp)))
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hval _ hₜ) (hcor (0,1) (by simp)))

theorem norm_scaled_cutoff_commutator_symbol_le {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (D : Point →L[ℝ] ℝ) (J : E →L[ℝ] E) (v : E) :
    ‖(α * D (1,0)) • v + (α * D (0,1)) • J v‖ ≤
      (‖D‖ * (1 + ‖J‖)) * ‖v‖ := by
  have hs : ‖(α * D (1,0)) • v‖ ≤ ‖D‖ * ‖v‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (norm_scaledCutoffCoefficient_le hα hα₁ D (by simp)) (norm_nonneg _)
  have ht : ‖(α * D (0,1)) • J v‖ ≤ ‖D‖ * (‖J‖ * ‖v‖) := by
    rw [norm_smul]
    exact mul_le_mul (norm_scaledCutoffCoefficient_le hα hα₁ D (by simp))
      (J.le_opNorm v) (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add hs ht).trans_eq (by ring))

variable {H M Z : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε
local notation "a" => faceSourceFactor side node ε

/-- Uniform source estimate in the true conformal norm, not a bound
obtained by composing scale-dependent equivalences. -/
theorem norm_measuredCutoffSource_le (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) :
    ‖Q.measuredCutoffSource χ hχ hC‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC₀
  intro b
  rw [← Q.measuredJets_norm (Q.measuredCutoffSource χ hχ hC b),
    ← Q.measuredJets_norm b]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact side node Q.scale_pos]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [Q.measuredCutoffSource_ae χ hχ hC b,openStrip_ae.filter_mono hAC.ae_le]
    with z hz hStrip
  rw [hz]
  exact (norm_scaled_cutoff_slots_le (faceSourceFactor_pos side node Q.scale_pos z).le
    (faceSourceFactor_bounds side node Q.scale_pos z).2 (χ z) (fderiv ℝ χ z)
      ((Q.measuredJets b) z)).trans
    (mul_le_mul_of_nonneg_right (hC z hStrip) (norm_nonneg _))

variable [ProperSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

theorem norm_derivative_cutoff_commutator_ae
    (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 Q.native.tube.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 Q.native.tube.radius))
    (hBg : bg ∈ boundedCompositionDomain U)
    (hCoe : ∀ z ∈ openStrip, ∀ v ∈ ball (0 : E) Q.native.tube.radius,
      G (bg z,v) = Q.native.tube.pairPrincipalInFrame A z v ∧
      F (bg z,v) = Q.native.tube.pairZerothResidualInFrame A z v)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) (b : X) :
    ∀ᵐ z ∂μa,
      ‖Q.derivative (Q.measuredCutoffSource χ hχ hC b) z - χ z • Q.derivative b z‖ ≤
        (‖fderiv ℝ χ z‖ * (1 + ‖G (bg z,0)‖)) * ‖((Q.measuredJets b) z).1‖ := by
  filter_upwards [Q.derivative_cutoff_commutator_ae bg U hU G F hG hF hBg hCoe χ hχ hC b]
    with z hz
  rw [hz]
  exact norm_scaled_cutoff_commutator_symbol_le
    (faceSourceFactor_pos side node Q.scale_pos z).le (faceSourceFactor_bounds side node Q.scale_pos z).2
    (fderiv ℝ χ z) (G (bg z,0)) ((Q.measuredJets b) z).1

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_measuredCutoffSource_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_measuredCutoffSource_le

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_derivative_cutoff_commutator_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_derivative_cutoff_commutator_ae
