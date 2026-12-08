module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredValueCoreEstimate
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData

/-! Extend the actual measured core value bound to the literal source
completion, by density in exactly the chosen measured norm. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscNonlinear

open Floer NativeInterface.V2 TrineFace DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One bound on the value CLM in the actual conformal measured
completion. No scale-uniform comparison with the flat raw norm is
used, and no replacement of a native chart or plane is made. -/
theorem exists_uniform_conformalRetainedDiscSection_physicalValue_norm :
    ∃ B > (0 : ℝ), ∀ {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      [MetricSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞ω) M]
      {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
      {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq,M)}
      {δ : ℝ} (_hδ : 0 ≤ δ)
      {side : Bool} {node ε : ℝ}
      (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε),
      ‖Q.physicalValue‖ ≤ B := by
  obtain ⟨B,hB,hCore⟩ := exists_enorm_le_measured_faceCoreJet (E := E)
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  refine ⟨(B : ℝ),hB',?_⟩
  intro H M _ I _ _ _ form L₀ L₁ A x lower upper centre δ hδ side node ε Q
  apply operator_norm_le_of_original_completedTraceCore δ Q.native.chart.planes
    Q.sourceEquiv Q.physicalValue hB'.le
  intro v hv
  obtain ⟨ξ,hξ,_,_,hJet⟩ := hv
  let g := originalDiscNeckCoreJets side node ε δ ξ
  let μ := faceConformalMeasure side node ε
  let u := Q.sourceEquiv v
  have hJ : (Q.measuredJets u : Point → E × E × E) =ᵐ[μ] g :=
    originalDiscNeckCoreJets_readback_ae side node Q.scale_pos δ Q.native.chart.planes v ξ hJet
  have hFin : eLpNorm g 4 μ ≠ (⊤ : ℝ≥0∞) := by
    rw [← eLpNorm_congr_ae hJ]
    exact Lp.eLpNorm_ne_top (Q.measuredJets u)
  have hNorm : (eLpNorm g 4 μ).toReal = ‖u‖ := by
    rw [← eLpNorm_congr_ae hJ]
    exact (Lp.norm_def (Q.measuredJets u)).symm.trans (Q.measuredJets_norm u)
  change ‖Q.physicalValue u‖ ≤ (B : ℝ)*‖u‖
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hB'.le (norm_nonneg _))).2
  intro z
  have hVal : Q.physicalValue u z = ξ z.val := by
    change Q.native.tube.value (Q.sourceEquiv.symm (Q.sourceEquiv v)) z = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Q.native.tube.value_smooth ξ v hξ hJet z
  change ‖Q.physicalValue u z‖ ≤ (B : ℝ)*‖u‖
  rw [hVal]
  have hP := hCore side node ε Q.scale_pos δ hδ ξ (hξ.of_le (by simp)) z.val z.property
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hFin) hP
  simpa only [toReal_eNorm,ENNReal.toReal_mul,ENNReal.coe_toReal,hNorm] using hR

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_uniform_conformalRetainedDiscSection_physicalValue_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniform_conformalRetainedDiscSection_physicalValue_norm

end JainFirst.Unconditional.DiscNonlinear
