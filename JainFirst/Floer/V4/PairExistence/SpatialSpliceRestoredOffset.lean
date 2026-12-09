module

public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4

/-! Compare the genuine middle-chart residual to its physical tube
frame, in the same native growing L4 target. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A uniform inverse fibre-frame bound transfers the sharp pregluing
estimate to the actual offset term used by the completed section. -/
theorem exists_spatialSplice_restored_offset
    (J : E → E →L[ℝ] E) (η : Point → E) (δ : ℝ)
    (e : StripLp (E := E) 4)
    (he : (e : Point → E) =ᵐ[ν] weightedChartPreglueResidual J η δ)
    (F : Point → E) (hF : ContinuousOn F openStrip)
    (B : Point → E →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ z ∈ chordPreglueWindow, ‖B z‖ ≤ M)
    (hMid : ∀ z ∈ chordPreglueWindow,
      F z = B z (chartPreglueJetMap J (η z,fderiv ℝ η z (1,0),fderiv ℝ η z (0,1))))
    (hOuter : ∀ z ∈ openStrip, z ∉ chordPreglueWindow → F z = 0) :
    ∃ e' : StripLp (E := E) 4,
      (e' : Point → E) =ᵐ[ν] (fun z ↦ Real.exp (δ*|z.1|) • F z) ∧ ‖e'‖ ≤ M*‖e‖ := by
  let f (z : Point) := Real.exp (δ*|z.1|) • F z
  have hCont : ContinuousOn f openStrip := by
    have h : Continuous (fun z : Point ↦ Real.exp (δ*|z.1|)) := by fun_prop
    exact h.continuousOn.smul hF
  have ho : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hBound : ∀ᵐ z ∂ν, ‖f z‖ ≤ M*‖e z‖ := by
    filter_upwards [he,ae_restrict_mem ho] with z hz hzOpen
    by_cases h : z ∈ chordPreglueWindow
    · rw [hz,weightedChartPreglueResidual,indicator_of_mem h]
      change ‖Real.exp (δ*|z.1|) • F z‖ ≤ _
      rw [hMid z h,← map_smul]
      exact ((B z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB z h) (norm_nonneg _))
    · simp only [f,hOuter z hzOpen h,smul_zero,norm_zero]
      exact mul_nonneg hM (norm_nonneg _)
  have hMem := ((Lp.memLp e).norm.const_mul M).of_le (hCont.aestronglyMeasurable ho) (by
    filter_upwards [hBound] with z hz
    exact hz.trans (le_abs_self _))
  refine ⟨hMem.toLp f,hMem.coeFn_toLp,?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hMem.coeFn_toLp,hBound] with z h₀ h₁
  rwa [h₀]

end JainFirst.Floer.V4
