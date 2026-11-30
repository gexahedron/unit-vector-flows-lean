module

public import JainFirst.NativeInterface.V2.AffineSpliceMargin
public import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceMargin

/-! Compact sets in either fixed component eventually lie in the actual strict-margin cut. -/

public noncomputable section

open Complex Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

variable {p c : ℕ}

private theorem cutCenter_continuous (d : Domain p) (a : Fin p) : Continuous (cutCenter d a) := by
  unfold cutCenter
  exact continuous_const.add (continuous_id.mul continuous_const)

private theorem innerRadiusWithMargin_continuous (d : Domain p) (a : Fin p) :
    Continuous (innerRadiusWithMargin d a) := by
  unfold innerRadiusWithMargin innerRadius
  exact (continuous_id.mul continuous_const).add (continuous_id.mul continuous_const)

private theorem outerRadius_continuous (d : Domain p) (a : Fin p) : Continuous (outerRadius d a) := by
  unfold outerRadius innerRadius
  exact (continuous_id.mul continuous_const).add continuous_const

/-- Every compact in the root punctured surface lies wholly in the repaired
root cut when the scale is small. -/
theorem eventually_compact_subset_parentCutWithMargin (d : Domain p) (a : Fin p)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ d.surface) :
    ∀ᶠ r in 𝓝 (0 : ℝ), K ⊆ parentCutWithMargin d a r := by
  have hC : Continuous (fun q : ℝ × ℂ ↦ (cutCenter d a q.1 : ℂ)) :=
    continuous_ofReal.comp ((cutCenter_continuous d a).comp continuous_fst)
  have hI : Continuous (fun q : ℝ × ℂ ↦ innerRadiusWithMargin d a q.1) :=
    (innerRadiusWithMargin_continuous d a).comp continuous_fst
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ K,
      innerRadiusWithMargin d a r < ‖outputHalfPlaneCoordinate d z - (cutCenter d a r : ℂ)‖ := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hW := contDiffAt_outputHalfPlaneCoordinate (d := fun _ : ℝ × ℂ ↦ d) (z := Prod.snd)
      (x := ((0 : ℝ),z)) contDiffAt_const contDiffAt_snd (hKD hz)
    apply hI.continuousAt.eventually_lt (hW.continuousAt.sub hC.continuousAt).norm
    change innerRadiusWithMargin d a 0 < ‖outputHalfPlaneCoordinate d z - (cutCenter d a 0 : ℂ)‖
    simp only [innerRadiusWithMargin_zero, cutCenter, zero_mul, add_zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark d (hKD hz) a))
  filter_upwards [h] with r hr z hz
  exact ⟨hKD hz, hr z hz⟩

/-- Every compact in the child punctured surface lies wholly in the actual
outer cut when the positive scale is small. -/
theorem eventually_compact_subset_childCut (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ e.surface) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ hr : 0 < r, K ⊆ childCut d e a hc r hr := by
  have hC : Continuous (fun q : ℝ × ℂ ↦ (cutCenter d a q.1 : ℂ)) :=
    continuous_ofReal.comp ((cutCenter_continuous d a).comp continuous_fst)
  have hO : Continuous (fun q : ℝ × ℂ ↦ outerRadius d a q.1) :=
    (outerRadius_continuous d a).comp continuous_fst
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ K,
      ‖signedChildUpper d e a hc r z - (cutCenter d a r : ℂ)‖ < outerRadius d a r ∧
        signedChildUpper d e a hc r z + Complex.I ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hW := contDiffAt_signedChildUpper (d := fun _ : ℝ × ℂ ↦ d) (e := fun _ : ℝ × ℂ ↦ e)
      (r := Prod.fst) (z := Prod.snd) (x := ((0 : ℝ),z)) contDiffAt_const contDiffAt_const
      contDiffAt_fst contDiffAt_snd (hKD hz) a hc
    have hz0 : z ∈ signedChildCut d e a hc 0 := by
      rw [signedChildCut_zero]
      exact hKD hz
    exact (((hW.continuousAt.sub hC.continuousAt).norm).eventually_lt hO.continuousAt hz0.2.1).and
      ((hW.continuousAt.add continuousAt_const).eventually_ne hz0.2.2)
  filter_upwards [h] with r hmin hr z hz
  rw [← signedChildCut_eq_childCut d e a hc r hr]
  exact ⟨hKD hz, hmin z hz⟩

end JainFirst.NativeInterface.V2.MarkedAffineSplice
