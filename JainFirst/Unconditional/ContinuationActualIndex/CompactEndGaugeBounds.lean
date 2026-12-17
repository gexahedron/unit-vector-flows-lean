module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTailExtension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Uniform first-order bounds for the full compact end-gauge interpolation

Only the two original paths on the closed width are used. Their C1 extensions
take values in the Banach space of endomorphisms; no invertibility of an
extension outside the width is asserted or needed. Compactness bounds the
extensions on a fixed square, while the auxiliary source clock has a globally
bounded derivative. The actual field and its derivative agree on the open
strip with the resulting globally C1 field.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

private def compactClock (z : Point) : Point := (Real.smoothTransition z.1, z.2)

private theorem compactClock_contDiff : ContDiff ℝ 1 compactClock :=
  (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd

/-- Compactness controls the clock derivative on its transition interval;
its two constant tails contribute exactly zero. -/
private theorem exists_transition_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖fderiv ℝ Real.smoothTransition s‖ ≤ C := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact Width).exists_bound_of_continuousOn
    (hc.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro s
  by_cases hs : s < 0
  · have heq : Real.smoothTransition =ᶠ[𝓝 s] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      exact Real.smoothTransition.zero_of_nonpos hr.le
    have hd : fderiv ℝ Real.smoothTransition s = 0 := by
      simpa using heq.fderiv_eq (𝕜 := ℝ)
    rw [hd, norm_zero]
    exact le_max_right _ _
  by_cases ht : 1 < s
  · have heq : Real.smoothTransition =ᶠ[𝓝 s] (fun _ : ℝ ↦ (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact Real.smoothTransition.one_of_one_le hr.le
    have hd : fderiv ℝ Real.smoothTransition s = 0 := by
      simpa using heq.fderiv_eq (𝕜 := ℝ)
    rw [hd, norm_zero]
    exact le_max_right _ _
  exact (hB s ⟨le_of_not_gt hs, le_of_not_gt ht⟩).trans (le_max_left _ _)

private theorem exists_compactClock_fderiv_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : Point, ‖fderiv ℝ compactClock z‖ ≤ D := by
  obtain ⟨C, hC, hBound⟩ := exists_transition_fderiv_bound
  refine ⟨C + 1, by linarith, ?_⟩
  intro z
  have hχ : DifferentiableAt ℝ Real.smoothTransition z.1 :=
    (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).differentiable
      one_ne_zero z.1
  have hχfst : DifferentiableAt ℝ (fun p : Point ↦ Real.smoothTransition p.1) z :=
    hχ.comp z differentiableAt_fst
  change ‖fderiv ℝ (fun p : Point ↦ (Real.smoothTransition p.1, p.2)) z‖ ≤ C + 1
  rw [hχfst.fderiv_prodMk differentiableAt_snd, fderiv_snd,
    ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  apply max_le
  · have he : fderiv ℝ (fun p : Point ↦ Real.smoothTransition p.1) z =
        (fderiv ℝ Real.smoothTransition z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
      simpa only [Function.comp_def, fderiv_fst] using
        (fderiv_comp z hχ (differentiableAt_fst : DifferentiableAt ℝ (Prod.fst : Point → ℝ) z))
    rw [he]
    calc
      ‖(fderiv ℝ Real.smoothTransition z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)‖
          ≤ ‖fderiv ℝ Real.smoothTransition z.1‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul (hBound z.1) (ContinuousLinearMap.norm_fst_le ..)
        (norm_nonneg _) hC
      _ ≤ C + 1 := by linarith
  · exact (ContinuousLinearMap.norm_snd_le ..).trans (by linarith)

/-- A globally C1 field restricted through the bounded source clock has a
uniform first-order bound on the infinite open strip. -/
private theorem exists_compactClock_composition_bound
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Point → Y) (hF : ContDiff ℝ 1 F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ {z : Point | z.2 ∈ Ioo (0 : ℝ) 1},
      ‖(F ∘ compactClock) z‖ + ‖fderiv ℝ (F ∘ compactClock) z‖ ≤ M := by
  let K : Set Point := Width ×ˢ Width
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨D, hD, hClock⟩ := exists_compactClock_fderiv_bound
  let B₀ := max B 0
  let C₀ := max C 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  refine ⟨B₀ + C₀ * D, add_nonneg hB₀ (mul_nonneg hC₀ hD), ?_⟩
  intro z hz
  have hzK : compactClock z ∈ K :=
    ⟨⟨Real.smoothTransition.nonneg z.1, Real.smoothTransition.le_one z.1⟩,
      hz.1.le, hz.2.le⟩
  have hv : ‖F (compactClock z)‖ ≤ B₀ :=
    (hB _ hzK).trans (le_max_left _ _)
  have hd : ‖fderiv ℝ F (compactClock z)‖ ≤ C₀ :=
    (hC _ hzK).trans (le_max_left _ _)
  apply add_le_add hv
  rw [fderiv_comp z (hF.differentiable one_ne_zero _) (compactClock_contDiff.differentiable one_ne_zero _)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hd (hClock z) (norm_nonneg _) hC₀)

/-- Agreement on the actual open strip transfers ordinary derivatives,
without imposing any condition on the field outside that strip. -/
private theorem exists_bound_of_eqOn_compactClock
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A F : Point → Y) (hF : ContDiff ℝ 1 F)
    (heq : EqOn (F ∘ compactClock) A {z : Point | z.2 ∈ Ioo (0 : ℝ) 1}) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ {z : Point | z.2 ∈ Ioo (0 : ℝ) 1}, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ M := by
  obtain ⟨M, hM, hBound⟩ := exists_compactClock_composition_bound F hF
  refine ⟨M, hM, ?_⟩
  intro z hz
  have hn : (F ∘ compactClock) =ᶠ[𝓝 z] A := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
    exact heq hw
  have hv : (F ∘ compactClock) z = A z := heq hz
  have hd : fderiv ℝ (F ∘ compactClock) z = fderiv ℝ A z :=
    hn.fderiv_eq (𝕜 := ℝ)
  calc
    ‖A z‖ + ‖fderiv ℝ A z‖ =
        ‖(F ∘ compactClock) z‖ + ‖fderiv ℝ (F ∘ compactClock) z‖ :=
      congrArg₂ (fun x y : ℝ ↦ x + y) (congrArg norm hv.symm) (congrArg norm hd.symm)
    _ ≤ M := hBound z hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Both complete original end paths give a uniform value and ordinary
first-derivative bound for the actual interpolating endomorphism field.
No boundedness premise, spectral gap or uniform-neck hypothesis is used. -/
theorem exists_map_firstDerivative_bound
    (g : Bool → ℝ → E ≃L[ℝ] E)
    (hg : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).toContinuousLinearMap) Width) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ {z : Point | z.2 ∈ Ioo (0 : ℝ) 1},
      ‖map g z‖ + ‖fderiv ℝ (map g) z‖ ≤ M := by
  obtain ⟨fm, hfm, hem, _⟩ := exists_contDiffOne_eqOn_closedInterval
    ((hg false).of_le (by simp))
  obtain ⟨fp, hfp, hep, _⟩ := exists_contDiffOne_eqOn_closedInterval
    ((hg true).of_le (by simp))
  let F : Point → E →L[ℝ] E := fun p ↦
    (fm ((1 - p.1) * p.2)).comp (fp (p.1 * p.2))
  have hF : ContDiff ℝ 1 F :=
    (hfm.comp ((contDiff_const.sub contDiff_fst).mul contDiff_snd)).clm_comp
      (hfp.comp (contDiff_fst.mul contDiff_snd))
  apply exists_bound_of_eqOn_compactClock (map g) F hF
  intro z hz
  have hw : z.2 ∈ Width := ⟨hz.1.le, hz.2.le⟩
  change (fm (leftTime z)).comp (fp (rightTime z)) =
    ((g false (leftTime z)).toContinuousLinearMap).comp
      (g true (rightTime z)).toContinuousLinearMap
  rw [hem (leftTime_mem z hw), hep (rightTime_mem z hw)]

/-- The literal inverse has the same genuine first-order bound. Its two
inverse paths are composed in the reverse order, with the same times. -/
theorem exists_invMap_firstDerivative_bound
    (g : Bool → ℝ → E ≃L[ℝ] E)
    (hg : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).symm.toContinuousLinearMap) Width) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ {z : Point | z.2 ∈ Ioo (0 : ℝ) 1},
      ‖invMap g z‖ + ‖fderiv ℝ (invMap g) z‖ ≤ M := by
  obtain ⟨fm, hfm, hem, _⟩ := exists_contDiffOne_eqOn_closedInterval
    ((hg false).of_le (by simp))
  obtain ⟨fp, hfp, hep, _⟩ := exists_contDiffOne_eqOn_closedInterval
    ((hg true).of_le (by simp))
  let F : Point → E →L[ℝ] E := fun p ↦
    (fp (p.1 * p.2)).comp (fm ((1 - p.1) * p.2))
  have hF : ContDiff ℝ 1 F :=
    (hfp.comp (contDiff_fst.mul contDiff_snd)).clm_comp
      (hfm.comp ((contDiff_const.sub contDiff_fst).mul contDiff_snd))
  apply exists_bound_of_eqOn_compactClock (invMap g) F hF
  intro z hz
  have hw : z.2 ∈ Width := ⟨hz.1.le, hz.2.le⟩
  change (fp (rightTime z)).comp (fm (leftTime z)) =
    ((g true (rightTime z)).symm.toContinuousLinearMap).comp
      (g false (leftTime z)).symm.toContinuousLinearMap
  rw [hep (rightTime_mem z hw), hem (leftTime_mem z hw)]

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
