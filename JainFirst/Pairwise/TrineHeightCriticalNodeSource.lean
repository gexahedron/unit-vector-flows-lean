module

public import JainFirst.Pairwise.TrineHeightCriticalChartTransportStrip
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.StripCore
import all JainFirst.StripBubble2Native
import all JainFirst.StripBubble3Boundary
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Actual source regularity for first-exit confinement

The original compactified strip map is continuous on the whole complex
plane. Unit boundary coordinates are smooth up to the selected edge and
give the actual time-dependent homogeneous equation within the closed
half-plane. These facts produce the source hypotheses of the chart window.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Continuity of the literal complex-source extension follows from the
given compactified strip map and its actual compactification parameters. -/
theorem Strip.complexMap_continuous (u : Strip D input output) :
    Continuous u.complexMap :=
  u.map.continuous.comp ((continuous_stripParameter.comp continuous_re).prodMk
    (continuous_projIcc.comp continuous_im))

/-- Unit coordinates preserve all source derivatives up to the selected
closed strip edge, on the full unit half-disc. -/
theorem Strip.boundaryAffine_unit_smooth (u : Strip D input output)
    (upper : Bool) (s : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u.complexMap ∘ boundaryAffine upper s 1)
      (boundaryHalfPlane ∩ ball 0 1) := by
  have hg : ContDiff ℝ ∞ (boundaryAffine upper s 1) := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  exact u.complexMap_smooth.comp (contMDiffOn_iff_contDiffOn.2 hg.contDiffOn)
    (fun z hz ↦ boundaryAffine_mem_strip upper s zero_le_one (by norm_num)
      ⟨hz.1, ball_subset_closedBall hz.2⟩)

/-- The native zero-Hamiltonian equation in either boundary coordinate
uses the original structure at its actual time, including the real edge. -/
theorem Strip.boundaryAffine_unit_equationWithin (u : Strip D input output)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) (upper : Bool) (s : ℝ)
    {z : ℂ} (hz : z ∈ boundaryHalfPlane ∩ ball 0 1) :
    mfderivWithin 𝓘(ℝ, ℂ) I (u.complexMap ∘ boundaryAffine upper s 1)
        boundaryHalfPlane z Complex.I =
      (D.complexStructure.freezeSmooth (if upper then 1 - z.im else z.im))
        (u.complexMap (boundaryAffine upper s 1 z))
        (mfderivWithin 𝓘(ℝ, ℂ) I (u.complexMap ∘ boundaryAffine upper s 1)
          boundaryHalfPlane z (1 : ℂ)) := by
  let S := boundaryHalfPlane ∩ ball (0 : ℂ) 1
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hm : MapsTo (boundaryAffine upper s 1) S complexStrip := fun y hy ↦
    boundaryAffine_mem_strip upper s zero_le_one (by norm_num)
      ⟨hy.1, ball_subset_closedBall hy.2⟩
  have h := u.complexMap_comp_equationWithin hH hz (hS z hz) hm
    (hasDerivAt_boundaryAffine upper s 1 z).differentiableAt
  have htime : (boundaryAffine upper s 1 z).im = if upper then 1 - z.im else z.im := by
    cases upper <;> simp [boundaryAffine]
  simpa only [S, mfderivWithin_inter (isOpen_ball.mem_nhds hz.2), htime, Function.comp_apply] using h

end JainFirst.Floer
