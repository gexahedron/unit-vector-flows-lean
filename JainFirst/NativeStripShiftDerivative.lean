module

public import JainFirst.NativeStripShiftMass
public import JainFirst.StripBubble2Higher
import all JainFirst.StripBubble2Higher
import all JainFirst.StripCompactnessRescaling

/-! # The original embedded within derivative under longitudinal shifts -/

public noncomputable section

open Complex Filter Function Manifold Set
open scoped ContDiff Manifold

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {form : TauCeti.SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- A literal longitudinal translation preserves the domain-plane
identification of the full embedded derivative, including both edges. -/
theorem Strip.longitudinalShift_fderivWithin (u : Strip D input output)
    {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) 1 e) (a : ℝ)
    {z : ℂ} (hz : z ∈ complexStrip) :
    fderivWithin ℝ (e ∘ (u.longitudinalShift a).complexMap) complexStrip z =
      fderivWithin ℝ (e ∘ u.complexMap) complexStrip (z + (a : ℂ)) := by
  let f := e ∘ u.complexMap
  let g : ℂ → ℂ := fun w ↦ w + (a : ℂ)
  have hg : MapsTo g complexStrip complexStrip := by
    intro w hw
    have h : w.im ∈ Icc (0 : ℝ) 1 := hw
    simpa [g, complexStrip] using h
  have hfg : (e ∘ (u.longitudinalShift a).complexMap) = f ∘ g :=
    funext fun w ↦ congrArg e (u.longitudinalShift_complexMap a w)
  have hf : DifferentiableOn ℝ f complexStrip :=
    (he.comp_contMDiffOn (u.complexMap_smooth.of_le (by simp))).contDiffOn.differentiableOn
      (by simp)
  have hd : HasFDerivAt g (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).add_const (a : ℂ)
  rw [hfg]
  have h := (hf (g z) (hg hz)).hasFDerivWithinAt.comp z hd.hasFDerivWithinAt hg
  exact (h.fderivWithin (uniqueDiffOn_strip z hz)).trans (ContinuousLinearMap.comp_id _)

end JainFirst.Floer
