module

public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
public import JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all JainFirst.Floer.Strip
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Exact geometric CR residual in a stationary coordinate chart

On the open strip the coordinate derivative is the chart frame applied to the
geometric derivative. The coefficient is the actual conjugated almost complex
structure. The equality retains the original derivatives within the closed
strip, which are precisely the derivative slots in the native completion.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

variable (J : SmoothAlmostComplexStructure I M)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞)

/-- The actual chart frame intertwines the native and coordinate structures. -/
theorem partialChartFrame_structure {x : M} (hx : x ∈ ψ.source)
    (v : TangentSpace I x) :
    partialChartFrame ψ x hx (J.toEndomorphism x v) =
      J.chartPushforward ψ.toOpenPartialHomeomorph (ψ x) (partialChartFrame ψ x hx v) := by
  have h := DFunLike.congr_fun
    ((J.toContMDiff ⊤).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hx
      (ψ.mdifferentiableAt (by simp) hx)
      (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hx))) v
  rw [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] at h
  change mfderiv I 𝓘(ℝ, W) ψ x (J.toEndomorphism x v) =
    (J.toContMDiff ⊤).chartPushforward ψ.toOpenPartialHomeomorph (ψ x)
      (mfderiv I 𝓘(ℝ, W) ψ x v) at h
  rw [J.toContMDiff_chartPushforward] at h
  erw [← partialChartFrame_toContinuousLinearMap ψ x hx] at h
  exact h

private theorem closedStrip_mem_nhds {w : ℝ × ℝ} (hw : w ∈ openStrip) :
    closedStrip ∈ 𝓝 w :=
  Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw)
    (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)

omit [IsManifold I ∞ M] in
/-- The genuine chart derivative reads the closed-strip derivative of any
coordinate function agreeing with the actual map on the closed strip. -/
theorem partialChartFrame_stripDerivative (u : ℝ × ℝ → M) (ξ : ℝ × ℝ → W)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u closedStrip)
    (hsource : MapsTo u closedStrip ψ.source) (hcoords : EqOn (ψ ∘ u) ξ closedStrip)
    {w : ℝ × ℝ} (hw : w ∈ openStrip) (v : ℝ × ℝ) :
    partialChartFrame ψ (u w) (hsource ⟨hw.1.le, hw.2.le⟩)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w v) = fderivWithin ℝ ξ closedStrip w v := by
  have hclosed : w ∈ closedStrip := ⟨hw.1.le, hw.2.le⟩
  have hN := closedStrip_mem_nhds hw
  have hdu := (hu.mdifferentiableOn (by simp) w hclosed).mdifferentiableAt hN
  have hdψ := ψ.mdifferentiableAt (by simp) (hsource hclosed)
  have hcomp := mfderiv_comp w hdψ hdu
  have heq : ψ ∘ u =ᶠ[𝓝 w] ξ := Filter.mem_of_superset hN hcoords
  have hread : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, W) (ψ ∘ u) w =
      fderivWithin ℝ ξ closedStrip w := by
    rw [mfderiv_eq_fderiv, fderivWithin_of_mem_nhds hN]
    exact heq.fderiv_eq
  have hv := DFunLike.congr_fun (hread.symm.trans hcomp) v
  erw [← partialChartFrame_toContinuousLinearMap ψ (u w) (hsource hclosed)] at hv
  exact hv.symm

/-- Exact coordinate expression for the geometric homogeneous strip residual. -/
theorem partialChartFrame_stripResidual (u : ℝ × ℝ → M) (ξ : ℝ × ℝ → W)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u closedStrip)
    (hsource : MapsTo u closedStrip ψ.source) (hcoords : EqOn (ψ ∘ u) ξ closedStrip)
    {w : ℝ × ℝ} (hw : w ∈ openStrip) :
    partialChartFrame ψ (u w) (hsource ⟨hw.1.le, hw.2.le⟩)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (1, 0) +
        J.toEndomorphism (u w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (0, 1))) =
      fderivWithin ℝ ξ closedStrip w (1, 0) +
        J.chartPushforward ψ.toOpenPartialHomeomorph (ξ w)
          (fderivWithin ℝ ξ closedStrip w (0, 1)) := by
  have hwcoord : ψ (u w) = ξ w := hcoords ⟨hw.1.le, hw.2.le⟩
  rw [map_add, partialChartFrame_structure,
    partialChartFrame_stripDerivative ψ u ξ hu hsource hcoords hw,
    partialChartFrame_stripDerivative ψ u ξ hu hsource hcoords hw,
    hwcoord]

end JainFirst.Floer.V4
