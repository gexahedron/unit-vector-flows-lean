module

public import JainFirst.Floer.GraphDiscCoefficientResidual
public import JainFirst.Floer.RoundDiscProductSection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Floer.GraphDiscCoefficientResidual
import all JainFirst.Floer.RoundDiscProductSection
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# Actual nonlinear sections for constant factors

A genuine adapted manifold chart supplies the coefficient, the physical
frame and the nonlinear tube together.  The section is constructed by
bounded multiplication of its actual chart-pushed complex structure
with the original raw derivative slots.  Its physical CR readout is
proved by the manifold chain rule on the represented core.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {E F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

/-- The actual chart differential, read back into the original tangent
model. Outside the chart the total frame uses only the model cast. -/
def graphDiscChartFrame (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (L : E ≃L[ℝ] F) (y : M) : TangentSpace I y ≃L[ℝ] E := by
  classical
  exact if hy : y ∈ ψ.source then
    ((ψ.isLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ hy).mfderivToContinuousLinearEquiv
      (by simp)).trans L.symm
    else tangentSpaceCastModel I y

theorem graphDiscChartFrame_apply (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (L : E ≃L[ℝ] F) {y : M} (hy : y ∈ ψ.source) (v : TangentSpace I y) :
    graphDiscChartFrame ψ L y v = L.symm (mfderiv I 𝓘(ℝ, F) ψ y v) := by
  simp only [graphDiscChartFrame, dite_eq_left hy, ContinuousLinearEquiv.trans_apply]
  rfl

variable [IsManifold I ∞ M]

/-- The original smooth almost complex structure in translated chart
coordinates, conjugated by the actual reference chart differential. -/
def graphDiscChartCoefficient (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : E ≃L[ℝ] F) (y : M) (v : E) :
    E →L[ℝ] E :=
  L.symm.toContinuousLinearMap.comp
    ((J.chartPushforward ψ.toOpenPartialHomeomorph (ψ y + L v)).comp L.toContinuousLinearMap)

theorem graphDiscChartCoefficient_contDiffOn [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : E ≃L[ℝ] F) (y : M) :
    ContDiffOn ℝ ∞ (graphDiscChartCoefficient J ψ L y)
      ((fun v ↦ ψ y + L v) ⁻¹' ψ.target) := by
  have h : ContDiffOn ℝ ∞
      (fun v : E ↦ J.chartPushforward ψ.toOpenPartialHomeomorph (ψ y + L v))
      ((fun v : E ↦ ψ y + L v) ⁻¹' ψ.target) :=
    (J.contDiffOn_chartPushforward (ψ := ψ.toOpenPartialHomeomorph)
      ψ.contMDiffOn ψ.symm.contMDiffOn).comp
      (contDiff_const.add L.toContinuousLinearMap.contDiff).contDiffOn (fun _ hx ↦ hx)
  exact contDiffOn_const.clm_comp (h.clm_comp contDiffOn_const)

/-- Exact physical CR identity for a represented constant-chart map.
Only finite-dimensional chart data and the actual coordinate readout are
used; the identity is proved from both genuine manifold derivative slots. -/
theorem graphDiscChart_physicalResidual
    (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : E ≃L[ℝ] F) (y : M)
    (m : ℂ → M) (ξ : ℂ → E)
    (hm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ m closedDisc)
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hread : ∀ z ∈ closedDisc, m z ∈ ψ.source ∧ ψ (m z) = ψ y + L (ξ z))
    {z : ℂ} (hz : z ∈ openDisc) :
    roundDiscPhysicalResidual m z (graphDiscChartFrame ψ L (m z)) J =
      fderivWithin ℝ ξ closedDisc z Complex.I -
        graphDiscChartCoefficient J ψ L y (ξ z) (fderivWithin ℝ ξ closedDisc z 1) := by
  have hn : closedDisc ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hzm := (hread z (ball_subset_closedBall hz)).1
  have hd := (hm.contMDiffAt hn).mdifferentiableAt (by simp)
  have hξd := (hξ.contDiffAt hn).differentiableAt (by simp)
  have hψ := ψ.mdifferentiableAt (by simp) hzm
  have hψs := ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hzm)
  let ν := (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm
  let D := mfderivWithin 𝓘(ℝ, ℂ) I m closedDisc z
  have hcoord : (ψ ∘ m) =ᶠ[𝓝 z] (fun w ↦ ψ y + L (ξ w)) :=
    eventually_of_mem hn fun w hw ↦ (hread w hw).2
  have hlin : HasFDerivAt (fun w ↦ ψ y + L (ξ w))
      (L.toContinuousLinearMap.comp (fderiv ℝ ξ z)) z := by
    exact (L.toContinuousLinearMap.hasFDerivAt.comp z hξd.hasFDerivAt).const_add (ψ y)
  have hder : fderiv ℝ (ψ ∘ m) z = L.toContinuousLinearMap.comp (fderiv ℝ ξ z) :=
    hcoord.fderiv_eq.trans hlin.fderiv
  have hD (a : ℂ) : mfderiv I 𝓘(ℝ, F) ψ (m z) (D (ν a)) =
      L (fderivWithin ℝ ξ closedDisc z a) := by
    have h := mvfderiv_comp_apply z hψ hd (ν a)
    rw [mvfderiv_eq_fderiv] at h
    change fderiv ℝ (ψ ∘ m) z ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z) (ν a)) =
      mfderiv I 𝓘(ℝ, F) ψ (m z) (mfderiv 𝓘(ℝ, ℂ) I m z (ν a)) at h
    rw [ContinuousLinearEquiv.apply_symm_apply, hder] at h
    rw [fderivWithin_of_mem_nhds hn]
    change mfderiv I 𝓘(ℝ, F) ψ (m z)
      (mfderivWithin 𝓘(ℝ, ℂ) I m closedDisc z (ν a)) = _
    rw [mfderivWithin_of_mem_nhds hn]
    exact h.symm
  have hJ (v : TangentSpace I (m z)) :
      mfderiv I 𝓘(ℝ, F) ψ (m z) (J (m z) v) =
        J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (m z))
          (mfderiv I 𝓘(ℝ, F) ψ (m z) v) := by
    have h := DFunLike.congr_fun
      ((J.toContMDiff ⊤).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hzm hψ hψs) v
    simp only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
      ContinuousLinearMap.comp_apply, SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] at h
    exact h
  rw [roundDiscPhysicalResidual, graphDiscChartFrame_apply ψ L hzm, map_sub, hJ, hD, hD,
    (hread z (ball_subset_closedBall hz)).2]
  simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply, graphDiscChartCoefficient,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

end JainFirst.NativeInterface.V2
