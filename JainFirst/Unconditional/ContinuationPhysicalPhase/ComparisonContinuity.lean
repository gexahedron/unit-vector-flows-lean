module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientLeftInverse
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Continuity of the actual phase alignment

A fixed left inverse of the reference ambient frame recovers an alignment
from its actual physical frame. Consequently continuity is obtained from
the retained smooth readout and continuous features. No continuity of a
chosen matrix inverse, rotation lift, or replacement frame is assumed.
-/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer.V4 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E W Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [TopologicalSpace Q]

/-- Recover the given isometry from its actual ambient frame using a
single fixed reference left inverse. The supplied isometries are unchanged. -/
theorem continuous_comparison_of_ambient
    (A : Q → E →L[ℝ] W) (hA : Continuous A)
    (B : E →L[ℝ] W) (hB : Injective B)
    (e : Q → E ≃ₗᵢ[ℝ] E)
    (hcomp : ∀ q v, B (e q v) = A q v) :
    Continuous (fun q ↦ (e q).toContinuousLinearEquiv.toContinuousLinearMap) := by
  let L := cobordismFixedBoundary_smoothLeftInverse B
  have hL : LeftInverse L B := cobordismFixedBoundary_smoothLeftInverse_left B hB
  have hc : Continuous (fun q ↦ L.comp (A q)) :=
    continuous_const.clm_comp hA
  refine hc.congr ?_
  intro q
  apply ContinuousLinearMap.ext
  intro v
  change L (A q v) = e q v
  rw [← hcomp q v]
  exact hL (e q v)

/-- Exact equality of the nonlinear readouts on the original common
ball identifies their vertical derivatives. This implication is used
only in this direction; first-jet agreement never substitutes for the
whole-ball phase identity. -/
theorem readout_alignment_derivative
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (readout : Z × E → W) (hsmooth : ContDiff ℝ ∞ readout)
    (f₀ f : Z) (e : E ≃ₗᵢ[ℝ] E) {r : ℝ} (hr : 0 < r)
    (heq : ∀ v ∈ ball (0 : E) r, readout (f₀, e v) = readout (f, v)) :
    (fiberDerivative readout (f₀, 0)).comp
        e.toContinuousLinearEquiv.toContinuousLinearMap =
      fiberDerivative readout (f, 0) := by
  have h₀ : HasFDerivAt (fun v : E ↦ readout (f₀, v))
      (fiberDerivative readout (f₀, 0)) (e 0) := by
    simpa only [map_zero] using
      (hasFDerivAt_fiberDerivative readout
        ((hsmooth.differentiable (by simp)) (f₀, (0 : E))))
  have hleft := h₀.comp 0 e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hright := hasFDerivAt_fiberDerivative readout
    ((hsmooth.differentiable (by simp)) (f, (0 : E)))
  have hevent : (fun v : E ↦ readout (f₀, e v)) =ᶠ[𝓝 0]
      (fun v : E ↦ readout (f, v)) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) heq
  exact hleft.unique (hright.congr_of_eventuallyEq hevent)

/-- The given actual whole-ball fibre alignment is norm-continuous
as soon as the same retained features are continuous. This recovers
the required certificate from lower-level geometric data. -/
theorem continuous_alignment_of_readout_eq
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (readout : Z × E → W) (hsmooth : ContDiff ℝ ∞ readout)
    (f : Q → Z) (hf : Continuous f) (f₀ : Z)
    (hinj : Injective (fiberDerivative readout (f₀, 0)))
    (e : Q → E ≃ₗᵢ[ℝ] E) {r : ℝ} (hr : 0 < r)
    (heq : ∀ q v, v ∈ ball (0 : E) r →
      readout (f₀, e q v) = readout (f q, v)) :
    Continuous (fun q ↦ (e q).toContinuousLinearEquiv.toContinuousLinearMap) := by
  have hmat : Continuous (fiberDerivative readout) :=
    (hsmooth.continuous_fderiv (by simp)).clm_comp continuous_const
  have hA : Continuous (fun q ↦ fiberDerivative readout (f q, (0 : E))) :=
    hmat.comp (hf.prodMk continuous_const)
  apply continuous_comparison_of_ambient
    (fun q ↦ fiberDerivative readout (f q, 0)) hA
    (fiberDerivative readout (f₀, 0)) hinj e
  intro q v
  exact DFunLike.congr_fun
    (readout_alignment_derivative readout hsmooth f₀ (f q) (e q) hr (heq q)) v

end JainFirst.Unconditional.ContinuationPhysicalPhase

