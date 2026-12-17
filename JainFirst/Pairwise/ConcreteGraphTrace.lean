module

public import JainFirst.Pairwise.GraphTraceExactGraph
public import JainFirst.Pairwise.RoundedAbsoluteValue

@[expose] public section
namespace JainFirst.Pairwise.GraphTrace

noncomputable section

open RoundedAbsoluteValue
open scoped ContDiff

/-- The actual edge collar with the explicit rounded absolute value of radius `R`. -/
def concreteEdgeGraph (R σ : ℝ) : TraceBase → TraceCotangent :=
  edgeExactGraph (scaled R) σ

/-- Its actual primitive, using the normalized integral of the constructed profile. -/
def concreteGeneratingFunction (R σ : ℝ) : TraceBase → ℝ :=
  graphGeneratingFunction (scaled R) (scaledPrimitive R) σ

theorem concreteEdgeGraph_injective (R σ : ℝ) :
    Function.Injective (concreteEdgeGraph R σ) :=
  edgeExactGraph_injective (scaled R) σ

theorem contDiffAt_concreteEdgeGraph {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : TraceBase) (hq : |p.1| < R / 4) :
    ContDiffAt ℝ ∞ (concreteEdgeGraph R σ) p := by
  exact contDiffAt_edgeExactGraph (by positivity : 0 < R / 2)
    (scaled_lower hR) (contDiff_scaled R) (abs_le_scaled hR)
    (deriv_scaled_abs_le_one hR) (hasDerivAt_scaledPrimitive hR)
    σ hσ p (by linarith)

theorem contDiffAt_concreteGeneratingFunction {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (p : TraceBase) (hq : |p.1| < R / 4) :
    ContDiffAt ℝ ∞ (concreteGeneratingFunction R σ) p := by
  exact contDiffAt_graphGeneratingFunction (by positivity : 0 < R / 2)
    (scaled_lower hR) (contDiff_scaled R) (abs_le_scaled hR)
    (deriv_scaled_abs_le_one hR) (hasDerivAt_scaledPrimitive hR)
    σ p (by linarith)

/-- In the actual graph coordinates, `df = p dq + eta dt`. -/
theorem concreteGeneratingFunction_hasFDerivAt {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : TraceBase) (hq : |p.1| < R / 4) :
    HasFDerivAt (concreteGeneratingFunction R σ)
      (graphP (scaled R) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        graphEta (scaled R) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  exact graphGeneratingFunction_hasFDerivAt (by positivity : 0 < R / 2)
    (scaled_lower hR) (contDiff_scaled R) (abs_le_scaled hR)
    (deriv_scaled_abs_le_one hR) (hasDerivAt_scaledPrimitive hR)
    σ hσ p (by linarith)

theorem concreteEdgeGraph_fderiv_injective {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : TraceBase) (hq : |p.1| < R / 4) :
    Function.Injective (fderiv ℝ (concreteEdgeGraph R σ) p) := by
  exact edgeExactGraph_fderiv_injective (by positivity : 0 < R / 2)
    (scaled_lower hR) (contDiff_scaled R) (abs_le_scaled hR)
    (deriv_scaled_abs_le_one hR) (hasDerivAt_scaledPrimitive hR)
    σ hσ p (by linarith)

theorem concreteEdgeGraph_pullback_zero {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : TraceBase) (hq : |p.1| < R / 4)
    (v w : TraceBase) :
    traceCotangentForm (fderiv ℝ (concreteEdgeGraph R σ) p v)
      (fderiv ℝ (concreteEdgeGraph R σ) p w) = 0 := by
  exact edgeExactGraph_pullback_zero (by positivity : 0 < R / 2)
    (scaled_lower hR) (contDiff_scaled R) (abs_le_scaled hR)
    (deriv_scaled_abs_le_one hR) (hasDerivAt_scaledPrimitive hR)
    σ hσ p (by linarith) v w

/-- The constructed collar is smooth, injective, immersed and isotropic, with the
displayed primitive. All profile and inverse-chart hypotheses have been discharged.
This is the actual cotangent-coordinate collar, not the global surgery cobordism. -/
theorem concreteEdgeGraph_spec {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) :
    Function.Injective (concreteEdgeGraph R σ) ∧
      ∀ p : TraceBase, |p.1| < R / 4 →
        ContDiffAt ℝ ∞ (concreteEdgeGraph R σ) p ∧
        Function.Injective (fderiv ℝ (concreteEdgeGraph R σ) p) ∧
        (∀ v w : TraceBase,
          traceCotangentForm (fderiv ℝ (concreteEdgeGraph R σ) p v)
            (fderiv ℝ (concreteEdgeGraph R σ) p w) = 0) ∧
        HasFDerivAt (concreteGeneratingFunction R σ)
          (graphP (scaled R) σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            graphEta (scaled R) σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  refine ⟨concreteEdgeGraph_injective R σ, fun p hp => ?_⟩
  exact ⟨contDiffAt_concreteEdgeGraph hR σ hσ p hp,
    concreteEdgeGraph_fderiv_injective hR σ hσ p hp,
    concreteEdgeGraph_pullback_zero hR σ hσ p hp,
    concreteGeneratingFunction_hasFDerivAt hR σ hσ p hp⟩


end
end JainFirst.Pairwise.GraphTrace
