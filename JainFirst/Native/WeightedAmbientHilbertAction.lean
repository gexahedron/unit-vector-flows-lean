module

public import JainFirst.Native.SmoothAmbientHilbertParameters
public import JainFirst.Analysis.RelativeJetSection
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import TauCeti.Topology.ContinuousMap.Bounded.Normed

/-! The continuous action from supported ambient fields to the weighted equation. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {A V X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (K : Compacts (ℝ × A)) (u : C(X, ℝ × A)) (R : X →ᵇ ((A →L[ℝ] A) →L[ℝ] V))
  (window : Lp ℝ p μ)

/-- A continuous bounded pointwise action of true ambient field values, with
the complete scalar window and original weight retained in their (L^p) slot. -/
def weightedAmbientFieldAction : SmoothFields K →L[ℝ] Lp V p μ :=
  (applyWeightedCoefficient (V := V) window).comp
    ((((ContinuousLinearMap.smulRightL ℝ ℝ V) (1 : ℝ →L[ℝ] ℝ)).compLeftContinuousBounded X).comp
      ((BoundedContinuousFunction.applyCLM R).comp
        ((BoundedContinuousFunction.compContinuousCLM (A →L[ℝ] A) ℝ u).comp
          (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ))))

omit [FiniteDimensional ℝ A] in
theorem weightedAmbientFieldAction_ae (F : SmoothFields K) :
    weightedAmbientFieldAction K u R window F =ᵐ[μ] fun z ↦ window z • R z (F (u z)) := by
  unfold weightedAmbientFieldAction
  let fields : (ℝ × A) →ᵇ (A →L[ℝ] A) := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ F
  let values := BoundedContinuousFunction.applyCLM R (fields.compContinuous u)
  let scalar := (ContinuousLinearMap.smulRightL ℝ ℝ V) (1 : ℝ →L[ℝ] ℝ)
  change applyWeightedCoefficient window (scalar.compLeftContinuousBounded X values) =ᵐ[μ] _
  refine (applyWeightedCoefficient_ae window _).trans (Eventually.of_forall (fun z ↦ ?_))
  change (scalar.compLeftContinuousBounded X values z) (window z) = _
  rw [ContinuousLinearMap.compLeftContinuousBounded_apply]
  change (scalar (BoundedContinuousFunction.applyCLM R (fields.compContinuous u) z)) (window z) = _
  rw [BoundedContinuousFunction.applyCLM_apply, BoundedContinuousFunction.compContinuous_apply]
  have hf : fields (u z) = F (u z) := by
    rw [show fields = F from ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM_apply ℝ F]
    rfl
  rw [hf]
  change ((1 : ℝ →L[ℝ] ℝ).smulRight (R z (F (u z)))) (window z) = _
  rfl

/-- Density takes place in the genuine weighted residual target. It persists
after any onto Hilbert reparametrization derivative. -/
theorem mem_closure_range_weightedAmbientHilbertAction
    (T : HilbertParameters →L[ℝ] HilbertParameters) (hT : Surjective T) (F : SmoothFields K) :
    weightedAmbientFieldAction K u R window F ∈
      closure (range ((weightedAmbientFieldAction K u R window).comp
        ((smoothAmbientHilbertMap K).comp T))) := by
  have hF := mem_closure_image
    ((weightedAmbientFieldAction K u R window).continuous.continuousAt (x := F))
    (denseRange_smoothAmbientHilbertMap K F)
  apply closure_mono _ hF
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨b, rfl⟩ := hT a
  exact ⟨b, rfl⟩

end JainFirst.Native.Slice.Block.F3
