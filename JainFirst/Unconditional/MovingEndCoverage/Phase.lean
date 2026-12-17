module

public import JainFirst.Unconditional.ContinuationPhaseNormalization.Native
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The covector is evaluated in the autonomous frame, so its expression
in the fixed preglue tube depends smoothly on the point of observation. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.MovingEndCoverage
open ContinuationPhaseNormalization

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E))
  (ModelWithCorners.prod IP I) (Point × E) (Point × M) ∞

def variablePhase (β : Point → ℝ) (ℓ : Point → E →L[ℝ] ℝ) (C : PhaseChart)
    (a₀ : ℝ) (m : C(Point, M)) : ℝ :=
  ∫ z in tsupport β, β z * ℓ z (C.symm (z - (a₀, 0), m z)).2
    ∂(volume.restrict openStrip)

theorem variablePhase_continuousOn (β : Point → ℝ) (hβ : Continuous β)
    (hCompact : HasCompactSupport β) (ℓ : Point → E →L[ℝ] ℝ)
    (hℓ : ContinuousOn ℓ (tsupport β)) (C : PhaseChart) (a₀ : ℝ) :
    ContinuousOn (variablePhase β ℓ C a₀) (referenceDomain β C a₀) := by
  let O := referenceDomain β C a₀
  let B := tsupport β
  let : CompactSpace B := isCompact_iff_compactSpace.1 hCompact.isCompact
  let ν : Measure Point := volume.restrict openStrip
  let μ₀ : Measure Point := Measure.restrict ν B
  let : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.2 hCompact.isCompact.measure_lt_top.ne
  let μ : Measure B := μ₀.comap Subtype.val
  let g : O × B → Point × M := fun q ↦ (q.2.val - (a₀, 0), q.1.val q.2.val)
  have hg : Continuous g :=
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk
      (continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))))
  have hInv : Continuous (fun q : O × B ↦ C.symm (g q)) :=
    C.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous hg
      (fun q ↦ q.1.property q.2.val q.2.property)
  let f : O × B → ℝ := fun q ↦ β q.2.val * ℓ q.2.val (C.symm (g q)).2
  have hf : Continuous f :=
    (hβ.comp (continuous_subtype_val.comp continuous_snd)).mul
      ((hℓ.comp_continuous (continuous_subtype_val.comp continuous_snd)
        (fun q ↦ q.2.property)).clm_apply (continuous_snd.comp hInv))
  let prepared (m : O) : C(B, ℝ) :=
    ⟨fun z ↦ f (m, z), hf.comp (continuous_const.prodMk continuous_id)⟩
  have hPrepared : Continuous prepared :=
    ContinuousMap.continuous_of_continuous_uncurry _ hf
  let bounded (m : O) : B →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (prepared m)
  have hBounded : Continuous bounded :=
    (ContinuousMap.isometryEquivBoundedOfCompact B ℝ).continuous.comp hPrepared
  apply continuousOn_iff_continuous_domRestrict.2
  refine ((boundedObservationIntegral μ).continuous.comp hBounded).congr ?_
  intro m
  rw [Function.comp_apply, boundedObservationIntegral_apply]
  let h : Point → ℝ := fun z ↦ β z * ℓ z (C.symm (z - (a₀, 0), m.val z)).2
  have hB : MeasurableSet B := (isClosed_tsupport β).measurableSet
  change (∫ z : B, h z.val ∂(Measure.comap Subtype.val μ₀)) = variablePhase β ℓ C a₀ m.val
  calc
    _ = ∫ z in B, h z ∂μ₀ := integral_subtype_comap (μ := μ₀) hB h
    _ = _ := by
      change (∫ z, h z ∂Measure.restrict (Measure.restrict ν B) B) =
        ∫ z, h z ∂Measure.restrict ν B
      exact congrArg (fun μ : Measure Point ↦ ∫ z, h z ∂μ)
        (Measure.restrict_restrict_of_subset (μ := ν) (Subset.rfl : B ⊆ B))

end JainFirst.Unconditional.MovingEndCoverage
