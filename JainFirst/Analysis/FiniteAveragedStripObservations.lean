module

public import JainFirst.Analysis.FiniteSeparatingObservations
public import JainFirst.Floer.V4.PairExistence.SpatialStripAveragedSlice

/-!
# Finite interior averaged observations of completed strip states

Every nonzero completed state admits a normalized compactly supported
interior average. These actual averages therefore reconstruct any given
finite-dimensional submodule from finitely many observations, including
the zero submodule without a nontriviality assumption.
-/

public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Analysis

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

/-- A smooth compactly supported scalar weight in the physical strip
interior, together with a continuous linear covector on the fibre. -/
structure InteriorStripObservation (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  β : Point → ℝ
  smooth : ContDiff ℝ ∞ β
  compactSupport : HasCompactSupport β
  support_subset : tsupport β ⊆ Floer.openStrip
  covector : E →L[ℝ] ℝ

local instance finiteAveragedStripObservationsExponent : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

namespace InteriorStripObservation

/-- The actual averaged functional of the original tube's continuous
completed value reader. -/
def functional (observation : InteriorStripObservation E)
    (T : SpatialStripTube I (M := M) δ planes) : StripW1p δ planes 4 →L[ℝ] ℝ :=
  (SpatialStripTube.averagedValueFunctional observation.β observation.smooth.continuous
    observation.compactSupport observation.covector).comp T.fullBoundedValue

end InteriorStripObservation

/-- Finitely many actual interior averages reconstruct every element of
the supplied finite-dimensional submodule in the original completion. -/
theorem exists_finite_averagedStrip_reconstruction [CompleteSpace E]
    (T : SpatialStripTube I (M := M) δ planes) (hδ : 0 ≤ δ)
    (K : Submodule ℝ (StripW1p δ planes 4)) [FiniteDimensional ℝ K] :
    ∃ F : Finset (InteriorStripObservation E), ∃ R : (F → ℝ) →L[ℝ] K,
      ∀ k : K, R (fun j : F ↦ j.val.functional T (k : StripW1p δ planes 4)) = k := by
  apply exists_finset_reconstruction_of_separating K
    (fun observation : InteriorStripObservation E ↦ observation.functional T)
  intro k hk
  have hkState : (k : StripW1p δ planes 4) ≠ 0 := by
    intro hzero
    exact hk (Subtype.ext hzero)
  obtain ⟨β, hβ, hc, ℓ, hSupp, _, hNorm⟩ :=
    T.exists_normalized_averagedSlice hδ hkState
  let observation : InteriorStripObservation E := ⟨β, hβ, hc, hSupp, ℓ⟩
  refine ⟨observation, ?_⟩
  have hEval : observation.functional T (k : StripW1p δ planes 4) = 1 := hNorm
  rw [hEval]
  exact one_ne_zero

end JainFirst.Analysis
