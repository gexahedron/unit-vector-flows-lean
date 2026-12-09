module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame

/-!
# Normalized tests in the original reference frame

Apply the actual tube-frame smoothness theorem to the true longitudinal
derivative on the selected interior component window. The smoothness
input is derived from the supplied tube, not postulated.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)
  (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- A nonzero point of the original component in the retained reference
window yields one normalized physical test in the original fibre, using
the prescribed frame. The required smoothness is proved from the tube. -/
theorem exists_normalized_shifted_reference_component_test
    (u : Strip D input output) (r : ℝ) {U : Set Point}
    (hU : IsOpen U) (hUi : U ⊆ openStrip)
    (hcentre : ∀ z ∈ U,
      stripMap (S.map 0) (z.1 + r, z.2) = stripMap u.map z)
    {z : Point} (hz : z ∈ U)
    (hn : mfderiv IP I (stripMap u.map) z (1, 0) ≠ 0) :
    ∃ K : InteriorPhaseTest E, tsupport K.cutoff ⊆ U ∧
      (∀ w, 0 ≤ K.cutoff w) ∧
      (∫ w, K.cutoff w * K.covector
        (S.frame 0 (w.1 + r, w.2)
          (mfderiv IP I (stripMap u.map) w (1, 0)))) = 1 := by
  have hf := contDiffOn_shifted_reference_longitudinal S i u r hUi hcentre
  have hne : S.frame 0 (z.1 + r, z.2)
      (mfderiv IP I (stripMap u.map) z (1, 0)) ≠ 0 := by
    intro he
    exact hn ((S.frame 0 (z.1 + r, z.2)).injective
      (he.trans (map_zero (S.frame 0 (z.1 + r, z.2))).symm))
  exact JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_normalized_componentPhaseTest
    hU hUi hf hz hne


end JainFirst.Unconditional.ContinuationPhysicalPhase
