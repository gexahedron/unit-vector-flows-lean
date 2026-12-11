module

public import JainFirst.Analysis.SpatialCoefficientFirstJetLp
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Native.StripAnalysis.JetOperatorCore

/-!
# The actual framed preglue section's bounded centre coefficient

UNCOMPILED RESEARCH CANDIDATE.

The original fixed coefficient domain and compact background set give an
essentially bounded coefficient for the actual framed section at zero.
The original offset remains in the section; differentiation removes this
constant without assuming that the preglue solves the equation. The
zeroth-order derivative retains the derivative of its moving frame.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M Amb F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}

/-- The same framed section's actual centre derivative is the completed
operator of its literal full centre jet. No zero-residual premise is used. -/
theorem FramedSectionAt.exists_centreCoefficient
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre) :
    ∃ L : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ j : E × E × E,
        L z j = spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0 j) ∧
      fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
      (∀ᵐ z ∂ν, ∀ v : E, L z (0, v, 0) = v) := by
  obtain ⟨L, hLzero⟩ := exists_spatialCoefficientFirstJet_lp
    W.background A.domain A.domain_open A.radius W.background_mem_domain
    A.principal A.zeroth A.principal_smooth A.zeroth_smooth
    (0 : Point →ᵇ E) (by simpa using (contDiffOn_const :
      ContDiffOn ℝ ∞ (fun _ : Point ↦ (0 : E)) Floer.closedStrip))
    (by simpa using A.radius_pos) 0 le_rfl (by intro z hz; simp)
  have hL : ∀ᵐ z ∂ν, ∀ j : E × E × E,
      L z j = spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0 j := by
    simpa using hLzero
  refine ⟨L, hL, ?_, ?_⟩
  · rw [W.hasFDerivAt_sectionMap_zero.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [W.tube.spatialLinearization_ae
      W.background A.domain A.domain_open A.principal A.zeroth
      (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
      (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
      W.background_mem_domain v, stripJetOperator_ae δ W.planes 4 L v, hL]
      with z hD hOp hLz
    rw [hD, hOp, hLz (v.val z)]
    simp [spatialCoefficientFirstJet]
  · filter_upwards [hL] with z hz v
    rw [hz (0, v, 0)]
    simp [spatialCoefficientFirstJet]

end JainFirst.Unconditional.ContinuationBreakingFrames
