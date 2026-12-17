module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientWeight

/-! The state derivative in the exact restored equation of a continuation preglue. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

local instance framedJetFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {X H M : Type} {δ : ℝ} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
variable {Amb F : Type} [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Jet" => (X × X × X)

def FramedSectionAt.stateSymbol : Lp (Jet →L[ℝ] X) ∞ ν :=
  W.tube.spatialCentreJetCoefficient W.background A.domain A.domain_open A.principal A.zeroth
    (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))

theorem FramedSectionAt.derivative :
    fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 W.stateSymbol := by
  rw [W.hasFDerivAt_sectionMap_zero.fderiv]
  exact W.tube.spatialLinearization_eq_centreJetOperator _ _ _ _ _ _ _

theorem FramedSectionAt.stateSymbol_ae :
    ∀ᵐ z ∂ν, ∀ j : Jet, W.stateSymbol z j = j.2.1 + A.principal (W.background z,0) j.2.2 +
      fderiv ℝ (fun x : X ↦ A.zeroth (W.background z,x)) 0 j.1 :=
  W.tube.spatialCentreJetCoefficient_ae W.background A.domain A.domain_open A.principal A.zeroth
    (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    W.background_mem_domain

theorem FramedSectionAt.stateSymbol_ds :
    ∀ᵐ z ∂ν, ∀ v : X, W.stateSymbol z (0,v,0) = v := by
  filter_upwards [W.stateSymbol_ae] with z hz v
  exact (hz _).trans (by simp)

theorem FramedSectionAt.physicalSymbol :
    ∀ᵐ z ∂ν, ∀ j : Jet, W.stateSymbol z j =
      j.2.1 + W.tube.continuationPrincipalInFrame K z 0 j.2.2 +
      fderiv ℝ (W.tube.continuationZerothResidualInFrame K z) 0 j.1 := by
  filter_upwards [W.stateSymbol_ae,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z ha hz j
  have he : (fun x : X ↦ A.zeroth (W.background z,x)) =ᶠ[𝓝 (0 : X)]
      W.tube.continuationZerothResidualInFrame K z :=
    by
      filter_upwards [ball_mem_nhds (0 : X) A.radius_pos] with x hx
      exact W.zeroth_native z hz x hx
  rw [ha,W.principal_native z hz 0 (mem_ball_self A.radius_pos),he.fderiv_eq]

end JainFirst.Unconditional.ContinuationBreakingFrames
