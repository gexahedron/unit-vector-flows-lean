module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Offset
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationCoefficientOffset

/-!
# The actual continuation offset has one local compact support

The original preglue equation vanishes outside its moving splice window.
Near a finite base neck those windows lie in one compact rectangle. This is
the physical support needed to control the original exponential weight; a
bounded-function estimate alone would not control that weight on the strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- One compact physical window, fixed before a nearby neck is supplied. -/
def localSpliceSupport (a : ℝ) : Set Point :=
  Icc (-(|a| + 3)) (|a| + 3) ×ˢ Icc (0 : ℝ) 1

theorem isCompact_localSpliceSupport (a : ℝ) : IsCompact (localSpliceSupport a) :=
  isCompact_Icc.prod isCompact_Icc

private theorem abs_nearby_neck_le {a R : ℝ} (hR : |R - a| < 1) : |R| ≤ |a| + 1 := by
  have h := abs_add_le (R - a) a
  rw [sub_add_cancel] at h
  linarith

/-- Outside the fixed rectangle, a nearby negative splice is outside its
actual moving residual window. -/
theorem negative_off_localSpliceSupport {a R : ℝ} (hR : |R - a| < 1)
    {z : Point} (hz : z ∈ Floer.openStrip) (hzK : z ∉ localSpliceSupport a) :
    1 < |z.1 + R / 2| := by
  by_contra h
  have hwin : |z.1 + R / 2| ≤ 1 := le_of_not_gt h
  have hRbound := abs_nearby_neck_le hR
  have hhalf : |R / 2| ≤ (|a| + 1) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hRbound (by norm_num)
  have hsum := abs_sub (z.1 + R / 2) (R / 2)
  rw [add_sub_cancel_right] at hsum
  have hzbound : |z.1| ≤ |a| + 3 := by linarith [abs_nonneg a]
  exact hzK ⟨abs_le.mp hzbound, Ioo_subset_Icc_self hz⟩

/-- The same fixed rectangle controls the positive residual window. -/
theorem positive_off_localSpliceSupport {a R : ℝ} (hR : |R - a| < 1)
    {z : Point} (hz : z ∈ Floer.openStrip) (hzK : z ∉ localSpliceSupport a) :
    1 < |z.1 - R / 2| := by
  by_contra h
  have hwin : |z.1 - R / 2| ≤ 1 := le_of_not_gt h
  have hRbound := abs_nearby_neck_le hR
  have hhalf : |R / 2| ≤ (|a| + 1) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hRbound (by norm_num)
  have hsum := abs_add_le (z.1 - R / 2) (R / 2)
  rw [sub_add_cancel] at hsum
  have hzbound : |z.1| ≤ |a| + 3 := by linarith [abs_nonneg a]
  exact hzK ⟨abs_le.mp hzbound, Ioo_subset_Icc_self hz⟩

section Framed

variable {X H M Amb F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}

/-- The literal zeroth coefficient is the original framed preglue residual
pointwise on the open strip, before any weighted integration. -/
theorem centreCoefficient_eq_framedResidual
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    A.zeroth (W.background z, 0) = W.tube.frame 0 z (continuationNativeResidual K centre z) := by
  rw [W.zeroth_native z hz 0 (mem_ball_self A.radius_pos),
    W.tube.continuationZerothResidualInFrame_eq_framed_origin K hz, W.centre_map]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- Every original negative frame family has locally common compact
centre-coefficient support. No new frame or offset is selected. -/
theorem negative_centreCoefficient_support
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (a R : Ici T.start) (hR : |(R : ℝ) - a| < 1)
    {z : Point} (hz : z ∈ Floer.openStrip) (hzK : z ∉ localSpliceSupport a) :
    T.coefficients.zeroth ((T.frames R R.property).background z, 0) = 0 := by
  rw [centreCoefficient_eq_framedResidual (T.frames R R.property) hz,
    (T.preglue_at.at_length R R.property).off_splice z hz
      (negative_off_localSpliceSupport hR hz hzK), map_zero]

/-- The same support statement for the positive original breaking family. -/
theorem positive_centreCoefficient_support
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (a R : Ici T.start) (hR : |(R : ℝ) - a| < 1)
    {z : Point} (hz : z ∈ Floer.openStrip) (hzK : z ∉ localSpliceSupport a) :
    T.coefficients.zeroth ((T.frames R R.property).background z, 0) = 0 := by
  rw [centreCoefficient_eq_framedResidual (T.frames R R.property) hz,
    (T.preglue_at.at_length R R.property).off_splice z hz
      (positive_off_localSpliceSupport hR hz hzK), map_zero]

end Framed

end JainFirst.Unconditional.ContinuationEquationContinuity
