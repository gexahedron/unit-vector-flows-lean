module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground
public import JainFirst.Unconditional.ContinuationEquationContinuity.OffsetSupport

/-!
# Continuity of the original retained continuation offsets

Clamp the background of each retained section to the physical strip. This is
the true feature jet at every clamped point and is therefore independent of
all off-strip choices. Its coefficient-domain membership is automatic from
the original compact background carrier. The actual residual support then
proves continuity of the original offsets for both breaking signs.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Analysis JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Q E H M Amb F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : Q → C(Square, M)}

local notation "Jet" => F × (Point →L[ℝ] F)

section Family

variable
  (W : ∀ q : Q, FramedSectionAt K δ lower upper lowerBrane upperBrane input output A (centre q))

/-- The retained physical jet with its canonical transverse extension.
Only its representative in the Banach model changes; the original section,
tube, source and offset remain the supplied ones. -/
def equationJetBackground (q : Q) : Point →ᵇ Jet :=
  (W q).background.compContinuous ⟨backgroundClamp, continuous_backgroundClamp⟩

/-- All-point formula showing that this representative depends only on
the true feature and full first derivative on the physical strip. -/
theorem equationJetBackground_apply (q : Q) (z : Point) :
    equationJetBackground W q z =
      (stripMap (W q).features (backgroundClamp z),
        fderivWithin ℝ (stripMap (W q).features) Floer.closedStrip (backgroundClamp z)) :=
  (W q).background_eq (backgroundClamp z) (backgroundClamp_mem z)

theorem equationJetBackground_closedStrip (q : Q) {z : Point} (hz : z ∈ Floer.closedStrip) :
    equationJetBackground W q z = (W q).background z := by
  change (W q).background (backgroundClamp z) = (W q).background z
  rw [backgroundClamp_eq hz]

/-- The coefficient-domain requirement follows from the same original
compact background carrier; it is not an extra family hypothesis. -/
theorem equationJetBackground_mem_domain (q : Q) :
    equationJetBackground W q ∈ boundedCompositionDomain A.domain :=
  mem_boundedCompositionDomain_of_mem A.backgroundSet_compact.isClosed A.backgroundSet_subset
    (equationJetBackground W q) (fun z ↦ (W q).background_mem (backgroundClamp z))

/-- For finite-dimensional features this is exactly the independently
constructed canonical first-jet background. -/
theorem equationJetBackground_eq_canonical [FiniteDimensional ℝ F] (q : Q) :
    equationJetBackground W q = canonicalJetBackground (W q).features (W q).features_smooth
      (fun _ hz ↦ (W q).features_deriv_le hz) := by
  apply BoundedContinuousFunction.ext
  intro z
  rw [equationJetBackground_apply, canonicalJetBackground_apply]
  rfl

/-- Uniform convergence of the actual full physical jets gives norm
continuity of the faithful representative, with no off-strip premise. -/
theorem continuous_equationJetBackground_of_uniformJets [TopologicalSpace Q]
    (hJet : ∀ q₀ : Q, TendstoUniformlyOn
      (fun q z ↦ (stripMap (W q).features z,
        fderivWithin ℝ (stripMap (W q).features) Floer.closedStrip z))
      (fun z ↦ (stripMap (W q₀).features z,
        fderivWithin ℝ (stripMap (W q₀).features) Floer.closedStrip z))
      (𝓝 q₀) Floer.closedStrip) :
    Continuous (equationJetBackground W) := by
  apply continuous_iff_continuousAt.2
  intro q₀
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hJet q₀) ε hε] with q hq z
  simpa only [equationJetBackground_apply] using hq _ (backgroundClamp_mem z)

/-- The same original offset is continuous on any neighbourhood with a
common compact residual support and continuous physical jet background. -/
theorem continuousOn_retainedOffset [TopologicalSpace Q]
    {L : Set Point} (hL : IsCompact L) (N : Set Q)
    (hBackground : ContinuousOn (equationJetBackground W) N)
    (hSupport : ∀ q ∈ N, ∀ z ∈ Floer.openStrip, z ∉ L →
      A.zeroth ((W q).background z, 0) = 0) :
    ContinuousOn (fun q ↦ (W q).offset) N := by
  apply continuousOn_coefficientOffset δ hL A.zeroth A.domain A.domain_open A.radius_pos
    A.zeroth_smooth (equationJetBackground W) (fun q ↦ (W q).offset) N hBackground
    (fun q _ ↦ equationJetBackground_mem_domain W q)
  · intro q hq z hz hzL
    rw [equationJetBackground_closedStrip W q (Ioo_subset_Icc_self hz)]
    exact hSupport q hq z hz hzL
  · intro q _
    filter_upwards [(W q).offset_ae, Floer.openStrip_ae] with z hOffset hz
    rw [equationJetBackground_closedStrip W q (Ioo_subset_Icc_self hz)]
    exact hOffset

end Family

section Breakings

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- Negative breaking offsets require no independent continuity
assumption: the actual moving-window support and physical jets suffice. -/
theorem continuous_negativeRetainedOffset
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hBackground : Continuous (equationJetBackground
      (fun R : Ici T.start ↦ T.frames R R.property))) :
    Continuous (fun R : Ici T.start ↦ (T.frames R R.property).offset) := by
  apply continuous_iff_continuousAt.2
  intro a
  have hLocal := continuousOn_retainedOffset (fun R : Ici T.start ↦ T.frames R R.property)
    (isCompact_localSpliceSupport a) (ball a 1) hBackground.continuousOn
    (fun R hR z hz hzK ↦ negative_centreCoefficient_support T a R
      (by simpa only [Real.dist_eq] using (show dist (R : ℝ) (a : ℝ) < 1 from mem_ball.mp hR))
      hz hzK)
  exact hLocal.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))

/-- Positive breaking offsets are continuous by the same physical
support argument, using their own original weighted residual. -/
theorem continuous_positiveRetainedOffset
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hBackground : Continuous (equationJetBackground
      (fun R : Ici T.start ↦ T.frames R R.property))) :
    Continuous (fun R : Ici T.start ↦ (T.frames R R.property).offset) := by
  apply continuous_iff_continuousAt.2
  intro a
  have hLocal := continuousOn_retainedOffset (fun R : Ici T.start ↦ T.frames R R.property)
    (isCompact_localSpliceSupport a) (ball a 1) hBackground.continuousOn
    (fun R hR z hz hzK ↦ positive_centreCoefficient_support T a R
      (by simpa only [Real.dist_eq] using (show dist (R : ℝ) (a : ℝ) < 1 from mem_ball.mp hR))
      hz hzK)
  exact hLocal.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))

end Breakings

end JainFirst.Unconditional.ContinuationEquationContinuity
