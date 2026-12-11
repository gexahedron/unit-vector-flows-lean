module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue

/-!
# Uniform displacement in the original continuation tubes

The compact feature set and the readout are fixed before the neck length.
Their uniform continuity, together with the original weighted Sobolev value
bound, gives one physical displacement modulus for every retained frame.
No equation, inverse, changed weight, or choice of a new tube is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationJets

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

omit [FiniteDimensional ℝ X] [IsManifold I ∞ M] in
/-- A fixed compact feature set gives one modulus for the original readout.
The feature and the readout remain the same for every neck length. -/
theorem exists_readout_displacement
    (A : FixedCoefficients incl F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ f ∈ A.featureSet, ∀ v : X, ‖v‖ < η →
      dist (A.readout (f, v)) (A.readout (f, 0)) < ε := by
  have hK : IsCompact (A.featureSet ×ˢ closedBall (0 : X) 1) :=
    A.featureSet_compact.prod (isCompact_closedBall _ _)
  obtain ⟨η, hη, hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous A.readout_smooth.continuous.continuousOn) ε hε
  refine ⟨min 1 η, lt_min zero_lt_one hη, ?_⟩
  intro f hf v hv
  have hv₁ : v ∈ closedBall (0 : X) 1 :=
    mem_closedBall_zero_iff.2 ((hv.trans_le (min_le_left _ _)).le)
  apply hUniform (f, v) ⟨hf, hv₁⟩ (f, 0) ⟨hf, mem_closedBall_self zero_le_one⟩
  simpa only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)]
    using hv.trans_le (min_le_right _ _)

variable [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}

/-- Smallness in the original weighted completed norm implies uniform
physical displacement from the literal centre. The modulus is independent
of the centre, neck length, and boundary trace planes. -/
theorem exists_uniform_physical_displacement
    (A : FixedCoefficients incl F) (hδ : 0 ≤ δ) (hi : Isometry incl)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {centre : C(Square, M)}
      (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      (b : StripW1p δ S.planes 4), b ∈ S.tube.region → ‖b‖ < η →
      ∀ z ∈ Floer.closedStrip,
        dist (stripMap (S.tube.map b) z) (stripMap centre z) < ε := by
  obtain ⟨η, hη, hRead⟩ := exists_readout_displacement A hε
  obtain ⟨c, hc, hValue⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (I := I) (M := M) δ hδ
  refine ⟨η / c, div_pos hη hc, ?_⟩
  intro centre S b hb hSmall z hz
  have hv : ‖S.tube.value b ⟨z, hz⟩‖ < η := by
    have hFull : S.tube.fullBoundedValue b z = S.tube.value b ⟨z, hz⟩ := by
      rw [S.tube.fullBoundedValue_apply]
      congr 1
      exact Subtype.ext (closedStripValuePoint_coe hz)
    rw [← hFull]
    calc
      ‖S.tube.fullBoundedValue b z‖ ≤ ‖S.tube.fullBoundedValue b‖ :=
        BoundedContinuousFunction.norm_coe_le_norm _ _
      _ ≤ ‖S.tube.fullBoundedValue‖ * ‖b‖ := S.tube.fullBoundedValue.le_opNorm _
      _ ≤ c * ‖b‖ := mul_le_mul_of_nonneg_right (hValue _ S.tube) (norm_nonneg _)
      _ < η := (lt_div_iff₀' hc).1 hSmall
  have hvBall : S.tube.value b ⟨z, hz⟩ ∈ ball (0 : X) A.radius := by
    rw [← S.tube_radius]
    exact S.tube.value_ball hb ⟨z, hz⟩
  have hZeroBall : (0 : X) ∈ ball (0 : X) A.radius := mem_ball_self A.radius_pos
  have hD : dist (stripMap (S.tube.map b) z) (stripMap (S.tube.map 0) z) < ε := by
    rw [← hi.dist_eq, S.tube.stripMap_eq_tube hb hz,
      S.tube.stripMap_eq_tube S.tube.zero_mem_region hz, map_zero]
    change dist (incl (S.tube.tube (z, S.tube.value b ⟨z, hz⟩)))
      (incl (S.tube.tube (z, 0))) < ε
    rw [← S.readout_tube z hz _ hvBall, ← S.readout_tube z hz 0 hZeroBall]
    exact hRead _ (S.features_mem _) _ hv
  have hCentre : stripMap (S.tube.map 0) z = stripMap centre z :=
    congrArg (fun m : C(Square, M) ↦ stripMap m z) S.centre_map
  exact hCentre ▸ hD

/-- The literal supplied maps approach their retained preglues uniformly
on the entire closed strip whenever the original correction norms vanish.
This assertion does not choose correction states. -/
theorem eventually_physical_displacement
    {preglue : ℝ → C(Square, M)}
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane
      input output preglue) (hδ : 0 ≤ δ) (hi : Isometry incl)
    (length : ℕ → ℝ) (hNeck : ∀ n, T.start ≤ length n)
    (state : ∀ n, StripW1p δ (T.frames (length n) (hNeck n)).planes 4)
    (regional : ∀ n, state n ∈ (T.frames (length n) (hNeck n)).tube.region)
    (hSmall : Tendsto (fun n ↦ ‖state n‖) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ Floer.closedStrip,
      dist (stripMap ((T.frames (length n) (hNeck n)).tube.map (state n)) z)
        (stripMap (preglue (length n)) z) < ε := by
  obtain ⟨η, hη, hDisplacement⟩ := exists_uniform_physical_displacement
    (K := K) (lower := lower) (upper := upper) (lowerBrane := lowerBrane)
    (upperBrane := upperBrane) (input := input) (output := output)
    T.coefficients hδ hi hε
  filter_upwards [hSmall.eventually (gt_mem_nhds hη)] with n hn
  exact hDisplacement (T.frames (length n) (hNeck n)) (state n) (regional n) hn

end JainFirst.Unconditional.ContinuationJets
