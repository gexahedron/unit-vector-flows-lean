module

public import JainFirst.Unconditional.ContinuationJets.Displacement

/-!
# Whole-sequence value convergence of the two original components

The central continuation component is never translated. The endpoint
component is recovered by the negative shift at a negative breaking and
the positive shift at a positive breaking. The proof uses the literal
outer preglue formulas and the uniform physical displacement modulus.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationJets

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- Compact-window uniform convergence gives local uniform convergence
on the closed strip, including both boundary lines. -/
theorem locallyUniformOn_closedStrip_of_compact
    {Y : Type*} [PseudoMetricSpace Y] {ι : Type*} {p : Filter ι}
    {f : ι → Point → Y} {g : Point → Y}
    (h : ∀ Q : Set Point, IsCompact Q → Q ⊆ Floer.closedStrip →
      TendstoUniformlyOn f g p Q) :
    TendstoLocallyUniformlyOn f g p Floer.closedStrip := by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε z hz
  let Q := Floer.closedStrip ∩ closedBall z 1
  have hClosed : IsClosed Floer.closedStrip := isClosed_Icc.preimage continuous_snd
  have hCompact : IsCompact Q := (isCompact_closedBall z 1).of_isClosed_subset
    (hClosed.inter isClosed_closedBall) inter_subset_right
  have hQ : Q ∈ 𝓝[Floer.closedStrip] z :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (closedBall_mem_nhds z zero_lt_one))
  exact ⟨Q, hQ, (Metric.tendstoUniformlyOn_iff.1 (h Q hCompact inter_subset_left)) ε hε⟩

variable {X H M Amb F V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- At a negative breaking, the original corrections converge to the
untranslated continuation component and, after evaluation at `z - (R,0)`,
to the endpoint component. No subsequence or new selected data is used. -/
theorem negative_component_values
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (hNeck : ∀ n, T.start ≤ length n)
    (state : ∀ n, StripW1p δ (T.frames (length n) (hNeck n)).planes 4)
    (regional : ∀ n, state n ∈ (T.frames (length n) (hNeck n)).tube.region)
    (hSmall : Tendsto (fun n ↦ ‖state n‖) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn
      (fun n ↦ stripMap ((T.frames (length n) (hNeck n)).tube.map (state n)))
      (stripMap w.map) atTop Floer.closedStrip ∧
    TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap ((T.frames (length n) (hNeck n)).tube.map (state n))
        (z - (length n, 0)))
      (stripMap u.map) atTop Floer.closedStrip := by
  have hWindow : ∀ Q : Set Point, IsCompact Q → Q ⊆ Floer.closedStrip →
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ Q,
        dist (stripMap w.map z)
          (stripMap ((T.frames (length n) (hNeck n)).tube.map (state n)) z) < ε ∧
        dist (stripMap u.map z)
          (stripMap ((T.frames (length n) (hNeck n)).tube.map (state n))
            (z - (length n, 0))) < ε := by
    intro Q hQ hStrip ε hε
    obtain ⟨a, ha⟩ := hQ.bddAbove_image
      (show ContinuousOn (fun z : Point ↦ |z.1|) Q from continuous_fst.abs.continuousOn)
    have hDisplacement := eventually_physical_displacement T.toBreakingFrameFamily hδ hi
      length hNeck state regional hSmall hε
    filter_upwards [hDisplacement,
      hLength.eventually (eventually_ge_atTop (2 * (a + 1)))] with n hn hLen z hzQ
    have hz := hStrip hzQ
    have hza := ha (mem_image_of_mem _ hzQ)
    have hP := T.preglue_at.at_length (length n) (hNeck n)
    have hCentral : -(length n / 2) + 1 ≤ z.1 := by
      linarith [(abs_le.1 hza).1]
    have hzEnd : z - (length n, 0) ∈ Floer.closedStrip := by
      simpa [Floer.closedStrip] using hz
    have hBeyond : (z - (length n, 0)).1 ≤ -(length n / 2) - 1 := by
      change z.1 - length n ≤ -(length n / 2) - 1
      linarith [(abs_le.1 hza).2]
    constructor
    · have h := hn z hz
      rw [hP.central z hz hCentral] at h
      exact (dist_comm _ _).trans_lt h
    · have h := hn (z - (length n, 0)) hzEnd
      rw [hP.beyond _ hzEnd hBeyond, sub_add_cancel] at h
      exact (dist_comm _ _).trans_lt h
  constructor
  · apply locallyUniformOn_closedStrip_of_compact
    intro Q hQ hStrip
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    exact (hWindow Q hQ hStrip ε hε).mono fun n hn z hz ↦ (hn z hz).1
  · apply locallyUniformOn_closedStrip_of_compact
    intro Q hQ hStrip
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    exact (hWindow Q hQ hStrip ε hε).mono fun n hn z hz ↦ (hn z hz).2

/-- At a positive breaking, the original corrections converge to the
untranslated continuation component and, after evaluation at `z + (R,0)`,
to the endpoint component, along the entire supplied cofinal sequence. -/
theorem positive_component_values
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (hNeck : ∀ n, T.start ≤ length n)
    (state : ∀ n, StripW1p δ (T.frames (length n) (hNeck n)).planes 4)
    (regional : ∀ n, state n ∈ (T.frames (length n) (hNeck n)).tube.region)
    (hSmall : Tendsto (fun n ↦ ‖state n‖) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn
      (fun n ↦ stripMap ((T.frames (length n) (hNeck n)).tube.map (state n)))
      (stripMap w.map) atTop Floer.closedStrip ∧
    TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap ((T.frames (length n) (hNeck n)).tube.map (state n))
        (z + (length n, 0)))
      (stripMap u.map) atTop Floer.closedStrip := by
  have hWindow : ∀ Q : Set Point, IsCompact Q → Q ⊆ Floer.closedStrip →
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ Q,
        dist (stripMap w.map z)
          (stripMap ((T.frames (length n) (hNeck n)).tube.map (state n)) z) < ε ∧
        dist (stripMap u.map z)
          (stripMap ((T.frames (length n) (hNeck n)).tube.map (state n))
            (z + (length n, 0))) < ε := by
    intro Q hQ hStrip ε hε
    obtain ⟨a, ha⟩ := hQ.bddAbove_image
      (show ContinuousOn (fun z : Point ↦ |z.1|) Q from continuous_fst.abs.continuousOn)
    have hDisplacement := eventually_physical_displacement T.toBreakingFrameFamily hδ hi
      length hNeck state regional hSmall hε
    filter_upwards [hDisplacement,
      hLength.eventually (eventually_ge_atTop (2 * (a + 1)))] with n hn hLen z hzQ
    have hz := hStrip hzQ
    have hza := ha (mem_image_of_mem _ hzQ)
    have hP := T.preglue_at.at_length (length n) (hNeck n)
    have hCentral : z.1 ≤ length n / 2 - 1 := by
      linarith [(abs_le.1 hza).2]
    have hzEnd : z + (length n, 0) ∈ Floer.closedStrip := by
      simpa [Floer.closedStrip] using hz
    have hBeyond : length n / 2 + 1 ≤ (z + (length n, 0)).1 := by
      change length n / 2 + 1 ≤ z.1 + length n
      linarith [(abs_le.1 hza).1]
    constructor
    · have h := hn z hz
      rw [hP.central z hz hCentral] at h
      exact (dist_comm _ _).trans_lt h
    · have h := hn (z + (length n, 0)) hzEnd
      rw [hP.beyond _ hzEnd hBeyond, add_sub_cancel_right] at h
      exact (dist_comm _ _).trans_lt h
  constructor
  · apply locallyUniformOn_closedStrip_of_compact
    intro Q hQ hStrip
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    exact (hWindow Q hQ hStrip ε hε).mono fun n hn z hz ↦ (hn z hz).1
  · apply locallyUniformOn_closedStrip_of_compact
    intro Q hQ hStrip
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    exact (hWindow Q hQ hStrip ε hε).mono fun n hn z hz ↦ (hn z hz).2

end JainFirst.Unconditional.ContinuationJets
