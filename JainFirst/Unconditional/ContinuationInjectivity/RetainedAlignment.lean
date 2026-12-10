module

public import JainFirst.Unconditional.ContinuationInjectivity.Alignment
public import JainFirst.Unconditional.ContinuationJets.Displacement

/-!
# Alignment for the original retained continuation corrections

The original exponential bound in the original weighted source gives
one uniform physical displacement bound through the retained fixed
readout.  The literal preglue formulas then give the full exterior
comparison used by the neck-alignment theorem.  The state function,
frames, radius, ends and original positive weight stay unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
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
  [ProperSpace (F × (Point →L[ℝ] F))]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}

/-- The literal supplied correction maps approach their same preglues
uniformly on the entire closed strip along the real neck parameter.
Only the original source-norm decay and regional membership are inputs. -/
theorem eventually_retained_physical_displacement
    {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane
      input output preglue) (hδ : 0 ≤ δ) (hi : Isometry incl)
    (N : ℝ) (hN : T.start ≤ N) {rate constant : ℝ} (hRate : 0 < rate)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : N ≤ R, ∀ z ∈ Floer.closedStrip,
      dist (stripMap ((T.frames R (hN.trans hR)).tube.map (state R hR)) z)
        (stripMap (preglue R) z) < ε := by
  obtain ⟨η, hη, hDisplacement⟩ := ContinuationJets.exists_uniform_physical_displacement
    (K := K) (lower := lower) (upper := upper) (lowerBrane := lowerBrane)
    (upperBrane := upperBrane) (input := input) (output := output)
    T.coefficients hδ hi hε
  have hExp : Tendsto (fun R : ℝ ↦ Real.exp (-(rate * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hRate)
  have hBound : Tendsto (fun R : ℝ ↦ constant * Real.exp (-(rate * R)))
      atTop (𝓝 0) := by simpa only [mul_zero] using hExp.const_mul constant
  filter_upwards [hBound.eventually (gt_mem_nhds hη)] with R hSmall hR
  exact hDisplacement (T.frames R (hN.trans hR)) (state R hR) (regional R hR)
    ((bound R hR).trans_lt hSmall)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- Whole negative exterior comparison for the exact retained maps.
The right endpoint of this region is the original half-neck cutoff. -/
theorem eventually_negative_retained_outer_approximation
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl)
    (N : ℝ) (hN : T.start ≤ N) {rate constant : ℝ} (hRate : 0 < rate)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval),
      s ≤ -(R / 2) - 1 →
      dist (((T.frames R (hN.trans hR)).tube.map (state R hR)) (stripParameter s, t))
        (u.map (stripParameter (s + R), t)) < ε := by
  filter_upwards [eventually_retained_physical_displacement T.toBreakingFrameFamily
    hδ hi N hN hRate state regional bound hε] with R hClose hR s t hs
  have hz : (s, (t : ℝ)) ∈ Floer.closedStrip := t.property
  have h := hClose hR (s, (t : ℝ)) hz
  rw [(T.preglue_at.at_length R (hN.trans hR)).beyond _ hz hs] at h
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  simpa only [stripMap, Prod.fst_add, Prod.snd_add, add_zero, ht] using h

/-- Whole positive exterior comparison for the exact retained maps,
with the original positive autonomous-component position. -/
theorem eventually_positive_retained_outer_approximation
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl)
    (N : ℝ) (hN : T.start ≤ N) {rate constant : ℝ} (hRate : 0 < rate)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : N ≤ R, ∀ (s : ℝ) (t : ChordInterval),
      R / 2 + 1 ≤ s →
      dist (((T.frames R (hN.trans hR)).tube.map (state R hR)) (stripParameter s, t))
        (u.map (stripParameter (s - R), t)) < ε := by
  filter_upwards [eventually_retained_physical_displacement T.toBreakingFrameFamily
    hδ hi N hN hRate state regional bound hε] with R hClose hR s t hs
  have hz : (s, (t : ℝ)) ∈ Floer.closedStrip := t.property
  have h := hClose hR (s, (t : ℝ)) hz
  rw [(T.preglue_at.at_length R (hN.trans hR)).beyond _ hz hs] at h
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  simpa only [stripMap, Prod.fst_sub, Prod.snd_sub, sub_zero, ht] using h

/-- Equality of literal negative recoveries detects the difference of
their necks using only the original correction bound.  No hypothesis of
physical closeness, source injectivity or calibrated readout remains. -/
theorem negative_retained_necks_close
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl) (hu : u.Nonstationary)
    (N : ℝ) (hN : T.start ≤ N) {rate constant : ℝ} (hRate : 0 < rate)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R)))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∃ hB : N ≤ B,
      ∀ (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R'),
        (T.frames R (hN.trans (hB.trans hR))).tube.map (state R (hB.trans hR)) =
          (T.frames R' (hN.trans (hB.trans hR'))).tube.map (state R' (hB.trans hR')) →
        |R - R'| < η := by
  exact negative_necks_close_of_outer_approximation u hu N
    (fun R hR ↦ (T.frames R (hN.trans hR)).tube.map (state R hR))
    (fun ε hε ↦ eventually_negative_retained_outer_approximation T hδ hi N hN hRate
      state regional bound hε) hη

/-- Equality of literal positive recoveries detects the original neck
difference with the same full carriers, weight, frame and state family. -/
theorem positive_retained_necks_close
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl) (hu : u.Nonstationary)
    (N : ℝ) (hN : T.start ≤ N) {rate constant : ℝ} (hRate : 0 < rate)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R)))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∃ hB : N ≤ B,
      ∀ (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R'),
        (T.frames R (hN.trans (hB.trans hR))).tube.map (state R (hB.trans hR)) =
          (T.frames R' (hN.trans (hB.trans hR'))).tube.map (state R' (hB.trans hR')) →
        |R - R'| < η := by
  exact positive_necks_close_of_outer_approximation u hu N
    (fun R hR ↦ (T.frames R (hN.trans hR)).tube.map (state R hR))
    (fun ε hε ↦ eventually_positive_retained_outer_approximation T hδ hi N hN hRate
      state regional bound hε) hη

end JainFirst.Unconditional.ContinuationInjectivity
