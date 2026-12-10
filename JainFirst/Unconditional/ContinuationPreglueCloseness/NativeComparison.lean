module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeConfinement
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NormalizedControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.Readings
public import JainFirst.Unconditional.ContinuationPreglueCloseness.Windows
public import JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues

/-!
# Entire-square comparison at the original normalized necks

The original smooth readings and original total-energy equality produce
the complementary controls. The physical phase changes only the escaping
centre by a vanishing amount.  The same two maps, matching chord, chart
and literal preglue then give the uniform comparison on the full square.
Neither the central continuation component nor the autonomous limiting
representative is reselected or translated.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer ContinuationBreakingPreglue ContinuationLimitUniqueness ContinuationChordMatching

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "CI" => ChordInterval
local notation "Square" => (CI × CI)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : CI → Set M}
  {ends : Bool → StripData form} {lo hi : Bool → Set M}
  {input : HamiltonianChord (ends true) (lo true) (hi true)}
  {output : HamiltonianChord (ends false) (lo false) (hi false)}

/-- Every original negatively broken sequence is uniformly close on
the whole compactified square to the same retained preglue at the supplied
phase-normalized necks.  The preglue certificate concerns the literal
original maps and chart, and is furnished by the preglue construction. -/
theorem negative_preglue_dist_tendsto_zero
    (hConfinement : NativeBreakingConfinement D lower upper ends lo hi)
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (middle : HamiltonianChord (ends false) (lo false) (hi false))
    (centre : ContinuationStrip D lower upper input.val middle.val)
    (u : Strip (ends false) middle output)
    (C : ChordFlowCoordinates (ends false) (lo false) (hi false) middle.val V)
    (a R : ℕ → ℝ) (ha : Tendsto a atTop atBot) (hR : Tendsto R atTop atTop)
    (hNear : Tendsto (fun n ↦ a n + R n) atTop (𝓝 0))
    (hCentral : SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map)
    (hEndpoint : SmoothReading (I := I) (fun n ↦ (w n).map) a u.map)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)))
    (hAt : ∀ᶠ r : ℝ in atTop, NegativeBreakingPreglueAtLength C centre u r) :
    Tendsto (fun n ↦ dist (w n).map (negativeBreakingPreglue C centre u (R n)))
      atTop (𝓝 0) := by
  let p : ℕ → ℝ → C(CI, M) := fun n ↦ slice (w n)
  have hRead := compactReading_negative_neck (fun n ↦ (w n).map) u.map a R
    hEndpoint.values hNear
  have hLeft (T : ℝ) : TendstoUniformlyOn
      (fun n s ↦ p n (-R n + s)) (slice u.toContinuation) atTop (Icc (-T) T) :=
    compactReading_uniform_slices hRead T
  have hRight (T : ℝ) : TendstoUniformlyOn
      (fun n s ↦ p n ((0 : ℝ) + s)) (slice centre) atTop (Icc (-T) T) :=
    compactReading_uniform_slices hCentral.values T
  have hCtrl (θ : ℝ) (hθ : 0 < θ) :
      ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀, ∀ᶠ n in atTop,
        (∀ s ≤ -R n - T, dist (p n s) output.val < θ) ∧
        (∀ s ≥ (0 : ℝ) + T, dist (p n s) input.val < θ) ∧
        (∀ s ∈ Icc (-R n + T) ((0 : ℝ) - T), dist (p n s) middle.val < θ) := by
    obtain ⟨T₀, hT₀, hT⟩ := negative_complementary_control_at_necks
      p a R output.val middle.val input.val hNear
      (hConfinement.1 input output w middle centre u a ha hCentral hEndpoint hEnergy θ hθ)
    refine ⟨T₀, hT₀, fun T hTT ↦ ?_⟩
    filter_upwards [hT T hTT] with n hn
    simpa only [zero_add, zero_sub] using hn.2
  have hGap : Tendsto (fun n ↦ (0 : ℝ) - -R n) atTop atTop := by
    simpa only [sub_neg_eq_add, zero_add] using hR
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hHalf : 0 < ε / 2 := half_pos hε
  have hQuarter : 0 < ε / 4 := by positivity
  have hComparison := twoLevel_comparison p (slice u.toContinuation) (slice centre)
    (fun n ↦ -R n) (fun _ ↦ 0) output.val middle.val input.val hGap hLeft hRight
    (tendsto_slice_atBot u.toContinuation) (tendsto_slice_atTop u.toContinuation)
    (tendsto_slice_atBot centre) (tendsto_slice_atTop centre) hCtrl (ε / 4) hQuarter
  have hPreglue := hR.eventually
    (eventually_negativePreglue_splice_values C centre u hAt (ε / 4) hQuarter)
  filter_upwards [hComparison, hPreglue, hR.eventually hAt] with n hn hP hCert
  have hAll : ∀ q : Square,
      dist ((w n).map q) (negativeBreakingPreglue C centre u (R n) q) < ε / 2 := by
    apply negativePreglue_global_closeness_of_windows C centre u (w n) hCert hHalf
    · intro s hs t
      have h := hn.1 s (by simpa only [add_zero, neg_div] using hs)
      have ht := (ContinuousMap.dist_apply_le_dist
        (f := p n s) (g := slice u.toContinuation (s - -R n)) t).trans_lt h
      simpa only [p, slice_apply, Strip.toContinuation_map, sub_neg_eq_add,
        show ε / 2 / 2 = ε / 4 by ring] using ht
    · intro s hs t
      have h := hn.2.1 s (by simpa only [add_zero, neg_div] using hs)
      have ht := (ContinuousMap.dist_apply_le_dist
        (f := p n s) (g := slice centre (s - (0 : ℝ))) t).trans_lt h
      simpa only [p, slice_apply, sub_zero, show ε / 2 / 2 = ε / 4 by ring] using ht
    · intro s hs t
      have h := hn.2.2 s (by simpa only [add_zero, neg_div, sub_neg_eq_add] using hs)
      have ht := (ContinuousMap.dist_apply_le_dist (f := p n s) (g := middle.val) t).trans_lt h
      simpa only [p, slice_apply, show ε / 2 / 2 = ε / 4 by ring] using ht
    · simpa only [show ε / 2 / 2 = ε / 4 by ring] using hP
  have hDist : dist (w n).map (negativeBreakingPreglue C centre u (R n)) ≤ ε / 2 :=
    (ContinuousMap.dist_le hHalf.le).2 fun q ↦ (hAll q).le
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
    hDist.trans_lt (half_lt_self hε)

/-- The identical entire-square conclusion for the original positive
breaking, with the positive signed neck and untranslated central map. -/
theorem positive_preglue_dist_tendsto_zero
    (hConfinement : NativeBreakingConfinement D lower upper ends lo hi)
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (middle : HamiltonianChord (ends true) (lo true) (hi true))
    (centre : ContinuationStrip D lower upper middle.val output.val)
    (u : Strip (ends true) input middle)
    (C : ChordFlowCoordinates (ends true) (lo true) (hi true) middle.val V)
    (a R : ℕ → ℝ) (ha : Tendsto a atTop atTop) (hR : Tendsto R atTop atTop)
    (hNear : Tendsto (fun n ↦ a n - R n) atTop (𝓝 0))
    (hCentral : SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map)
    (hEndpoint : SmoothReading (I := I) (fun n ↦ (w n).map) a u.map)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)))
    (hAt : ∀ᶠ r : ℝ in atTop, PositiveBreakingPreglueAtLength C centre u r) :
    Tendsto (fun n ↦ dist (w n).map (positiveBreakingPreglue C centre u (R n)))
      atTop (𝓝 0) := by
  let p : ℕ → ℝ → C(CI, M) := fun n ↦ slice (w n)
  have hRead := compactReading_positive_neck (fun n ↦ (w n).map) u.map a R
    hEndpoint.values hNear
  have hLeft (T : ℝ) : TendstoUniformlyOn
      (fun n s ↦ p n ((0 : ℝ) + s)) (slice centre) atTop (Icc (-T) T) :=
    compactReading_uniform_slices hCentral.values T
  have hRight (T : ℝ) : TendstoUniformlyOn
      (fun n s ↦ p n (R n + s)) (slice u.toContinuation) atTop (Icc (-T) T) :=
    compactReading_uniform_slices hRead T
  have hCtrl (θ : ℝ) (hθ : 0 < θ) :
      ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀, ∀ᶠ n in atTop,
        (∀ s ≤ (0 : ℝ) - T, dist (p n s) output.val < θ) ∧
        (∀ s ≥ R n + T, dist (p n s) input.val < θ) ∧
        (∀ s ∈ Icc ((0 : ℝ) + T) (R n - T), dist (p n s) middle.val < θ) := by
    obtain ⟨T₀, hT₀, hT⟩ := positive_complementary_control_at_necks
      p a R output.val middle.val input.val hNear
      (hConfinement.2 input output w middle centre u a ha hCentral hEndpoint hEnergy θ hθ)
    refine ⟨T₀, hT₀, fun T hTT ↦ ?_⟩
    filter_upwards [hT T hTT] with n hn
    simpa only [zero_add, zero_sub] using hn.2
  have hGap : Tendsto (fun n ↦ R n - (0 : ℝ)) atTop atTop := by
    simpa only [sub_zero] using hR
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hHalf : 0 < ε / 2 := half_pos hε
  have hQuarter : 0 < ε / 4 := by positivity
  have hComparison := twoLevel_comparison p (slice centre) (slice u.toContinuation)
    (fun _ ↦ 0) R output.val middle.val input.val hGap hLeft hRight
    (tendsto_slice_atBot centre) (tendsto_slice_atTop centre)
    (tendsto_slice_atBot u.toContinuation) (tendsto_slice_atTop u.toContinuation)
    hCtrl (ε / 4) hQuarter
  have hPreglue := hR.eventually
    (eventually_positivePreglue_splice_values C centre u hAt (ε / 4) hQuarter)
  filter_upwards [hComparison, hPreglue, hR.eventually hAt] with n hn hP hCert
  have hAll : ∀ q : Square,
      dist ((w n).map q) (positiveBreakingPreglue C centre u (R n) q) < ε / 2 := by
    apply positivePreglue_global_closeness_of_windows C centre u (w n) hCert hHalf
    · intro s hs t
      have h := hn.1 s (by simpa only [zero_add] using hs)
      have ht := (ContinuousMap.dist_apply_le_dist
        (f := p n s) (g := slice centre (s - (0 : ℝ))) t).trans_lt h
      simpa only [p, slice_apply, sub_zero, show ε / 2 / 2 = ε / 4 by ring] using ht
    · intro s hs t
      have h := hn.2.1 s (by simpa only [zero_add] using hs)
      have ht := (ContinuousMap.dist_apply_le_dist
        (f := p n s) (g := slice u.toContinuation (s - R n)) t).trans_lt h
      simpa only [p, slice_apply, Strip.toContinuation_map,
        show ε / 2 / 2 = ε / 4 by ring] using ht
    · intro s hs t
      have h := hn.2.2 s (by simpa only [zero_add] using hs)
      have ht := (ContinuousMap.dist_apply_le_dist (f := p n s) (g := middle.val) t).trans_lt h
      simpa only [p, slice_apply, show ε / 2 / 2 = ε / 4 by ring] using ht
    · simpa only [show ε / 2 / 2 = ε / 4 by ring] using hP
  have hDist : dist (w n).map (positiveBreakingPreglue C centre u (R n)) ≤ ε / 2 :=
    (ContinuousMap.dist_le hHalf.le).2 fun q ↦ (hAll q).le
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
    hDist.trans_lt (half_lt_self hε)

end JainFirst.Unconditional.ContinuationPreglueCloseness
