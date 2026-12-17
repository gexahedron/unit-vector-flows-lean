module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison

/-!
# Full-distance closeness for one original continuation problem

This is the original two-sign preglue conclusion, universally quantified
over the actual sequence, its two supplied component readings, the retained
chord-flow coordinates and the supplied normalized neck lengths.  The
normalization is the literal scalar error `R - |a|`; the component maps,
their boundary tracks and the autonomous representative are unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer ContinuationBreakingPreglue ContinuationLimitUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Both original signs of uniform closeness on the entire compactified
square.  Every chart, sequence, component and neck is supplied by the
original breaking problem; no new representative or component is selected. -/
def NativeBreakingPreglueCloseness (D : ContinuationData form)
    (lower upper : ChordInterval → Set M)
    (ends : Bool → StripData form) (lo hi : Bool → Set M) : Prop :=
  (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V],
    ∀ (input : HamiltonianChord (ends true) (lo true) (hi true))
      (output : HamiltonianChord (ends false) (lo false) (hi false))
      (w : ℕ → ContinuationStrip D lower upper input.val output.val)
      (middle : HamiltonianChord (ends false) (lo false) (hi false))
      (centre : ContinuationStrip D lower upper input.val middle.val)
      (u : Strip (ends false) middle output)
      (C : ChordFlowCoordinates (ends false) (lo false) (hi false) middle.val V)
      (a R : ℕ → ℝ),
      Tendsto a atTop atBot → Tendsto R atTop atTop →
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) →
      SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map →
      SmoothReading (I := I) (fun n ↦ (w n).map) a u.map →
      Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)) →
      (∀ᶠ r : ℝ in atTop, NegativeBreakingPreglueAtLength C centre u r) →
      Tendsto (fun n ↦ dist (w n).map (negativeBreakingPreglue C centre u (R n)))
        atTop (𝓝 0)) ∧
  (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V],
    ∀ (input : HamiltonianChord (ends true) (lo true) (hi true))
      (output : HamiltonianChord (ends false) (lo false) (hi false))
      (w : ℕ → ContinuationStrip D lower upper input.val output.val)
      (middle : HamiltonianChord (ends true) (lo true) (hi true))
      (centre : ContinuationStrip D lower upper middle.val output.val)
      (u : Strip (ends true) input middle)
      (C : ChordFlowCoordinates (ends true) (lo true) (hi true) middle.val V)
      (a R : ℕ → ℝ),
      Tendsto a atTop atTop → Tendsto R atTop atTop →
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) →
      SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map →
      SmoothReading (I := I) (fun n ↦ (w n).map) a u.map →
      Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)) →
      (∀ᶠ r : ℝ in atTop, PositiveBreakingPreglueAtLength C centre u r) →
      Tendsto (fun n ↦ dist (w n).map (positiveBreakingPreglue C centre u (R n)))
        atTop (𝓝 0))

/-- The native three-region theorem gives the complete original
preglue conclusion with the supplied absolute-length normalization. -/
theorem nativeBreakingPreglueCloseness_of_confinement
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    {ends : Bool → StripData form} {lo hi : Bool → Set M}
    (h : NativeBreakingConfinement D lower upper ends lo hi) :
    NativeBreakingPreglueCloseness D lower upper ends lo hi := by
  constructor
  · intro V _ _ _ input output w middle centre u C a R ha hR hNormalized
      hCentral hEndpoint hEnergy hAt
    exact negative_preglue_dist_tendsto_zero h w middle centre u C a R ha hR
      (negative_neck_error_of_abs_length_error a R ha hNormalized)
      hCentral hEndpoint hEnergy hAt
  · intro V _ _ _ input output w middle centre u C a R ha hR hNormalized
      hCentral hEndpoint hEnergy hAt
    exact positive_preglue_dist_tendsto_zero h w middle centre u C a R ha hR
      (positive_neck_error_of_abs_length_error a R ha hNormalized)
      hCentral hEndpoint hEnergy hAt

end JainFirst.Unconditional.ContinuationPreglueCloseness
