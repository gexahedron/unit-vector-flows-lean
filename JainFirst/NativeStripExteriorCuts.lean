module

public import JainFirst.NativeStripNeckAtChord
public import JainFirst.StripEndConvergence
import all JainFirst.StripCompactnessEnergy
import all JainFirst.Floer.Strip

/-! # Finite cuts approaching the actual external native strip ends -/

public noncomputable section

open Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}

local notation "T" => Icc (0 : ℝ) 1

/-- For arbitrary provisional exterior cuts, choose farther finite cuts whose
slices tend to the actual external chords and whose discarded original tail
energies tend to zero. This uses per-strip finite energy and genuine endpoint
values on the original compactified squares. -/
theorem exists_hamiltonianStrip_exterior_cuts
    (hω : form.IsSymplectic) (u : ℕ → Strip P input output) (a b : ℕ → ℝ) :
    ∃ l r : ℕ → ℝ, (∀ n, l n < a n ∧ b n < r n) ∧
      Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (l n)) atTop
        (𝓝 (ContinuousMap.const ChordInterval (output.val chordStart))) ∧
      Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (r n)) atTop
        (𝓝 (ContinuousMap.const ChordInterval (input.val chordStart))) ∧
      Tendsto (fun n ↦ ∫ z in Iic (l n) ×ˢ T, stripDensity P (u n).map z) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ z in Ici (r n) ×ˢ T, stripDensity P (u n).map z) atTop (𝓝 0) := by
  let q (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hq₀ : Tendsto q atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let w (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  let g₀ := ContinuousMap.const ChordInterval (output.val chordStart)
  let g₁ := ContinuousMap.const ChordInterval (input.val chordStart)
  have hInput (n : ℕ) : Tendsto (w n).slice atTop (𝓝 g₁) := by
    have hg : (chordFlowStraightenedChord hω input).val = g₁ :=
      ContinuousMap.ext fun t ↦ chordFlowStraightenedChord_apply hω input t
    rw [← hg]
    exact (w n).tendsto_slice_atInput
  have hOutput (n : ℕ) : Tendsto (w n).slice atBot (𝓝 g₀) := by
    have hg : (chordFlowStraightenedChord hω output).val = g₀ :=
      ContinuousMap.ext fun t ↦ chordFlowStraightenedChord_apply hω output t
    rw [← hg]
    exact (w n).tendsto_slice_atOutput
  have hIntegrable (n : ℕ) : IntegrableOn (stripDensity P (u n).map) ((univ : Set ℝ) ×ˢ T) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact (u n).finiteEnergy
  have hL (n : ℕ) : ∃ s < a n, dist ((w n).slice s) g₀ < q n ∧
      dist (∫ z in Iic s ×ˢ T, stripDensity P (u n).map z) 0 < q n :=
    ((eventually_lt_atBot (a n)).and ((Metric.tendsto_nhds.1 (hOutput n) (q n) (hq n)).and
      (Metric.tendsto_nhds.1 (tendsto_stripTailIntegrals_zero (hIntegrable n)).2 (q n) (hq n)))).exists
  have hR (n : ℕ) : ∃ s > b n, dist ((w n).slice s) g₁ < q n ∧
      dist (∫ z in Ici s ×ˢ T, stripDensity P (u n).map z) 0 < q n :=
    ((eventually_gt_atTop (b n)).and ((Metric.tendsto_nhds.1 (hInput n) (q n) (hq n)).and
      (Metric.tendsto_nhds.1 (tendsto_stripTailIntegrals_zero (hIntegrable n)).1 (q n) (hq n)))).exists
  choose l hl hlg hlE using hL
  choose r hr hrg hrE using hR
  refine ⟨l, r, fun n ↦ ⟨hl n, hr n⟩, ?_, ?_, ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    exact (hq₀.eventually (gt_mem_nhds hε)).mono fun n hn ↦ (hlg n).trans hn
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    exact (hq₀.eventually (gt_mem_nhds hε)).mono fun n hn ↦ (hrg n).trans hn
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    exact (hq₀.eventually (gt_mem_nhds hε)).mono fun n hn ↦ (hlE n).trans hn
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  exact (hq₀.eventually (gt_mem_nhds hε)).mono fun n hn ↦ (hrE n).trans hn

end JainFirst.Floer.V4
