module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.StripLevelsMatching
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Analysis

/-!
# Index bounds on a realized ordinary strip quotient

The full-state derivative at any represented nonstationary zero has positive
index. The statement applies to fixed-brane pairs regardless of the labels,
including pairs in which the chords are partitioned into different end blocks.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
  {lower upper : BraneData I M}

/-- Every zero of a realized ordinary strip quotient has full index at least
one, because the surjective slice has nonnegative index and the full operator
also contains the physical translation direction. -/
theorem StripChart.Realized.fullIndex_pos {c : StripChart A input output p δ}
    (hc : c.Realized A input output lower upper)
    {b : StripW1p δ c.planes p} (hb : b ∈ c.region) (hz : c.sectionMap b = 0) :
    0 < (fderiv ℝ c.sectionMap b).index := by
  obtain ⟨_, _, _, hOnto, hIndex⟩ := hc.2.2.2.2 b hb hz
  have hDrop := hIndex.2.2.2.2.2.1
  have hNonnegative : 0 ≤ ContinuousLinearMap.index
      (𝕜 := ℝ) (E := c.slice.ker) (F := StripLp (E := E) p)
        ((fderiv ℝ c.sectionMap b).comp c.slice.ker.subtypeL) := by
    rw [ContinuousLinearMap.index_of_surjective _ hOnto]
    positivity
  omega

/-- Chords in distinct end blocks force a strip to be nonstationary. This uses
the actual two endpoint limits of the strip, including for nonconstant chords. -/
theorem nonstationary_of_distinct_chords (u : Strip input output) (h : input ≠ output) :
    u.Nonstationary := by
  by_contra hu
  apply h
  apply Subtype.ext
  have hconst : u.slice = fun _ ↦ u.slice 0 := by
    funext s
    ext t
    exact not_ne_iff.mp (fun hne ↦ hu ⟨s, 0, t, hne⟩)
  have hi := u.tendsto_slice_atInput
  have ho := u.tendsto_slice_atOutput
  rw [hconst] at hi ho
  exact (tendsto_nhds_unique tendsto_const_nhds hi).symm.trans
    (tendsto_nhds_unique tendsto_const_nhds ho)

end JainFirst.NativeInterface.V2
