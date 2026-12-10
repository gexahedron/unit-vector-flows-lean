module

public import JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows
public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBands
public import Mathlib.Topology.Sequences
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Filter.Finite

/-! Choose an actual nearest child before constructing its neck packet,
and retain a nonzero complex direction in an occupied radial regime.
Every choice is a strict subsequence of the original source clock. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

/-- A fixed member of a nonempty finite family is nearest along one
strict subsequence, with comparison against every member of that same
family. No tie-breaking condition or restricted subfamily is needed. -/
theorem exists_strict_nearest_finite_probe
    {J X : Type*} [PseudoMetricSpace X]
    (s : Set J) (hs : s.Finite) (hne : s.Nonempty)
    (center : J → ℕ → X) (x : ℕ → X) :
    ∃ i ∈ s, ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ j ∈ s, ∀ n,
        dist (x (τ n)) (center i (τ n)) ≤ dist (x (τ n)) (center j (τ n)) := by
  classical
  have hMin (n : ℕ) : ∃ i ∈ s, ∀ j ∈ s,
      dist (x n) (center i n) ≤ dist (x n) (center j n) :=
    Set.exists_min_image s (fun i ↦ dist (x n) (center i n)) hs hne
  have hFrequent : ∃ᶠ n in atTop, ∃ i ∈ s, ∀ j ∈ s,
      dist (x n) (center i n) ≤ dist (x n) (center j n) :=
    (Eventually.of_forall hMin).frequently
  obtain ⟨i,hi,hFreq⟩ := hs.frequently_exists.mp hFrequent
  obtain ⟨τ,hτ,hClose⟩ := extraction_of_frequently_atTop hFreq
  exact ⟨i,hi,τ,hτ,fun j hj n ↦ hClose n j hj⟩

section ActualForest

variable {E H M ρ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N} {roots : ρ → NativeBubbleRootDatum form}

/-- The nearest choice includes all actual direct children at the
specified parent mark, including any plane children of a disc parent.
The original parent map, centers, and index set are not replaced. -/
theorem MatchedNativeBubbleForest.exists_strict_nearest_direct_child_probe
    (F : MatchedNativeBubbleForest P roots) (parent : Fin N) (q : ℂ)
    (hChild : ∃ j, F.parent j = some (parent,q)) (x : ℕ → ℂ) :
    ∃ inner, F.parent inner = some (parent,q) ∧
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∀ j, F.parent j = some (parent,q) → ∀ n,
          dist (x (τ n)) (P.center inner (τ n)) ≤
            dist (x (τ n)) (P.center j (τ n)) := by
  classical
  let s : Set (Fin N) := {j | F.parent j = some (parent,q)}
  have hne : s.Nonempty := hChild
  exact exists_strict_nearest_finite_probe s s.toFinite hne P.center x

end ActualForest

/-- A complex sequence whose norm has a positive finite limit has a
nonzero convergent direction on a strict subsequence. This uses compact
closed balls in the actual finite-dimensional source coordinate. -/
theorem exists_strict_complex_limit_of_norm
    (v : ℕ → ℂ) {a : ℝ} (ha : 0 < a)
    (hNorm : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 a)) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ = a ∧
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (v ∘ τ) atTop (𝓝 z) := by
  have hBound : ∀ᶠ n in atTop, v n ∈ closedBall (0:ℂ) (a+1) := by
    filter_upwards [hNorm.eventually (gt_mem_nhds (lt_add_one a))] with n hn
    simpa only [mem_closedBall,dist_zero_right] using le_of_lt hn
  obtain ⟨z,_hzBall,τ,hτ,hlim⟩ :=
    (isCompact_closedBall (0:ℂ) (a+1)).tendsto_subseq' hBound.frequently
  have hzNorm : ‖z‖ = a :=
    tendsto_nhds_unique hlim.norm (hNorm.comp hτ.tendsto_atTop)
  have hz : z ≠ 0 := by
    intro hz
    have hzero : (0:ℝ) = a := by simpa only [hz,norm_zero] using hzNorm
    exact (ne_of_gt ha) hzero.symm
  exact ⟨z,hz,hzNorm,τ,hτ,hlim⟩

/-- Comparability of a literal probe distance with an eventually
positive retained width supplies the nonzero complex limit required by
the occupied-lens consumer. Both centers and the width are merely
reindexed by the returned strict selector. -/
theorem exists_strict_occupied_complex_probe_limit
    (x center : ℕ → ℂ) (width : ℕ → ℝ)
    (hWidth : ∀ᶠ n in atTop, 0 < width n)
    (hComparable : RadialComparable (fun n ↦ dist (x n) (center n)) width) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ z : ℂ, z ≠ 0 ∧
      Tendsto (fun n ↦ (x (τ n)-center (τ n))/(width (τ n):ℂ))
        atTop (𝓝 z) := by
  obtain ⟨a,ha,hRatio⟩ := hComparable
  let v (n : ℕ) : ℂ := (x n-center n)/(width n:ℂ)
  have hNorm : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 a) := by
    refine hRatio.congr' ?_
    filter_upwards [hWidth] with n hn
    simp only [v,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,dist_eq_norm]
  obtain ⟨z,hz,_hzNorm,τ,hτ,hlim⟩ := exists_strict_complex_limit_of_norm v ha hNorm
  exact ⟨τ,hτ,z,hz,hlim⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_strict_nearest_finite_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_strict_nearest_finite_probe

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.exists_strict_nearest_direct_child_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.exists_strict_nearest_direct_child_probe

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_strict_complex_limit_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_strict_complex_limit_of_norm

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_strict_occupied_complex_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_strict_occupied_complex_probe_limit
