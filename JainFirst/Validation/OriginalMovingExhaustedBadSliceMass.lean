module

public import JainFirst.Unconditional.MovingHomotopyLevels.Maximal
public import JainFirst.Unconditional.MovingHomotopyLevels.Footprint
public import JainFirst.Unconditional.ContinuationChordMatching.Generic
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ResidualWindowVanishing

/-!
# Exact original exhausted mass at every fixed offset of a bad slice

PRIVATE SOURCE ONLY; compiler and the literal Std3 guard are UNRUN.
Public source pin: 987f220b4b91eb3f6b2aa2e629ee999781914e74.

The original varying native sequence u, the held F.seq, all F.all centres
and the supplied bad-slice reindexing nu are retained. No main-chain
extraction is performed. A fixed offset does not destroy escape, so the
same radius-two ORIGINAL physical mass tends to zero at a_k + r.

This is one concrete prerequisite of the dependent three-band
near-chord contradiction. It is not yet a compact-window cover estimate,
a new limit extraction, a zero-energy profile, chord matching or no loss.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Private.OriginalMovingExhaustedBadSliceMass

open JainFirst.Floer
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M}
  {input output : ℕ → C(ChordInterval, M)}

/-- Every fixed longitudinal offset of the alleged bad slice has zero
original native footprint mass along the SAME held bad refinement. -/
theorem exhausted_original_mass_tendsto_zero_at_fixed_offset
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (input n) (output n))
    {J : Type} [Fintype J] {prescribed : J → ℕ → ℝ}
    {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ}
    (F : Extra prescribed P N)
    (hEx : Exhausts (mass u) F)
    {ν : ℕ → ℕ} (hν : StrictMono ν) {a : ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun k ↦ |a k - F.all i (ν k)|) atTop atTop)
    (r : ℝ) :
    Tendsto (fun k ↦ mass u (F.seq (ν k)) (a k + r)) atTop (𝓝 0) := by
  have hn (n : ℕ) (s : ℝ) : 0 ≤ mass u n s := by
    have h := continuationNativeWindowMass_nonneg (fun _ : ℕ ↦ u n)
      (W := disc) disc_compact.measurableSet disc_strip 0 s
    simpa only [continuationNativeWindowMass,mass,
      shiftedContinuationWindow_integral] using h
  have hres : ∀ b : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |b n - F.all i n|) atTop atTop) →
      Tendsto (fun n ↦ mass u (F.seq n) (b n)) atTop (𝓝 0) := by
    intro b hb
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨R,hR,hm⟩ := hEx ε hε
    have hfar : ∀ᶠ n in atTop, ∀ i, R ≤ |b n - F.all i n| :=
      eventually_all.2 fun i ↦ (hb i).eventually (eventually_ge_atTop R)
    filter_upwards [hm,hfar] with n hm' hf
    have h := hm' (b n) hf
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (hn (F.seq n) (b n))] using h
  have hfar (i : J ⊕ Fin N) :
      Tendsto (fun k ↦ |(a k + r) - F.all i (ν k)|) atTop atTop := by
    refine tendsto_atTop.2 fun A ↦ ?_
    filter_upwards [(ha i).eventually (eventually_ge_atTop (A + |r|))] with k hk
    have htri := abs_add_le (a k + r - F.all i (ν k)) (-r)
    have heq : (a k + r - F.all i (ν k)) + -r = a k - F.all i (ν k) := by ring
    rw [heq,abs_neg] at htri
    linarith
  exact tendsto_zero_of_escaping_subsequence F.all
    (fun n s ↦ mass u (F.seq n) s) hres hν hfar

end JainFirst.Private.OriginalMovingExhaustedBadSliceMass

/-- info: 'JainFirst.Private.OriginalMovingExhaustedBadSliceMass.exhausted_original_mass_tendsto_zero_at_fixed_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingExhaustedBadSliceMass.exhausted_original_mass_tendsto_zero_at_fixed_offset
