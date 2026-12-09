module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestConstruction

/-! Several occupied intermediate scales may lie between two already
represented bubbles. The physical attachment is proved through the
actual source samples of the finitely many clean bands and constant
intermediaries, not by assuming the entire neck has small area. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "R2" => (ℝ × ℝ)

/-- A band chain never creates target values not sampled by the original
continuation strips. A clean annulus or a constant intermediary supplies
one of its consecutive distance estimates. -/
structure PhysicalNeckBandChain
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (p q : M) where
  length : ℕ
  sample : ℕ → ℕ → R2
  native : ∀ j ≤ length, ∀ᶠ n in atTop, sample j n ∈ closedStrip
  starts : Tendsto (fun n ↦ stripMap (u (σ n)).map (sample 0 n)) atTop (𝓝 p)
  finishes : Tendsto (fun n ↦ stripMap (u (σ n)).map (sample length n)) atTop (𝓝 q)
  distance_small : ∀ j < length, Tendsto (fun n ↦
    dist (stripMap (u (σ n)).map (sample j n))
      (stripMap (u (σ n)).map (sample (j+1) n))) atTop (𝓝 0)

theorem PhysicalNeckBandChain.mark_eq
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {p q : M} (C : PhysicalNeckBandChain u σ p q) :
    p = q := by
  let v (j n : ℕ) := stripMap (u (σ n)).map (C.sample j n)
  have hdist (j : ℕ) (hj : j ≤ C.length) :
      Tendsto (fun n ↦ dist (v 0 n) (v j n)) atTop (𝓝 0) := by
    induction j with
    | zero => simpa only [dist_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    | succ k ih =>
      have hk : k < C.length := Nat.lt_of_succ_le hj
      have h := (ih hk.le).add (C.distance_small k hk)
      rw [zero_add] at h
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ _ _) h
  have h := hdist C.length le_rfl
  have hpq : Tendsto (fun n ↦ dist (v 0 n) (v C.length n)) atTop (𝓝 (dist p q)) :=
    C.starts.dist C.finishes
  exact dist_eq_zero.1 (tendsto_nhds_unique hpq h)

/-- All of the literal samples and mark comparisons remain valid on
the exact same further original subsequence as any added chart. -/
def PhysicalNeckBandChain.refine
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {p q : M} (C : PhysicalNeckBandChain u σ p q)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    PhysicalNeckBandChain u (σ ∘ τ) p q where
  length := C.length
  sample := fun j ↦ C.sample j ∘ τ
  native := fun j hj ↦ hτ.tendsto_atTop.eventually (C.native j hj)
  starts := C.starts.comp hτ.tendsto_atTop
  finishes := C.finishes.comp hτ.tendsto_atTop
  distance_small := fun j hj ↦ (C.distance_small j hj).comp hτ.tendsto_atTop

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalNeckBandChain.mark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalNeckBandChain.mark_eq

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalNeckBandChain.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalNeckBandChain.refine
