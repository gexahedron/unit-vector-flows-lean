module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeProperty
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Native

/-!
# Whole-square closeness from the original broken convergence

Unpack the original convergence predicate once and retain its very same
autonomous representative and reading centres.  Every supplied preglue
chart and normalized neck sequence then has the full-distance conclusion.
The quotient equality is preserved; no separately chosen representative
is identified with the one in the original component readings.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer ContinuationBreakingPreglue ContinuationLimitUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ContinuationData form} {lower upper : ChordInterval → Set M}
  {ends : Bool → StripData form} {lo hi : Bool → Set M}
  {input : HamiltonianChord (ends true) (lo true) (hi true)}
  {output : HamiltonianChord (ends false) (lo false) (hi false)}

/-- The original negative broken convergence supplies precisely the
same representative and readings used by the full preglue comparison. -/
theorem negativeConverges_preglue_closeness
    (h : NativeBreakingPreglueCloseness D lower upper ends lo hi)
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (b : NegativeBoundary D lower upper input.val output)
    (hb : NegativeConverges w b) :
    ∃ (u : {s : Strip (ends false) b.1 output // s.Nonstationary}) (a : ℕ → ℝ),
      JainFirst.NativeInterface.V2.stripPoint (ends false) b.1 output u = b.2.2 ∧
      Tendsto a atTop atBot ∧
      SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) b.2.1.map ∧
      SmoothReading (I := I) (fun n ↦ (w n).map) a u.val.map ∧
      Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (b.2.1.energy + u.val.energy)) ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V],
        ∀ (C : ChordFlowCoordinates (ends false) (lo false) (hi false) b.1.val V)
          (R : ℕ → ℝ),
          Tendsto R atTop atTop →
          Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) →
          (∀ᶠ r : ℝ in atTop, NegativeBreakingPreglueAtLength C b.2.1 u.val r) →
          Tendsto (fun n ↦ dist (w n).map
            (negativeBreakingPreglue C b.2.1 u.val (R n))) atTop (𝓝 0) := by
  rcases hb with ⟨u, a, hu, ha, hc, he, hEnergy⟩
  refine ⟨u, a, hu, ha, hc, he, hEnergy, ?_⟩
  intro V _ _ _ C R hR hNormalized hAt
  exact h.1 input output w b.1 b.2.1 u.val C a R ha hR hNormalized hc he hEnergy hAt

/-- The positive original convergence has the identical same-witness
readback, with the original continuation component left untranslated. -/
theorem positiveConverges_preglue_closeness
    (h : NativeBreakingPreglueCloseness D lower upper ends lo hi)
    (w : ℕ → ContinuationStrip D lower upper input.val output.val)
    (b : PositiveBoundary D lower upper input output.val)
    (hb : PositiveConverges w b) :
    ∃ (u : {s : Strip (ends true) input b.1 // s.Nonstationary}) (a : ℕ → ℝ),
      JainFirst.NativeInterface.V2.stripPoint (ends true) input b.1 u = b.2.2 ∧
      Tendsto a atTop atTop ∧
      SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) b.2.1.map ∧
      SmoothReading (I := I) (fun n ↦ (w n).map) a u.val.map ∧
      Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (b.2.1.energy + u.val.energy)) ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V],
        ∀ (C : ChordFlowCoordinates (ends true) (lo true) (hi true) b.1.val V)
          (R : ℕ → ℝ),
          Tendsto R atTop atTop →
          Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) →
          (∀ᶠ r : ℝ in atTop, PositiveBreakingPreglueAtLength C b.2.1 u.val r) →
          Tendsto (fun n ↦ dist (w n).map
            (positiveBreakingPreglue C b.2.1 u.val (R n))) atTop (𝓝 0) := by
  rcases hb with ⟨u, a, hu, ha, hc, he, hEnergy⟩
  refine ⟨u, a, hu, ha, hc, he, hEnergy, ?_⟩
  intro V _ _ _ C R hR hNormalized hAt
  exact h.2 input output w b.1 b.2.1 u.val C a R ha hR hNormalized hc he hEnergy hAt

end JainFirst.Unconditional.ContinuationPreglueCloseness
