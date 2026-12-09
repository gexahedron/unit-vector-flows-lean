module

public import JainFirst.Floer.BrokenStrips

/-!
# Retain the original shifts in the breaking relation

This is the literal original breaking relation with its translation
centres exposed. The accepted ordinary-stage profile construction supplies
its smooth convergence clauses; no coordinate-jet proof is duplicated.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeBaseIndexTwoBreaking

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The literal clauses of `StripConvergesWithoutBubbles`, with the
translations supplied rather than hidden under an existential. This
lets the ordered-level consumer retain its original centre sequences. -/
def ConvergesWithShifts
    {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em]
    [TopologicalSpace Hm] {I : ModelWithCorners ℝ Em Hm}
    [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord D L₀ L₁}
    (u : ℕ → Strip D input output) (b : BrokenStrip input output)
    (shift : Fin b.length → ℕ → ℝ) : Prop :=
  (∀ i j, i < j → Tendsto (fun n ↦ shift j n - shift i n) atTop atTop) ∧
    (∀ i, let f := fun n (z : ℝ × ℝ) ↦ stripMap (u n).map (z.1 + shift i n, z.2)
      let g := stripMap (b.level i).map
      TendstoLocallyUniformlyOn f g atTop closedStrip ∧
      ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
        K ⊆ closedStrip ∩ g ⁻¹' (extChartAt I x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ f n) closedStrip)
          (iteratedFDerivWithin ℝ k (extChartAt I x ∘ g) closedStrip) atTop K) ∧
    Tendsto (fun n ↦ (u n).energy) atTop (𝓝 b.energy) ∧
    (∀ᶠ n in atTop, (u n).polygonClass = b.polygonClass)

/-- Forget only the name of the translations. All convergence clauses
remain the original ones. -/
theorem ConvergesWithShifts.convergesWithoutBubbles
    {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em]
    [TopologicalSpace Hm] {I : ModelWithCorners ℝ Em Hm}
    [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord D L₀ L₁}
    {u : ℕ → Strip D input output} {b : BrokenStrip input output}
    {shift : Fin b.length → ℕ → ℝ} (h : ConvergesWithShifts u b shift) :
    StripConvergesWithoutBubbles u b := ⟨shift, h⟩

end JainFirst.Unconditional.NativeBaseIndexTwoBreaking
