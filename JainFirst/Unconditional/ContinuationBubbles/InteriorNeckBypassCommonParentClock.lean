module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCore

/-! Literal original affine ray limits read in the very same selected
compact horizontal source clock. No source map or limit is reselected. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "L" => Complex.equivRealProdCLM

/-- Subtracting the actual real source clock and applying the selected
physical map reads precisely the original strip at the same complex
source point. -/
theorem selected_native_original_value_at_shifted_complex_source
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    selectedBubbleWindowMap u σ s n (L (z-(s n : ℂ))) =
      stripMap (u (σ n)).map (L z) := by
  rw [selectedBubbleWindowMap_eq]
  have hL : L ((s n : ℝ) : ℂ) = (s n,0) := by
    ext <;> simp [Complex.equivRealProdCLM_apply]
  rw [← hL,← map_add,sub_add_cancel]

/-- Original physical parent or child ray convergence transports to
the literal selected source clock without changing its limit. -/
theorem native_original_width_ray_read_at_selected_clock
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} (s : ℕ → ℝ) {c : ℕ → ℂ} {ρ : ℕ → ℝ} {t : ℝ} {x : M}
    (hVal : Tendsto (fun n ↦ stripMap (u (σ n)).map (L (c n+((ρ n*t : ℝ) : ℂ))))
      atTop (𝓝 x)) :
    Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
      (L (c n-(s n : ℂ)+((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 x) := by
  refine hVal.congr fun n ↦ ?_
  rw [show c n-(s n : ℂ)+((ρ n*t : ℝ) : ℂ) =
    (c n+((ρ n*t : ℝ) : ℂ))-(s n : ℂ) by abel,
    selected_native_original_value_at_shifted_complex_source]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_native_original_value_at_shifted_complex_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_native_original_value_at_shifted_complex_source

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_original_width_ray_read_at_selected_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_original_width_ray_read_at_selected_clock
