module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestConstruction

/-! A true intermediate width below the nearest ancestor is below
all old ancestors. This supplies the ancestor hypotheses of the
clean-lens pressure and signed no-repeat arguments from the actual
forest geometry, instead of assuming a simultaneous scale cap. -/

@[expose] public noncomputable section

open Filter Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}

/-- Transfer the scale bound from the actual nearest represented chart
to every represented ancestor whose marked hole contains the child. -/
theorem immediateNativeAncestor.lens_below_all
    {i j : Fin N} {d : ℕ → ℝ}
    (hNear : immediateNativeAncestor P i j)
    (hWidth : Tendsto (fun n ↦ d n / P.scale j n) atTop (𝓝 0)) :
    ∀ k, NativeAffineParent P.center P.scale P.attachment i k →
      Tendsto (fun n ↦ d n / P.scale k n) atTop (𝓝 0) := by
  intro k hk
  by_cases he : k = j
  · simpa only [he] using hWidth
  obtain ⟨_,_,_,hBelow⟩ := hNear.2 k hk he
  change Tendsto (fun n ↦ P.scale j n / P.scale k n) atTop (𝓝 0) at hBelow
  have hm := hWidth.mul hBelow
  rw [zero_mul] at hm
  refine hm.congr' ?_
  filter_upwards [P.scale_nonzero j,P.scale_nonzero k] with n hj hk
  field_simp

/-- Either known nearest-parent width or absence of any parent is
enough for the exact clean-lens ancestor premise. -/
theorem native_forest_lens_ancestor_control
    {i : Fin N} {d : ℕ → ℝ}
    (hCases : (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) ∨
       ∃ j, immediateNativeAncestor P i j ∧
         Tendsto (fun n ↦ d n / P.scale j n) atTop (𝓝 0)) :
    ∀ k z, z ∈ P.attachment k →
      Tendsto (fun n ↦ (P.center i n - P.center k n) / (P.scale k n : ℂ)) atTop (𝓝 z) →
      Tendsto (fun n ↦ P.scale i n / P.scale k n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n / P.scale k n) atTop (𝓝 0) := by
  intro k z hZ hPt hSc
  have hParent : NativeAffineParent P.center P.scale P.attachment i k := ⟨z,hZ,hPt,hSc⟩
  rcases hCases with hRoot | ⟨j,hNear,hWidth⟩
  · exact False.elim (hRoot ⟨k,hParent⟩)
  · exact immediateNativeAncestor.lens_below_all hNear hWidth k hParent

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.immediateNativeAncestor.lens_below_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.immediateNativeAncestor.lens_below_all

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_forest_lens_ancestor_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_forest_lens_ancestor_control
