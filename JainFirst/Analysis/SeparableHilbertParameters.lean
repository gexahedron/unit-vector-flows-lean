module

public import JainFirst.Analysis.SmoothHilbertParameterBall
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin

/-! Second countability of the selected Hilbert parameter. -/

public noncomputable section

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

/-- Actual finite rational sequences are dense in the selected Hilbert norm. -/
theorem separableSpace_hilbertParameters : SeparableSpace HilbertParameters := by
  classical
  let P := Σ s : Finset ℕ, s → ℚ
  let f (s : Finset ℕ) (x : s → ℝ) : HilbertParameters :=
    ∑ i : s, lp.single 2 i.val (x i)
  let F (q : P) := f q.1 (fun i ↦ (q.2 i : ℝ))
  refine SeparableSpace.of_denseRange F (fun a ↦ ?_)
  rw [← closure_closure (s := range F)]
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) a)
    (Eventually.of_forall fun s ↦ ?_)
  let b : s → ℝ := fun i ↦ a i.val
  have hpartial : ∑ i ∈ s, lp.single 2 i (a i) = f s b := by
    symm
    exact Finset.sum_attach s (fun i ↦ lp.single 2 i (a i))
  have hCont : Continuous (f s) := by
    unfold f
    apply continuous_finsetSum
    intro i _
    exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 i.val).continuous.comp
      (continuous_apply i)
  have hDense : DenseRange (fun x : s → ℚ ↦ fun i ↦ (x i : ℝ)) :=
    DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
  rw [hpartial]
  refine closure_mono ?_ (mem_closure_image hCont.continuousAt (hDense b))
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨⟨s, x⟩, rfl⟩

theorem secondCountableTopology_hilbertParameters : SecondCountableTopology HilbertParameters := by
  let _ := separableSpace_hilbertParameters
  infer_instance

end JainFirst.Analysis
