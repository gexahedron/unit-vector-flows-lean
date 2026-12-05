module

public import JainFirst.Floer.StripDomain
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Elementary analysis on the closed strip for the base-stage neck control

* `uniqueDiffOn_closedStrip`: the closed strip has unique derivatives (reproved here; the
  existing copy in `Native/BlockF2TraceBound.lean` is private).
* `norm_fderivWithin_le_of_window`: a bound on the ordinary derivative at the points of the
  neck window `|s| ≤ 1`, `0 < t < 1`, extends to the derivative within the closed strip at every
  point of the closed window `|s| ≤ 1`, `0 ≤ t ≤ 1`, for a map of class `C¹` on the closed strip
  (continuity of `fderivWithin` and density of the open window in the closed one).
* `norm_fderiv_comp_le`: the chain rule bound.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.StageGluing.Frames.BaseNeck

set_option autoImplicit false

/-- The closed strip has unique derivatives. -/
theorem uniqueDiffOn_closedStrip : UniqueDiffOn ℝ JainFirst.Floer.closedStrip := by
  have heq : JainFirst.Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [JainFirst.Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [heq]
  exact UniqueDiffOn.prod (uniqueDiffOn_univ (𝕜 := ℝ)) (uniqueDiffOn_Icc zero_lt_one)

/-- At a point of the open strip the closed strip is a neighbourhood. -/
theorem closedStrip_mem_nhds {w : ℝ × ℝ} (hw : w.2 ∈ Ioo (0 : ℝ) 1) :
    JainFirst.Floer.closedStrip ∈ 𝓝 w :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw)
    (fun _ hy ↦ Ioo_subset_Icc_self hy)

/-- A derivative bound on the open neck window extends to the derivative within the closed strip
on the closed neck window. -/
theorem norm_fderivWithin_le_of_window {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ × ℝ → X} (hf : ContDiffOn ℝ 1 f JainFirst.Floer.closedStrip) {Λ : ℝ}
    (h : ∀ w : ℝ × ℝ, |w.1| ≤ 1 → w.2 ∈ Ioo (0 : ℝ) 1 → ‖fderiv ℝ f w‖ ≤ Λ)
    {z : ℝ × ℝ} (hz : z ∈ JainFirst.Floer.closedStrip) (hz1 : |z.1| ≤ 1) :
    ‖fderivWithin ℝ f JainFirst.Floer.closedStrip z‖ ≤ Λ := by
  let A : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hAS : A ⊆ JainFirst.Floer.closedStrip := fun w hw ↦ Ioo_subset_Icc_self hw.2
  have hzA : z ∈ closure A := by
    rw [closure_prod_eq, closure_Icc, closure_Ioo zero_ne_one]
    exact ⟨abs_le.mp hz1, hz⟩
  have hcont : ContinuousOn (fderivWithin ℝ f JainFirst.Floer.closedStrip)
      JainFirst.Floer.closedStrip :=
    hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl
  have hle : ∀ w ∈ A, ‖fderivWithin ℝ f JainFirst.Floer.closedStrip w‖ ≤ Λ := by
    intro w hw
    rw [fderivWithin_of_mem_nhds (closedStrip_mem_nhds hw.2)]
    exact h w (abs_le.mpr hw.1) hw.2
  exact ContinuousWithinAt.closure_le
    (f := fun w ↦ ‖fderivWithin ℝ f JainFirst.Floer.closedStrip w‖)
    (g := fun _ ↦ Λ) (x := z) hzA ((hcont z hz).norm.mono hAS) continuousWithinAt_const hle

/-- The chain rule bound. -/
theorem norm_fderiv_comp_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Φ : Y → Z} {ξ : X → Y} {x : X} (hΦ : DifferentiableAt ℝ Φ (ξ x))
    (hξ : DifferentiableAt ℝ ξ x) {N B : ℝ} (hN : ‖fderiv ℝ Φ (ξ x)‖ ≤ N)
    (hB : ‖fderiv ℝ ξ x‖ ≤ B) :
    ‖fderiv ℝ (Φ ∘ ξ) x‖ ≤ N * B := by
  rw [fderiv_comp x hΦ hξ]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hN hB (norm_nonneg _) ((norm_nonneg _).trans hN))

end JainFirst.Unconditional.StageGluing.Frames.BaseNeck
