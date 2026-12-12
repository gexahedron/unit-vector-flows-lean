module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
import Mathlib.Analysis.Normed.Group.Bounded

/-! Bounded tests of an actual native parent domain lie in the original
closed strip, including its stored attachment points. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StripPrism EquationPassage ContinuationCentralEquationPassage
  ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Two-sided native clearance, or the literal inward signed boundary
edge, gives uniform physical strip containment of each bounded native
domain test. The test may contain any original attachment point. -/
theorem NativePhysicalChartShape.eventually_affine_bounded_domain_mem_strip
    {c : ℕ → ℂ} {r : ℕ → ℝ} {S A : Set ℂ}
    (shape : NativePhysicalChartShape c r S)
    (hNonzero : ∀ᶠ n in atTop,r n ≠ 0)
    (hScale : Tendsto r atTop (𝓝 0))
    (hA : Bornology.IsBounded A) (hAS : A ⊆ S) :
    ∀ᶠ n in atTop,∀ z ∈ A,
      Complex.equivRealProdCLM (planeRescale (c n) (r n) z) ∈ Floer.closedStrip := by
  obtain ⟨B,_hB,hBound⟩ := hA.exists_pos_norm_le
  have hIm (z : ℂ) (hz : z ∈ A) : |z.im| ≤ B :=
    (Complex.abs_im_le_norm z).trans (hBound z hz)
  have hProduct (n : ℕ) (z : ℂ) (hz : z ∈ A) :
      |r n*z.im| ≤ |r n| *B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hIm z hz) (abs_nonneg _)
  have hCoord (n : ℕ) (z : ℂ) :
      (planeRescale (c n) (r n) z).im = (c n).im+r n*z.im := by
    simp only [planeRescale,Complex.add_im,Complex.smul_im,smul_eq_mul]
  cases hEdge : shape.edge with
  | none =>
    have hClear := shape.planeClearance hEdge
    filter_upwards [hNonzero,hClear.1.eventually_ge_atTop B,
      hClear.2.eventually_ge_atTop B] with n hn hLower hUpper z hz
    have hr : 0 < |r n| := abs_pos.2 hn
    have hLo : B*|r n| ≤ (c n).im := (le_div_iff₀ hr).1 hLower
    have hHi : B*|r n| ≤ 1-(c n).im := (le_div_iff₀ hr).1 hUpper
    have hAbs : |r n*z.im| ≤ B*|r n| := by
      simpa only [mul_comm] using hProduct n z hz
    change (planeRescale (c n) (r n) z).im ∈ Icc (0:ℝ) 1
    rw [hCoord]
    exact ⟨by linarith only [hLo,(abs_le.1 hAbs).1],
      by linarith only [hHi,(abs_le.1 hAbs).2]⟩
  | some top =>
    have hDom : S = boundaryHalfPlane := by
      simpa only [hEdge,compactRootDomain] using shape.domain_eq
    have hSmallLimit : Tendsto (fun n ↦ |r n| *B) atTop (𝓝 0) := by
      simpa only [abs_zero,zero_mul] using hScale.abs.mul_const B
    filter_upwards [shape.literalEdge top hEdge,shape.signedEdge top hEdge,
      hSmallLimit.eventually (Iio_mem_nhds zero_lt_one)]
      with n hLiteral hSign hSmall z hz
    have hz' : 0 ≤ z.im := by
      have h := hAS hz
      rw [hDom] at h
      exact h
    have hAbs : |r n*z.im| < 1 := (hProduct n z hz).trans_lt hSmall
    change (planeRescale (c n) (r n) z).im ∈ Icc (0:ℝ) 1
    cases top
    · change (c n).im = 0 at hLiteral
      change 0 < r n at hSign
      rw [hCoord,hLiteral]
      have hNonneg : 0 ≤ r n*z.im := mul_nonneg hSign.le hz'
      exact ⟨by linarith only [hNonneg],
        by linarith only [(abs_lt.1 hAbs).2]⟩
    · change (c n).im = 1 at hLiteral
      change r n < 0 at hSign
      rw [hCoord,hLiteral]
      have hNonpos : r n*z.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hSign.le hz'
      exact ⟨by linarith only [(abs_lt.1 hAbs).1],
        by linarith only [hNonpos]⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.eventually_affine_bounded_domain_mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.eventually_affine_bounded_domain_mem_strip
