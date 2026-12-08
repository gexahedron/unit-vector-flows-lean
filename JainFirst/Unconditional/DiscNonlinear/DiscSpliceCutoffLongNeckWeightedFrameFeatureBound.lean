module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedDerivativeDilation
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckFeatureJets

/-! Quantitative first jets of a fixed actual marked-disc feature on
the held-scale native source. Unlike the shrinking-annulus freezing
estimate, this comparison covers every positive held insertion scale
on the true core. It does not choose or differentiate a Gram frame. -/

@[expose] public noncomputable section

open Complex Function Metric Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "Point" => (ℝ × ℝ)
local notation "K" => Set.prod (Icc (0 : ℝ) 1) (closedDisc : Set ℂ)

/-- The *unscaled* native Cayley derivative is at most 2 on the
strip arm. This is a different estimate from a times the dilation
on the disc arm, and uses the literal arm inequality ε≤ρ². -/
theorem markedPuncture_stripCore_cayleyDilation_le_two
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {p : Point}
    (hp : p ∈ Floer.closedStrip) (hCore : ‖sideCoordinate upper node p‖ < 1 / 8)
    (hArm : ε ≤ radialRadius ε (sideCoordinate upper node p) ^ 2) :
    ‖fderiv ℝ (discCoordinate upper node ε) p (1,0)‖ ≤ 2 := by
  let ζ := sideCoordinate upper node p
  let ρ := radialRadius ε ζ
  let d := ζ.re ^ 2 + (ζ.im + ε) ^ 2
  have hIm : 0 ≤ ζ.im := sideCoordinate_im_nonneg upper node hp
  have hR : ρ ^ 2 = ε ^ 2 + (ζ.re ^ 2 + ζ.im ^ 2) := by
    rw [radialRadius_sq,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hdLo : ρ ^ 2 ≤ d := by
    dsimp only [d]
    nlinarith [mul_nonneg hIm hε.le]
  have hEd : ε ≤ d := hArm.trans hdLo
  rw [norm_fderiv_discCoordinate_core upper node hε hp hCore]
  change 2 * ε / d ≤ 2
  exact (div_le_iff₀ (hε.trans_le hEd)).2 (mul_le_mul_of_nonneg_left hEd (by norm_num))

/-- The actual time/marked-Cayley feature of one fixed compact marked
lift has the needed bound in either original Cartesian direction.
The derivative and the source germ are within the original closed
strip, including the physical edge. -/
theorem exists_markedPuncture_fixedCayleyFeature_direction_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℂ → E) (hF : ContDiffOn ℝ ∞ F K) :
    ∃ C ≥ (0 : ℝ), ∀ (upper : Bool) (node : ℝ) {ε : ℝ} (_hε : 0 < ε),
      let d := discCoordinate upper node ε
      let χ (p : Point) := F (p.2,d p)
      DifferentiableOn ℝ χ Floer.closedStrip ∧
      ∀ p ∈ Floer.closedStrip, ‖sideCoordinate upper node p‖ < 1/8 →
        ∀ dir : Point, (dir = (1,0) ∨ dir = (0,1)) →
          ‖fderivWithin ℝ χ Floer.closedStrip p dir‖ ≤
            C * (1 + ‖fderiv ℝ d p (1,0)‖) := by
  have hDiskUD : UniqueDiffOn ℝ (closedDisc : Set ℂ) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [closedDisc,interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
      exact nonempty_ball.2 zero_lt_one)
  have hKU : UniqueDiffOn ℝ K :=
    (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)).prod hDiskUD
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (hF.continuousOn_fderivWithin hKU (by simp))
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C,hC,fun upper node ε hε ↦ ?_⟩
  let d := discCoordinate upper node ε
  let g (p : Point) : ℝ × ℂ := (p.2,d p)
  have hMap : MapsTo g Floer.closedStrip K := by
    intro p hp
    exact ⟨hp,mem_closedBall_zero_iff.mpr (discCoordinate_norm_le_one upper node hε hp)⟩
  have hDg (p : Point) (hp : p ∈ Floer.closedStrip) :
      HasFDerivAt g ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ d p)) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk
      (differentiableAt_discCoordinate upper node hε hp).hasFDerivAt
  have hDiff : DifferentiableOn ℝ (F ∘ g) Floer.closedStrip :=
    (hF.differentiableOn (by simp)).comp
      (fun p hp ↦ (hDg p hp).differentiableAt.differentiableWithinAt) hMap
  refine ⟨hDiff,fun p hp hCore dir hDir ↦ ?_⟩
  have hWrite := (((hF.differentiableOn (by simp) (g p) (hMap hp)).hasFDerivWithinAt).comp
    p (hDg p hp).hasFDerivWithinAt hMap).fderivWithin (uniqueDiffOn_closedStrip p hp)
  have hSecond : ‖dir.2‖ ≤ 1 := by
    rcases hDir with rfl | rfl <;> norm_num
  have hSigned : ‖fderiv ℝ d p dir‖ ≤ ‖fderiv ℝ d p (1,0)‖ := by
    rcases hDir with rfl | rfl
    · exact le_rfl
    · change ‖fderiv ℝ (discCoordinate upper node ε) p (0,1)‖ ≤ _
      rw [fderiv_discCoordinate_core_cauchyRiemann upper node hε hp hCore,norm_mul,
        Complex.norm_I,one_mul]
  let y : ℝ × ℂ := (dir.2,fderiv ℝ d p dir)
  have hSize : ‖y‖ ≤ 1 + ‖fderiv ℝ d p (1,0)‖ := by
    change max ‖dir.2‖ ‖fderiv ℝ d p dir‖ ≤ _
    exact max_le (hSecond.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (hSigned.trans (le_add_of_nonneg_left zero_le_one))
  have hDf : ‖fderivWithin ℝ F K (g p)‖ ≤ C :=
    (hM (g p) (hMap hp)).trans (le_max_right _ _)
  change ‖fderivWithin ℝ (F ∘ g) Floer.closedStrip p dir‖ ≤ _
  rw [hWrite]
  change ‖fderivWithin ℝ F K (g p) y‖ ≤ _
  exact ((fderivWithin ℝ F K (g p)).le_opNorm y).trans
    (mul_le_mul hDf hSize (norm_nonneg _) hC)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripCore_cayleyDilation_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripCore_cayleyDilation_le_two

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_markedPuncture_fixedCayleyFeature_direction_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_markedPuncture_fixedCayleyFeature_direction_bound
