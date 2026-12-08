module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckActualJets
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceControlledInsertionMatrix
import Mathlib.Analysis.Calculus.MeanValue

/-! Vanishing finite-feature jets on the same physical middle annulus.
A fixed smooth marked-disc lift (including its literal time and raw frame
matrix) can be used directly here. No feature range or scale-dependent
change of model is introduced. -/

@[expose] public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Point" => ℝ × ℝ
local notation "K" => Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform value and measured first-jet errors for the actual compact
feature composed with the published insertion. In particular a fixed
disc frame is *asymptotically stationary* in this window, not merely
uniformly bounded. -/
theorem exists_discMiddleAnnulus_fixed_feature_freeze
    (F : ℝ × ℂ → E) (hF : ContDiffOn ℝ ∞ F K) :
    ∃ C ≥ (0 : ℝ), ∀ (upper : Bool) (node R : ℝ), 0 < R →
      Real.exp (-R) < 1 / 8 → ∀ p ∈ Floer.closedStrip,
      Real.exp (-2 * R) ≤ ‖sideCoordinate upper node p‖ →
      ‖sideCoordinate upper node p‖ ≤ Real.exp (-R) →
      let ε := Real.exp (-3 * R)
      ‖F (p.2,discCoordinate upper node ε p) - F (sideTime upper,1)‖ ≤ C * Real.exp (-R) ∧
      faceSourceFactor upper node ε p *
        ‖fderivWithin ℝ (fun z : Point ↦ F (z.2,discCoordinate upper node ε z))
          Floer.closedStrip p‖ ≤ C * Real.exp (-R) := by
  have hDiskUD : UniqueDiffOn ℝ (closedDisc : Set ℂ) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [closedDisc,interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
      exact nonempty_ball.2 zero_lt_one)
  have hKU : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)).prod hDiskUD
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)
  have hCv : Convex ℝ K := (convex_Icc _ _).prod (convex_closedBall _ _)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn_fderivWithin hKU (by simp))
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hCb (q : ℝ × ℂ) (hq : q ∈ K) : ‖fderivWithin ℝ F K q‖ ≤ C :=
    (hM q hq).trans (le_max_right _ _)
  refine ⟨10 * C,by positivity,fun upper node R hR hhead p hp hin hout ↦ ?_⟩
  let ε := Real.exp (-3 * R)
  let r := ‖sideCoordinate upper node p‖
  let ξ := discCoordinate upper node ε
  let a := faceSourceFactor upper node ε p
  let g (z : Point) : ℝ × ℂ := (z.2, ξ z)
  have hε : 0 < ε := Real.exp_pos _
  have hapos : 0 ≤ a := (faceSourceFactor_pos upper node hε p).le
  have hmap : MapsTo g Floer.closedStrip K := by
    intro z hz
    refine ⟨hz,?_⟩
    rw [mem_closedBall_zero_iff]
    exact discCoordinate_norm_le_one upper node hε hz
  have hq₀ : ((sideTime upper),(1 : ℂ)) ∈ K := by
    constructor
    · cases upper <;> simp [sideTime]
    · exact mem_closedBall_zero_iff.mpr (by simp)
  obtain ⟨hTime,hVal,hJet⟩ :=
    discMiddleAnnulus_exact_scaled_cutoff_jets upper node hR hhead hp hin hout
  have hv : ‖g p - (sideTime upper, (1 : ℂ))‖ ≤ 2 * Real.exp (-R) := by
    change max ‖p.2-sideTime upper‖ ‖ξ p-1‖ ≤ _
    have hTime' : ‖p.2-sideTime upper‖ ≤ Real.exp (-R) := by
      simpa only [Real.norm_eq_abs] using hTime
    exact max_le (hTime'.trans (by linarith [Real.exp_pos (-R)])) hVal
  constructor
  · have hFV := hCv.norm_image_sub_le_of_norm_fderivWithin_le
      (hF.differentiableOn (by simp)) hCb hq₀ (hmap hp)
    exact hFV.trans ((mul_le_mul_of_nonneg_left hv hC).trans (by
      calc
        C * (2 * Real.exp (-R)) ≤ C * (10 * Real.exp (-R)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-R)]) hC
        _ = 10 * C * Real.exp (-R) := by ring))
  · have hg : HasFDerivAt g ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ ξ p)) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk
        (differentiableAt_discCoordinate upper node hε hp).hasFDerivAt
    have hclosed := (((hF.differentiableOn (by simp) (g p) (hmap hp)).hasFDerivWithinAt).comp
      p hg.hasFDerivWithinAt hmap).fderivWithin (uniqueDiffOn_closedStrip p hp)
    have hprod : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ ξ p)‖ ≤
        1 + ‖fderiv ℝ ξ p‖ := by
      rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def]
      exact max_le ((ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ).trans
          (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_left zero_le_one)
    have hraw : ‖fderivWithin ℝ (F ∘ g) Floer.closedStrip p‖ ≤ C * (1 + ‖fderiv ℝ ξ p‖) := by
      rw [hclosed]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hCb (g p) (hmap hp)) hprod (norm_nonneg _) hC)
    have hεr : ε ≤ r := (Real.exp_le_exp.mpr (by linarith)).trans hin
    have ha : a ≤ 2 * Real.exp (-R) := by
      have he := (discAnnulus_faceSourceFactor_div_radius upper node hε hεr
        (hout.trans hhead.le)).2
      exact ((div_le_iff₀ (hε.trans_le hεr)).1 he).trans
        (mul_le_mul_of_nonneg_left hout (by norm_num))
    change a * ‖fderivWithin ℝ (F ∘ g) Floer.closedStrip p‖ ≤ _
    calc
      _ ≤ a * (C * (1 + ‖fderiv ℝ ξ p‖)) := mul_le_mul_of_nonneg_left hraw hapos
      _ = C * (a + a * ‖fderiv ℝ ξ p‖) := by ring
      _ ≤ C * (2 * Real.exp (-R) + 8 * Real.exp (-R)) :=
        mul_le_mul_of_nonneg_left (add_le_add ha hJet) hC
      _ = _ := by ring

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_discMiddleAnnulus_fixed_feature_freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_discMiddleAnnulus_fixed_feature_freeze
