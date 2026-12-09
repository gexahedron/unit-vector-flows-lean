module

public import JainFirst.J0MarkedSourceSlice
public import JainFirst.PaperFaithful.Pearl2.JointSmoothConvergence
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.StableExtraction3Automorphisms

/-! The actual conformal centre/mark normalization has full source-jet
convergence when the measured contact and boundary mark approach zero and one. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ComplexConjugate ContDiff Topology

namespace JainFirst.Floer.DiscAutomorphism

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

private def inverseDenominator (p : (ℂ × ℂ) × ℂ) : ℂ :=
  (1 - conj p.1.1 * p.1.2) + conj p.1.1 * (p.1.2 - p.1.1) * p.2

private def markedInverseFormula (p : (ℂ × ℂ) × ℂ) : ℂ :=
  (p.1.1 * (1 - conj p.1.1 * p.1.2) + (p.1.2 - p.1.1) * p.2) / inverseDenominator p

private theorem markedInverseFormula_base (z : ℂ) :
    markedInverseFormula ((0, 1), z) = z := by simp [markedInverseFormula, inverseDenominator]

private theorem contDiff_inverseDenominator : ContDiff ℝ ∞ inverseDenominator := by
  have ha : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × ℂ ↦ p.1.1) := contDiff_fst.comp contDiff_fst
  have hw : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × ℂ ↦ p.1.2) := contDiff_snd.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ (fun _ : (ℂ × ℂ) × ℂ ↦ (1 : ℂ)) := contDiff_const
  have hc := Complex.conjCLE.contDiff.comp ha
  exact (h1.sub (hc.mul hw)).add ((hc.mul (hw.sub ha)).mul contDiff_snd)

private theorem contDiffOn_markedInverseFormula :
    ContDiffOn ℝ ∞ markedInverseFormula {p | inverseDenominator p ≠ 0} := by
  have ha : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × ℂ ↦ p.1.1) := contDiff_fst.comp contDiff_fst
  have hw : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × ℂ ↦ p.1.2) := contDiff_snd.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ (fun _ : (ℂ × ℂ) × ℂ ↦ (1 : ℂ)) := contDiff_const
  have hc := Complex.conjCLE.contDiff.comp ha
  have hnum := (ha.mul (h1.sub (hc.mul hw))).add ((hw.sub ha).mul contDiff_snd)
  let S : Set ((ℂ × ℂ) × ℂ) := {p | inverseDenominator p ≠ 0}
  have hn : ContDiffOn ℝ ∞ (fun p : (ℂ × ℂ) × ℂ ↦
      p.1.1 * (1 - conj p.1.1 * p.1.2) + (p.1.2 - p.1.1) * p.2) S := hnum.contDiffOn
  have hd : ContDiffOn ℝ ∞ inverseDenominator S := contDiff_inverseDenominator.contDiffOn
  have hne : MapsTo inverseDenominator S {z : ℂ | z ≠ 0} := fun _ hp ↦ hp
  have hinv : ContDiffOn ℝ ∞ (fun z : ℂ ↦ z⁻¹) {z : ℂ | z ≠ 0} := by
    intro z hz
    have ha : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) z := analyticAt_id.inv hz
    exact (ha.restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  change ContDiffOn ℝ ∞ (fun p : (ℂ × ℂ) × ℂ ↦
    (p.1.1 * (1 - conj p.1.1 * p.1.2) + (p.1.2 - p.1.1) * p.2) / inverseDenominator p) S
  simpa only [div_eq_mul_inv, Function.comp_apply] using hn.mul (hinv.comp hd hne)

private theorem markedInverseFormula_agrees (a : Complex.UnitDisc) (w : discBoundary)
    {z : ℂ} (hz : z ∈ closedDisc) :
    markedInverseFormula (((a : ℂ), (w : ℂ)), z) = (markedNormalization a w).invFun z := by
  let b := blaschkeFactor (a : ℂ) w
  have hb : ‖b‖ = 1 := norm_blaschkeFactor_eq_one a.norm_lt_one.le
    (mem_sphere_zero_iff_norm.1 w.property)
  have hbz : ‖b * z‖ ≤ 1 := by
    rw [norm_mul, hb, one_mul]
    exact mem_closedBall_zero_iff.1 hz
  have ha' : ‖-(a : ℂ)‖ < 1 := by simpa only [norm_neg] using a.norm_lt_one
  have hd : 1 - conj (a : ℂ) * (w : ℂ) ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_sphere_zero_iff_norm.1 w.property).le
      a.norm_lt_one
  have he := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hbz ha'
  change 1 - conj (-(a : ℂ)) * (b * z) ≠ 0 at he
  have hρ : (markedNormalization a w).invFun z = blaschkeFactor (-(a : ℂ)) (b * z) := by
    change blaschkeFactor (-(a : ℂ)) ((b⁻¹)⁻¹ * z) = _
    rw [inv_inv]
  rw [hρ, blaschkeFactor_of_norm_lt_one ha']
  have hb' : b = ((w : ℂ) - a) / (1 - conj (a : ℂ) * w) :=
    blaschkeFactor_of_norm_lt_one a.norm_lt_one _
  rw [hb'] at he ⊢
  unfold markedInverseFormula inverseDenominator
  simp only [map_neg, sub_neg_eq_add, neg_mul] at he ⊢
  field_simp [hd, he]
  ring

/-- When the actual centre and first mark converge to zero and one,
the real within derivatives of every order of the inverse normalizer
converge uniformly throughout the closed source to those of the identity. -/
theorem markedNormalization_inverse_jets (a : ℕ → Complex.UnitDisc) (w : ℕ → discBoundary)
    (ha : Tendsto (fun n ↦ (a n : ℂ)) atTop (𝓝 0))
    (hw : Tendsto (fun n ↦ (w n : ℂ)) atTop (𝓝 1)) (k : ℕ) :
    TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (markedNormalization (a n) (w n)).invFun closedDisc)
      (iteratedFDerivWithin ℝ k id closedDisc) atTop closedDisc := by
  have hS : UniqueDiffOn ℝ closedDisc := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    rw [interior_closedBall _ one_ne_zero]
    exact nonempty_ball.2 one_pos
  have hU : IsOpen {p | inverseDenominator p ≠ 0} :=
    isOpen_ne.preimage contDiff_inverseDenominator.continuous
  have h := JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision.joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn
    hU contDiffOn_markedInverseFormula (ha.prodMk_nhds hw) hS (isCompact_closedBall _ _)
    Subset.rfl (fun _ _ ↦ by simp [inverseDenominator]) k
  refine (h.congr (Eventually.of_forall fun n z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
  · exact iteratedFDerivWithin_congr (fun _ hy ↦ markedInverseFormula_agrees (a n) (w n) hy) hz k
  · exact iteratedFDerivWithin_congr (fun y _ ↦ markedInverseFormula_base y) hz k

end JainFirst.Floer.DiscAutomorphism
