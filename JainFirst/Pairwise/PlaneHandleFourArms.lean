module

public import JainFirst.Pairwise.PlaneHandleTails
import all JainFirst.Pairwise.PlaneHandleTails

/-!
# The four actual source arms of the completed plane handle

On a nonzero retained transverse slice, the remaining circle coordinate runs
through `(-1,1)`. The retained planar coordinate is strictly increasing and
onto the real line. Surjectivity comes from the already constructed actual
tail preimages; no additional asymptotic or inverse data are assumed.

The forward formula below uses `R < |t|`, which is the threshold required by
small transverse overlap strips. These are coordinates before applying the
annulus chart; no global real longitude on the periodic torus is asserted.
-/

@[expose] public noncomputable section

open Set Topology TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The factor in the orientation determinant has positive sign throughout
the punctured circle coordinate interval. -/
theorem outgoingStretch_orientation_factor_pos {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 < (1 - r ^ 2) * deriv outgoingStretch r + r * outgoingStretch r := by
  have hroot : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hd : 0 < deriv outgoingStretch r := by
    linarith [outgoingStretch_deriv_lower hr.1]
  have hrf : 0 ≤ r * outgoingStretch r := by
    by_cases hn : r < 0
    · exact mul_nonneg_of_nonpos_of_nonpos hn.le (outgoingStretch_neg ⟨hr.1, hn⟩).le
    · rw [outgoingStretch_eq_self (by linarith [le_of_not_gt hn])]
      exact mul_self_nonneg r
  exact add_pos_of_pos_of_nonneg (mul_pos hroot hd) hrf

/-- The existing scalar outgoing chart is strictly increasing also on the
positive half of the circle coordinate interval. -/
theorem outgoingBaseSlice_deriv_pos_full {R : ℝ} (hR : 0 < R) (t : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 < deriv (outgoingBaseSlice R t) r := by
  rw [(hasDerivAt_outgoingBaseSlice hR t hr).deriv]
  have hrf : 0 ≤ r * outgoingStretch r := by
    by_cases hn : r < 0
    · exact mul_nonneg_of_nonpos_of_nonpos hn.le (outgoingStretch_neg ⟨hr.1, hn⟩).le
    · rw [outgoingStretch_eq_self (by linarith [le_of_not_gt hn])]
      exact mul_self_nonneg r
  have hc : 0 ≤ r * outgoingStretch r / (Real.sqrt (1 - r ^ 2)) ^ 2 :=
    div_nonneg hrf (sq_nonneg _)
  have hfirst := mul_nonneg (scaled_deriv_mul_nonneg hR (t / Real.sqrt (1 - r ^ 2))) hc
  have hsecond : 0 < scaled R (t / Real.sqrt (1 - r ^ 2)) * deriv outgoingStretch r :=
    mul_pos (scaled_pos hR _) (by linarith [outgoingStretch_deriv_lower hr.1])
  linarith

theorem strictMonoOn_outgoingBaseSlice_full {R : ℝ} (hR : 0 < R) (t : ℝ) :
    StrictMonoOn (outgoingBaseSlice R t) (Ioo (-1 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1)
  · intro r hr
    exact (contDiffAt_outgoingBaseSlice R t hr).continuousAt.continuousWithinAt
  · intro r hr
    exact outgoingBaseSlice_deriv_pos_full hR t (interior_subset hr)

/-- The planar coordinate at fixed retained transverse coordinate. -/
def fourArmSlice (t r : ℝ) : ℝ :=
  |t| * outgoingStretch r / Real.sqrt (1 - r ^ 2)

/-- On a straight tail the existing slice formula has exactly this form. -/
theorem outgoingBaseSlice_eq_fourArmSlice {R t : ℝ} (hR : 0 < R) (ht : R < |t|)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    outgoingBaseSlice R t r = fourArmSlice t r := by
  have hs := outgoingRoot_pos hr
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - r ^ 2 by nlinarith [hr.1, hr.2])
  have hsle : Real.sqrt (1 - r ^ 2) ≤ 1 := by nlinarith [sq_nonneg r]
  have hbound : |t| ≤ |t / Real.sqrt (1 - r ^ 2)| := by
    rw [abs_div, abs_of_pos hs]
    exact (le_div_iff₀ hs).mpr (mul_le_of_le_one_right (abs_nonneg t) hsle)
  rw [outgoingBaseSlice, scaled_eq_abs_of_radius_le hR (ht.le.trans hbound),
    abs_div, abs_of_pos hs, fourArmSlice]
  ring

/-- Each nonzero retained slice is strictly increasing in the actual circle
coordinate, across both the incoming and outgoing regions. -/
theorem strictMonoOn_fourArmSlice {R t : ℝ} (hR : 0 < R) (ht : R < |t|) :
    StrictMonoOn (fourArmSlice t) (Ioo (-1 : ℝ) 1) := by
  intro a ha b hb hab
  rw [← outgoingBaseSlice_eq_fourArmSlice hR ht ha,
    ← outgoingBaseSlice_eq_fourArmSlice hR ht hb]
  exact strictMonoOn_outgoingBaseSlice_full hR t ha hb hab

/-- The transverse coordinate never has greater absolute value than the
longitudinal source parameter. -/
theorem abs_stretchedHandleBase_snd_le (R : ℝ) (p : ℝ × Circle) :
    |(stretchedHandleBase R p).2| ≤ |p.1| := by
  have hc : |(p.2 : ℂ).im| ≤ 1 :=
    (Complex.abs_im_le_norm (p.2 : ℂ)).trans_eq (Circle.norm_coe p.2)
  change |p.1 * (p.2 : ℂ).im| ≤ _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg p.1) hc

/-- Every actual source point with nonzero transverse coordinate has an
interior circle coordinate and the displayed recovered source parameter. -/
theorem completedTrace_fourArm_source_coordinates {R : ℝ} (hR : 0 < R)
    (p : completedTraceDomain) (ht : R < |(stretchedHandleBase R p).2|) :
    (p.val.2 : ℂ).re ∈ Ioo (-1 : ℝ) 1 ∧
    p.val.1 = (stretchedHandleBase R p).2 /
      (roundedHandleSign p * Real.sqrt (1 - (p.val.2 : ℂ).re ^ 2)) ∧
    (p.val.2 : ℂ).im = roundedHandleSign p * Real.sqrt (1 - (p.val.2 : ℂ).re ^ 2) ∧
    fourArmSlice (stretchedHandleBase R p).2 (p.val.2 : ℂ).re =
      (stretchedHandleBase R p).1 := by
  have hi : (p.val.2 : ℂ).im ≠ 0 := by
    intro h
    change R < |p.val.1 * (p.val.2 : ℂ).im| at ht
    rw [h, mul_zero, abs_zero] at ht
    linarith
  have hc := Circle.normSq_coe p.val.2
  rw [Complex.normSq_apply] at hc
  have hpre : (p.val.2 : ℂ).re < 1 := by
    have hb := (Complex.re_le_norm (p.val.2 : ℂ)).trans_eq (Circle.norm_coe p.val.2)
    nlinarith [sq_pos_of_ne_zero hi]
  have hr : (p.val.2 : ℂ).re ∈ Ioo (-1 : ℝ) 1 := ⟨p.property, hpre⟩
  have hs := outgoingRoot_pos hr
  have him : (p.val.2 : ℂ).im =
      roundedHandleSign p * Real.sqrt (1 - (p.val.2 : ℂ).re ^ 2) := roundedHandleSign_spec p
  refine ⟨hr, ?_, him, ?_⟩
  · rw [← him]
    exact (mul_div_cancel_right₀ p.val.1 hi).symm
  · have hlarge := ht.le.trans (abs_stretchedHandleBase_snd_le R p)
    have hab : |(stretchedHandleBase R p).2| =
        |p.val.1| * Real.sqrt (1 - (p.val.2 : ℂ).re ^ 2) := by
      change |p.val.1 * (p.val.2 : ℂ).im| = _
      rw [abs_mul, him, abs_mul, abs_of_sq_one (roundedHandleSign_sq p),
        one_mul, abs_of_nonneg hs.le]
    rw [fourArmSlice, hab]
    change _ = scaled R p.val.1 * outgoingStretch (p.val.2 : ℂ).re
    rw [scaled_eq_abs_of_radius_le hR hlarge]
    field_simp [hs.ne']

/-- Every real planar coordinate occurs on a fixed nonzero transverse slice.
The witness is read from the existing actual tail-preimage construction. -/
theorem fourArmSlice_image {R t : ℝ} (hR : 0 < R) (ht : R < |t|) :
    fourArmSlice t '' Ioo (-1 : ℝ) 1 = univ := by
  apply Set.Subset.antisymm (subset_univ _)
  intro q _
  obtain ⟨p, hb, _⟩ := completedLocalTrace_tail_preimage hR 1 (by norm_num) 1 (q, t) ht
  have hp := completedTrace_fourArm_source_coordinates hR p (by simpa only [hb] using ht)
  refine ⟨(p.val.2 : ℂ).re, hp.1, ?_⟩
  simpa only [hb] using hp.2.2.2

/-- The exact forward tail formula requires only the transverse threshold.
Its two signs are the actual circle branch and the retained transverse sign. -/
theorem completedLocalTrace_fourArm_formula {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (p : completedTraceDomain) (ht : R < |(stretchedHandleBase R p).2|) :
    completedLocalTrace R ν p =
      (horizontalPlanarArc R
        (roundedHandleSign p * roundedHandleEndSign ((stretchedHandleBase R p).2, 1))
        ν (stretchedHandleBase R p).1,
       ν * (((roundedHandleSign p * |(stretchedHandleBase R p).2| : ℝ) : ℂ) -
         Complex.I * ((stretchedHandleBase R p).2 : ℂ))) := by
  have hscalar : (roundedHandleSign p * tailSign (stretchedHandleBase R p).2) *
      (stretchedHandleBase R p).2 = roundedHandleSign p * |(stretchedHandleBase R p).2| := by
    rw [mul_assoc, tailSign_mul]
  change completedHandle R ν p = _
  by_cases hp : (p.val.2 : ℂ).re < 0
  · have hq := stretchedHandleBase_first_neg hR p ⟨p.property, hp⟩
    rw [completedHandle_outgoing R ν p hp,
      horizontalOutgoingGraph_retained_tail hR _ (roundedHandleSign_sq p) ν _ (by linarith) ht]
    change (horizontalPlanarArc R _ ν _, traceSecond ν _ _) = _
    rw [traceSecond, hscalar]
    rfl
  · have hp' := le_of_not_gt hp
    have hb := stretchedHandleBase_unchanged R p (by linarith : -(1 : ℝ) / 4 ≤ (p.val.2 : ℂ).re)
    have htn : (roundedHandleBase R p).2 ≠ 0 := by
      intro h
      rw [hb, h, abs_zero] at ht
      linarith
    have hsign := roundedHandleSign_mul_tailSign (R := R) p htn
    rw [completedHandle_incoming R ν p hp',
      horizontalIncomingHandle_retained_tail hR ν p
        (hb ▸ stretchedHandleBase_first_nonneg hR p hp') (by rwa [← hb]),
      ← hsign, ← hb, traceSecond, hscalar]
    rfl

/-- Each of the two actual source branches contains the prescribed retained
coordinates on every straight transverse slice. The branch sign is recovered
from the actual second component of an existing tail preimage. -/
theorem completedLocalTrace_fourArm_preimage {R t : ℝ} (hR : 0 < R) (ht : R < |t|)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ν : ℂ) (q : ℝ) :
    ∃ p : completedTraceDomain,
      stretchedHandleBase R p = (q, t) ∧ roundedHandleSign p = σ ∧
      completedLocalTrace R ν p =
        (horizontalPlanarArc R (σ * roundedHandleEndSign (t, 1)) ν q,
         ν * (((σ * |t| : ℝ) : ℂ) - Complex.I * (t : ℂ))) := by
  let κ := σ * roundedHandleEndSign (t, 1)
  have hκ : κ ^ 2 = 1 := by
    rw [show κ = σ * roundedHandleEndSign (t, 1) from rfl, mul_pow,
      hσ, roundedHandleEndSign_sq, mul_one]
  obtain ⟨p, hb, he⟩ := completedLocalTrace_tail_preimage hR κ hκ 1 (q, t) ht
  have hpt : R < |(stretchedHandleBase R p).2| := by simpa only [hb] using ht
  have hf := completedLocalTrace_fourArm_formula hR 1 p hpt
  have hreal := congrArg (fun z : ℂ × ℂ => z.2.re) (hf.symm.trans he)
  simp only [hb, one_mul, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at hreal
  have hk : κ * t = σ * |t| := by
    dsimp only [κ]
    rw [mul_assoc, show roundedHandleEndSign (t, 1) * t = |t| from roundedHandleEndSign_mul (t, 1)]
  have hs : roundedHandleSign p = σ :=
    mul_right_cancel₀ (ne_of_gt (hR.trans ht)) (hreal.trans hk)
  refine ⟨p, hb, hs, ?_⟩
  simpa only [hb, hs] using completedLocalTrace_fourArm_formula hR ν p hpt

/-- On a specified actual branch, the retained coordinates determine the
source point uniquely. This uses strict monotonicity on the full circle
interval, including the junction between outgoing and incoming charts. -/
theorem stretchedHandleBase_fourArm_injective {R : ℝ} (hR : 0 < R)
    (p z : completedTraceDomain) (ht : R < |(stretchedHandleBase R p).2|)
    (hs : roundedHandleSign p = roundedHandleSign z)
    (hb : stretchedHandleBase R p = stretchedHandleBase R z) : p = z := by
  have htz : R < |(stretchedHandleBase R z).2| := by simpa only [hb] using ht
  have hp := completedTrace_fourArm_source_coordinates hR p ht
  have hz := completedTrace_fourArm_source_coordinates hR z htz
  have he : fourArmSlice (stretchedHandleBase R z).2 (p.val.2 : ℂ).re =
      fourArmSlice (stretchedHandleBase R z).2 (z.val.2 : ℂ).re := by
    calc
      _ = (stretchedHandleBase R p).1 := by rw [← hb]; exact hp.2.2.2
      _ = (stretchedHandleBase R z).1 := congrArg Prod.fst hb
      _ = _ := hz.2.2.2.symm
  have hr := (strictMonoOn_fourArmSlice hR htz).injOn hp.1 hz.1 he
  have hτ : p.val.1 = z.val.1 := by rw [hp.2.1, hz.2.1, hb, hs, hr]
  apply Subtype.ext
  apply Prod.ext hτ
  apply Subtype.ext
  apply Complex.ext hr
  rw [hp.2.2.1, hz.2.2.1, hs, hr]

/-- The actual source has exactly one point for every planar coordinate,
nonzero straight transverse coordinate, and circle-branch sign. -/
theorem exists_unique_fourArm_source {R t : ℝ} (hR : 0 < R) (ht : R < |t|)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (q : ℝ) :
    ∃! p : completedTraceDomain,
      stretchedHandleBase R p = (q, t) ∧ roundedHandleSign p = σ := by
  obtain ⟨p, hb, hs, _⟩ := completedLocalTrace_fourArm_preimage hR ht σ hσ 1 q
  refine ⟨p, ⟨hb, hs⟩, ?_⟩
  intro z hz
  exact stretchedHandleBase_fourArm_injective hR z p (by simpa only [hz.1] using ht)
    (hz.2.trans hs.symm) (hz.1.trans hb.symm)

/-- The actual source point with prescribed retained coordinates and branch.
Its existence and uniqueness have already been proved geometrically. -/
def fourArmSourcePoint {R t : ℝ} (hR : 0 < R) (ht : R < |t|)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (q : ℝ) : completedTraceDomain :=
  (exists_unique_fourArm_source hR ht σ hσ q).choose

@[simp] theorem fourArmSourcePoint_base {R t : ℝ} (hR : 0 < R) (ht : R < |t|)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (q : ℝ) :
    stretchedHandleBase R (fourArmSourcePoint hR ht σ hσ q) = (q, t) :=
  (exists_unique_fourArm_source hR ht σ hσ q).choose_spec.1.1

@[simp] theorem fourArmSourcePoint_sign {R t : ℝ} (hR : 0 < R) (ht : R < |t|)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (q : ℝ) :
    roundedHandleSign (fourArmSourcePoint hR ht σ hσ q) = σ :=
  (exists_unique_fourArm_source hR ht σ hσ q).choose_spec.1.2

/-- A signed transverse threshold implies the absolute tail threshold. -/
theorem fourArm_abs_gt_of_sign {R ε t : ℝ}
    (hε : ε ^ 2 = 1) (ht : R < ε * t) : R < |t| := by
  have h := ht.trans_le (le_abs_self (ε * t))
  simpa only [abs_mul, abs_of_sq_one hε, one_mul] using h

private theorem fourArm_sign_eq {ε t : ℝ} (hε : ε ^ 2 = 1) (ht : 0 < ε * t) :
    roundedHandleEndSign (t, 1) = ε := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl
  · have h : ¬ t < 0 := by linarith
    simp only [roundedHandleEndSign, h, ite_false]
  · have h : t < 0 := by linarith
    simp only [roundedHandleEndSign, h, ite_true]

/-- Source reconstruction is continuous on every single-sign transverse
strip. The proof uses the actual embedding and its literal tail formula. -/
theorem continuous_fourArmSourcePoint {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ε : ℝ) (hε : ε ^ 2 = 1)
    (T : Set ℝ) (hT : ∀ t ∈ T, R < ε * t) :
    Continuous (fun z : ℝ × T =>
      fourArmSourcePoint hR (fourArm_abs_gt_of_sign hε (hT z.2 z.2.property)) σ hσ z.1) := by
  apply (completedLocalTrace_isClosedEmbedding hR (ν := 1) one_ne_zero).isEmbedding.continuous_iff.mpr
  have he : (completedLocalTrace R 1) ∘ (fun z : ℝ × T =>
      fourArmSourcePoint hR (fourArm_abs_gt_of_sign hε (hT z.2 z.2.property)) σ hσ z.1) =
      fun z : ℝ × T =>
        (horizontalPlanarArc R (σ * ε) 1 z.1,
         (((σ * |(z.2 : ℝ)| : ℝ) : ℂ) - Complex.I * ((z.2 : ℝ) : ℂ))) := by
    funext z
    have ht := fourArm_abs_gt_of_sign hε (hT z.2 z.2.property)
    have hp : R < |(stretchedHandleBase R (fourArmSourcePoint hR ht σ hσ z.1)).2| := by
      simpa only [fourArmSourcePoint_base] using ht
    have hs := fourArm_sign_eq hε (hR.trans (hT z.2 z.2.property))
    simpa only [Function.comp_apply, fourArmSourcePoint_base, fourArmSourcePoint_sign,
      hs, one_mul] using
      completedLocalTrace_fourArm_formula hR 1 (fourArmSourcePoint hR ht σ hσ z.1) hp
  rw [he]
  exact ((contDiff_horizontalPlanarArc hR (σ * ε) 1).continuous.comp continuous_fst).prodMk
    (by fun_prop)

/-- One actual source arm over a prescribed transverse interval or subset. -/
def fourArmStripSource (R σ : ℝ) (T : Set ℝ) : Set completedTraceDomain :=
  {p | (stretchedHandleBase R p).2 ∈ T ∧ roundedHandleSign p = σ}

/-- The retained coordinates give an actual product homeomorphism on each
of the four source arms, including arbitrary overlap subintervals. -/
def fourArmSourceHomeomorph {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (ε : ℝ) (hε : ε ^ 2 = 1)
    (T : Set ℝ) (hT : ∀ t ∈ T, R < ε * t) :
    (ℝ × T) ≃ₜ fourArmStripSource R σ T where
  toFun z := ⟨fourArmSourcePoint hR
    (fourArm_abs_gt_of_sign hε (hT z.2 z.2.property)) σ hσ z.1, by
      change (stretchedHandleBase R _).2 ∈ T ∧ roundedHandleSign _ = σ
      rw [fourArmSourcePoint_base, fourArmSourcePoint_sign]
      exact ⟨z.2.property, rfl⟩⟩
  invFun p := ((stretchedHandleBase R p.val).1,
    ⟨(stretchedHandleBase R p.val).2, p.property.1⟩)
  left_inv z := by
    have hb := fourArmSourcePoint_base hR
      (fourArm_abs_gt_of_sign hε (hT z.2 z.2.property)) σ hσ z.1
    apply Prod.ext
    · exact congrArg (Prod.fst : TraceBase → ℝ) hb
    · exact Subtype.ext (congrArg (Prod.snd : TraceBase → ℝ) hb)
  right_inv p := by
    apply Subtype.ext
    exact ((exists_unique_fourArm_source hR
      (fourArm_abs_gt_of_sign hε (hT _ p.property.1)) σ hσ
      (stretchedHandleBase R p.val).1).choose_spec.2 p.val ⟨rfl, p.property.2⟩).symm
  continuous_toFun := (continuous_fourArmSourcePoint hR σ hσ ε hε T hT).subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun p : fourArmStripSource R σ T => stretchedHandleBase R p.val) :=
      (continuous_stretchedHandleBase R).comp continuous_subtype_val
    exact hc.fst.prodMk (hc.snd.subtype_mk _)

end JainFirst.Pairwise.GraphTrace
