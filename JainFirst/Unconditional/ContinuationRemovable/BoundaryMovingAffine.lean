module

public import JainFirst.LagrangianBoundaryEnergy
public import JainFirst.Floer.ContinuationCore
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Prod

/-! The two original straight boundary edges use the signed unit affine
reading. At the top edge it is a rotation through pi, not a reflection,
so it preserves the oriented graph area. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ic" => 𝓘(ℝ, ℂ)

/-- The upper edge uses -id on both coordinates. -/
def boundarySourceLinear (upper : Bool) : ℂ ≃L[ℝ] R2 :=
  if upper then equivRealProdCLM.trans (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
  else equivRealProdCLM

def boundarySourceAffine (upper : Bool) (p : R2) (z : ℂ) : R2 :=
  p + boundarySourceLinear upper z

def boundarySourceAffineInv (upper : Bool) (p : R2) (z : R2) : ℂ :=
  (boundarySourceLinear upper).symm (z-p)

theorem boundarySourceLinear_apply (upper : Bool) (z : ℂ) :
    boundarySourceLinear upper z = if upper then (-z.re,-z.im) else (z.re,z.im) := by
  cases upper <;> rfl

theorem boundarySourceAffine_zero (upper : Bool) (p : R2) :
    boundarySourceAffine upper p 0 = p := by simp [boundarySourceAffine]

theorem boundarySourceAffine_rightInverse (upper : Bool) (p : R2) :
    RightInverse (boundarySourceAffineInv upper p) (boundarySourceAffine upper p) := by
  intro z
  simp [boundarySourceAffineInv,boundarySourceAffine,add_comm p]

theorem boundarySourceAffine_injective (upper : Bool) (p : R2) :
    Injective (boundarySourceAffine upper p) :=
  (add_right_injective p).comp (boundarySourceLinear upper).injective

theorem hasFDerivAt_boundarySourceAffine (upper : Bool) (p : R2) (z : ℂ) :
    HasFDerivAt (boundarySourceAffine upper p) (boundarySourceLinear upper).toContinuousLinearMap z :=
  (boundarySourceLinear upper).hasFDerivAt.const_add p

theorem boundarySourceAffine_smooth (upper : Bool) (p : R2) :
    ContMDiff Ic Ib ∞ (boundarySourceAffine upper p) :=
  (contDiff_const.add (boundarySourceLinear upper).contDiff).contMDiff

theorem boundarySourceAffineInv_smooth (upper : Bool) (p : R2) :
    ContMDiff Ib Ic ∞ (boundarySourceAffineInv upper p) :=
  ((boundarySourceLinear upper).symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff

theorem measurePreserving_boundarySourceAffine (upper : Bool) (p : R2) :
    MeasurePreserving (boundarySourceAffine upper p) volume volume := by
  have hadd : MeasurePreserving (fun z : R2 ↦ p+z) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_left volume p.1).prod (measurePreserving_add_left volume p.2)
  refine hadd.comp ?_
  cases upper
  · exact volume_preserving_equiv_real_prod
  · have hneg : MeasurePreserving (fun z : R2 ↦ -z) volume volume := by
      rw [Measure.volume_eq_prod]
      have hR : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
        ⟨continuous_neg.measurable,by
          simpa only [neg_one_mul,inv_neg,inv_one,abs_neg,abs_one,ENNReal.ofReal_one,one_smul] using
            (Real.map_volume_mul_left (a := -1) (by norm_num))⟩
      exact hR.prod hR
    exact hneg.comp volume_preserving_equiv_real_prod

theorem measurableEmbedding_boundarySourceAffine (upper : Bool) (p : R2) :
    MeasurableEmbedding (boundarySourceAffine upper p) :=
  (Homeomorph.addLeft p).toMeasurableEquiv.measurableEmbedding.comp
    (boundarySourceLinear upper).toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem boundarySourceAffine_mem_ball (upper : Bool) (p : R2) {r : ℝ} {z : ℂ}
    (hz : z ∈ ball 0 r) : boundarySourceAffine upper p z ∈ ball p r := by
  rw [mem_ball,dist_eq_norm,sub_zero] at hz
  rw [mem_ball,dist_eq_norm,boundarySourceAffine,add_sub_cancel_left]
  rw [boundarySourceLinear_apply]
  have hRe := Complex.abs_re_le_norm z
  have hIm := Complex.abs_im_le_norm z
  cases upper <;> simpa only [Bool.false_eq_true, ite_false, ite_true, Prod.norm_def,
    Real.norm_eq_abs, abs_neg, max_lt_iff] using And.intro (hRe.trans_lt hz) (hIm.trans_lt hz)

theorem boundarySourceAffine_mem_strip (upper : Bool) {p : R2}
    (hp : p.2 = if upper then 1 else 0) {r : ℝ} (hr : r ≤ 1) {z : ℂ}
    (hz : z ∈ boundaryHalfPlane ∩ ball 0 r) :
    boundarySourceAffine upper p z ∈ Floer.closedStrip := by
  have hn := (Complex.abs_im_le_norm z).trans_lt (by simpa [mem_ball,dist_eq_norm] using hz.2)
  have hlo : 0 ≤ z.im := hz.1
  have hhi : z.im < r := (le_abs_self z.im).trans_lt hn
  change (boundarySourceAffine upper p z).2 ∈ Icc (0 : ℝ) 1
  rw [boundarySourceAffine,Prod.snd_add,boundarySourceLinear_apply]
  cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hp ⊢
  · rw [hp,zero_add]; exact ⟨hlo,hhi.le.trans hr⟩
  · rw [hp]; exact ⟨by linarith, by linarith⟩

theorem boundarySourceAffine_mem_openStrip (upper : Bool) {p : R2}
    (hp : p.2 = if upper then 1 else 0) {r : ℝ} (hr : r ≤ 1) {z : ℂ}
    (hz : z ∈ ball 0 r) (hy : 0 < z.im) :
    boundarySourceAffine upper p z ∈ Floer.openStrip := by
  have hn := (Complex.abs_im_le_norm z).trans_lt (by simpa [mem_ball,dist_eq_norm] using hz)
  have hhi : z.im < r := (le_abs_self z.im).trans_lt hn
  change (boundarySourceAffine upper p z).2 ∈ Ioo (0 : ℝ) 1
  rw [boundarySourceAffine,Prod.snd_add,boundarySourceLinear_apply]
  cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hp ⊢
  · rw [hp,zero_add]; exact ⟨hy,hhi.trans_le hr⟩
  · rw [hp]; exact ⟨by linarith, by linarith⟩

theorem boundarySourceAffine_trace (upper : Bool) (p : R2) {z : ℂ} (hz : z.im = 0) :
    (boundarySourceAffine upper p z).2 = p.2 := by
  rw [boundarySourceAffine,Prod.snd_add,boundarySourceLinear_apply]
  cases upper <;> simp [hz]


theorem boundarySourceAffineInv_mem_halfDisc (upper : Bool) {p : R2}
    (hp : p.2 = if upper then 1 else 0) {z : R2} {r : ℝ}
    (hz : z ∈ Floer.closedStrip ∩ ball p (r/2)) :
    boundarySourceAffineInv upper p z ∈ boundaryHalfPlane ∩ ball 0 r := by
  let w := boundarySourceAffineInv upper p z
  have he : boundarySourceAffine upper p w = z := boundarySourceAffine_rightInverse upper p z
  have hRe0 := congrArg Prod.fst he
  have hIm0 := congrArg Prod.snd he
  simp only [boundarySourceAffine,Prod.fst_add,Prod.snd_add,boundarySourceLinear_apply] at hRe0 hIm0
  have hlt : max |z.1-p.1| |z.2-p.2| < r/2 := by
    simpa only [mem_ball,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using hz.2
  have hs : z.2 ∈ Icc (0 : ℝ) 1 := hz.1
  have hm := max_lt_iff.mp hlt
  have hIm : 0 ≤ w.im := by
    cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hp hIm0
    · linarith [hs.1]
    · linarith [hs.2]
  have hRe : |w.re| < r/2 := by
    cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hRe0
    · rw [show w.re = z.1 - p.1 by linarith]
      exact hm.1
    · rw [show w.re = -(z.1 - p.1) by linarith,abs_neg]
      exact hm.1
  have hi : |w.im| < r/2 := by
    cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hIm0
    · rw [show w.im = z.2 - p.2 by linarith]
      exact hm.2
    · rw [show w.im = -(z.2 - p.2) by linarith,abs_neg]
      exact hm.2
  refine ⟨hIm,?_⟩
  rw [mem_ball,dist_eq_norm,sub_zero]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.boundarySourceAffine_mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.boundarySourceAffine_mem_strip

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.measurePreserving_boundarySourceAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.measurePreserving_boundarySourceAffine
