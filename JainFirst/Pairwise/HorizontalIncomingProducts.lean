module

public import JainFirst.Pairwise.HorizontalOutgoingCollar

@[expose] public noncomputable section

open Set Topology Filter TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

/-- A global primitive for the completed planar height. -/
def horizontalPlanarPrimitive (R κ q : ℝ) : ℝ :=
  -κ * incomingPlanarPrimitive R q + outgoingBendPrimitive R q +
    (κ + 1) * outgoingBendPrimitive R (-q)

theorem contDiff_horizontalPlanarPrimitive {R : ℝ} (hR : 0 < R) (κ : ℝ) :
    ContDiff ℝ ∞ (horizontalPlanarPrimitive R κ) := by
  have hb := contDiff_incomingPlanarPrimitive hR
  have ho := contDiff_outgoingBendPrimitive R
  unfold horizontalPlanarPrimitive
  fun_prop

theorem hasDerivAt_horizontalPlanarPrimitive {R : ℝ} (hR : 0 < R) (κ q : ℝ) :
    HasDerivAt (horizontalPlanarPrimitive R κ) (horizontalPlanarHeight R κ q) q := by
  have hb := ((contDiff_incomingPlanarPrimitive hR).differentiable (by simp) q).hasDerivAt
  have ho := hasDerivAt_outgoingBendPrimitive hR q
  have hi := (hasDerivAt_outgoingBendPrimitive hR (-q)).comp q ((hasDerivAt_id q).neg)
  convert ((hb.const_mul (-κ)).add ho).add (hi.const_mul (κ + 1)) using 1
  · rfl
  · simp [horizontalPlanarHeight, sub_eq_add_neg]

/-- The completed incoming product, expressed as one exact graph on the
ordinary coordinate plane. -/
def horizontalIncomingProduct (R κ : ℝ) (ν : ℂ) : TraceBase → ℂ × ℂ :=
  exactTraceGraph id κ ν (horizontalPlanarPrimitive R κ ∘ Prod.fst)

theorem horizontalIncomingProduct_formula {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (ν : ℂ) (z : TraceBase) :
    horizontalIncomingProduct R κ ν z =
      (horizontalPlanarArc R κ ν z.1,
       ν * (((κ * z.2 : ℝ) : ℂ) - Complex.I * (z.2 : ℂ))) := by
  have hd := (hasDerivAt_horizontalPlanarPrimitive hR κ z.1).hasFDerivAt.comp z
    hasFDerivAt_fst
  unfold horizontalIncomingProduct exactTraceGraph differentialGraph
  rw [Function.comp_apply, hd.fderiv]
  simp [graphAreaChart, horizontalPlanarArc]

theorem contDiff_horizontalIncomingProduct {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (ν : ℂ) : ContDiff ℝ ∞ (horizontalIncomingProduct R κ ν) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact contDiffAt_exactTraceGraph contDiff_id κ ν
    (((contDiff_horizontalPlanarPrimitive hR κ).comp contDiff_fst).contDiffAt)

theorem horizontalIncomingProduct_fderiv_injective {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν ≠ 0) (z : TraceBase) :
    Function.Injective (fderiv ℝ (horizontalIncomingProduct R κ ν) z) :=
  exactTraceGraph_fderiv_injective contDiff_id κ hν
    (((contDiff_horizontalPlanarPrimitive hR κ).comp contDiff_fst).contDiffAt)

theorem horizontalIncomingProduct_area {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1) (z u w : TraceBase) :
    (show ℝ from nativeComplexPairForm.eval₂ (horizontalIncomingProduct R κ ν z)
      (nativeComplexPairTangent _ (fderiv ℝ (horizontalIncomingProduct R κ ν) z u))
      (nativeComplexPairTangent _ (fderiv ℝ (horizontalIncomingProduct R κ ν) z w))) = 0 :=
  exactTraceGraph_area contDiff_id κ hν
    (((contDiff_horizontalPlanarPrimitive hR κ).comp contDiff_fst).contDiffAt) u w

theorem handleAmbientBase_horizontalIncomingProduct (R κ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) (z : TraceBase) :
    handleAmbientBase ν (horizontalIncomingProduct R κ ν z) = z :=
  handleAmbientBase_exactTraceGraph id κ hν (horizontalPlanarPrimitive R κ ∘ Prod.fst) z

/-- The sign of the original handle parameter labels the two incoming ends. -/
def roundedHandleEndSign (p : ℝ × Circle) : ℝ := if p.1 < 0 then -1 else 1

theorem roundedHandleEndSign_sq (p : ℝ × Circle) : roundedHandleEndSign p ^ 2 = 1 := by
  unfold roundedHandleEndSign
  split <;> norm_num

theorem roundedHandleEndSign_mul (p : ℝ × Circle) :
    roundedHandleEndSign p * p.1 = |p.1| := by
  unfold roundedHandleEndSign
  split_ifs with hp
  · simp [abs_of_neg hp]
  · simp [abs_of_nonneg (le_of_not_gt hp)]

theorem roundedHandleEndSign_eventually {p : ℝ × Circle} (hp : p.1 ≠ 0) :
    roundedHandleEndSign =ᶠ[𝓝 p] fun _ => roundedHandleEndSign p := by
  by_cases hs : p.1 < 0
  · have hh : ∀ᶠ q : ℝ × Circle in 𝓝 p, q.1 < 0 :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hs
    filter_upwards [hh] with q hq
    simp only [roundedHandleEndSign, ite_eq_left hs, ite_eq_left hq]
  · have hp' : 0 < p.1 := lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm hp)
    have hh : ∀ᶠ q : ℝ × Circle in 𝓝 p, 0 < q.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hp'
    filter_upwards [hh] with q hq
    simp only [roundedHandleEndSign, ite_eq_right hs, ite_eq_right (not_lt_of_ge hq.le)]

theorem roundedHandle_time_large_of_positive_base {R : ℝ} (hR : 0 < R)
    (p : ℝ × Circle) (hq : 3 * R / 2 < (roundedHandleBase R p).1) :
    R < |p.1| := by
  have hf := roundedRadius_upper_bound hR p.1
  have hc : |(p.2 : ℂ).re| ≤ 1 := by
    simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (p.2 : ℂ)
  have hbase : |(roundedHandleBase R p).1| ≤ RoundedAbsoluteValue.scaled R p.1 := by
    simp only [roundedHandleBase, abs_mul,
      abs_of_pos (RoundedAbsoluteValue.scaled_pos hR p.1)]
    nlinarith [mul_le_mul_of_nonneg_right hc (RoundedAbsoluteValue.scaled_pos hR p.1).le]
  linarith [le_abs_self (roundedHandleBase R p).1]

/-- The completed product and the original handle agree on a full open band
between the surgery region and the new bends. -/
theorem horizontalIncomingProduct_handle_overlap {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle)
    (hlo : 3 * R / 2 < (roundedHandleBase R p).1)
    (hhi : (roundedHandleBase R p).1 ≤ 3 * R) :
    horizontalIncomingProduct R (roundedHandleEndSign p) ν (roundedHandleBase R p) =
      globalFlattenedHandle R 1 ν p := by
  have ht := roundedHandle_time_large_of_positive_base hR p hlo
  rw [horizontalIncomingProduct_formula hR,
    horizontalPlanarArc_unchanged hR _ _ _
      (abs_le.mpr ⟨by linarith, hhi⟩)]
  exact (globalFlattenedHandle_outer_tail hR _ (roundedHandleEndSign_sq p) 1 ν p
    (by linarith) (by rw [roundedHandleEndSign_mul]; exact ht.le)).symm

end JainFirst.Pairwise.GraphTrace
