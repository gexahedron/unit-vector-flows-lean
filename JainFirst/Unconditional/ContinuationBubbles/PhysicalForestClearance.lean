module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleMixedAttachmentGeometry

/-! Read the physical clearance scale directly from an actual retained
sphere-to-disc edge. No extra choice of centre or original subsequence
is involved in extracting the correct two scale ratios. -/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

/-- The normalized physical clearance to the parent's actual edge tends
to the imaginary coordinate in its signed affine chart. -/
theorem native_signed_clearance_ratio_tendsto
    {c d : ℕ → ℂ} {r : ℕ → ℝ} {S : Set ℂ} {z : ℂ} {top : Bool}
    (h : NativePhysicalChartShape d r S) (he : h.edge = some top)
    (hcoord : Tendsto (fun n ↦ (c n - d n) / (r n : ℂ)) atTop (𝓝 z)) :
    Tendsto (fun n ↦ cylindricalSphereClearance top (c n) / |r n|) atTop (𝓝 z.im) := by
  refine ((Complex.continuous_im.tendsto z).comp hcoord).congr' ?_
  filter_upwards [h.literalEdge top he,h.signedEdge top he] with n hEdge hSign
  change ((c n - d n) / (r n : ℂ)).im = _
  rw [Complex.div_ofReal_im,Complex.sub_im,hEdge]
  cases top
  · simp only [Bool.false_eq_true,ite_false] at hSign ⊢
    simp [cylindricalSphereClearance,abs_of_pos hSign]
  · simp only [ite_true] at hSign ⊢
    simp only [cylindricalSphereClearance,ite_true,abs_of_neg hSign,div_neg]; ring

/-- At a real marked point, genuine disc-to-sphere attachment has a
literal intermediate scale: the exact distance to the physical edge.
It exceeds the inner width asymptotically but is strictly below the
outer width. -/
theorem native_real_attachment_has_clearance_scale
    {c d : ℕ → ℂ} {e r : ℕ → ℝ} {S : Set ℂ} {z : ℂ} {top : Bool}
    (hPlane : NativePlaneClearance c e)
    (h : NativePhysicalChartShape d r S) (he : h.edge = some top)
    (hcoord : Tendsto (fun n ↦ (c n - d n) / (r n : ℂ)) atTop (𝓝 z))
    (hz : z.im = 0) (heNZ : ∀ᶠ n in atTop, e n ≠ 0)
    (hr0 : Tendsto r atTop (𝓝 0)) :
    let d₀ (n : ℕ) := cylindricalSphereClearance top (c n)
    (∀ᶠ n in atTop, 0 < d₀ n) ∧ Tendsto d₀ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ |e n| / d₀ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d₀ n / |r n|) atTop (𝓝 0) := by
  let d₀ (n : ℕ) := cylindricalSphereClearance top (c n)
  have hInf : Tendsto (fun n ↦ d₀ n / |e n|) atTop atTop := by
    cases top
    · simpa [d₀,cylindricalSphereClearance] using hPlane.1
    · simpa [d₀,cylindricalSphereClearance] using hPlane.2
  have hp : ∀ᶠ n in atTop, 0 < d₀ n := by
    filter_upwards [hInf.eventually_ge_atTop (1 : ℝ),heNZ] with n hn hnz
    exact (abs_pos.2 hnz).trans_le (by simpa only [one_mul] using
      ((le_div_iff₀ (abs_pos.2 hnz)).1 hn))
  have hsmall : Tendsto (fun n ↦ d₀ n / |r n|) atTop (𝓝 0) := by
    simpa only [hz] using native_signed_clearance_ratio_tendsto h he hcoord
  have hInner : Tendsto (fun n ↦ |e n| / d₀ n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp hInf
  have hOuterSign := h.signedEdge top he
  have hOut : Tendsto d₀ atTop (𝓝 0) := by
    have hm := hsmall.mul hr0.abs
    rw [abs_zero,mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hOuterSign] with n hs
    have hNZ : r n ≠ 0 := by
      cases top
      · exact ne_of_gt hs
      · exact ne_of_lt hs
    exact div_mul_cancel₀ _ ((abs_pos.2 hNZ).ne')
  exact ⟨hp,hOut,hInner,hsmall⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_signed_clearance_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_signed_clearance_ratio_tendsto

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_real_attachment_has_clearance_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_real_attachment_has_clearance_scale
