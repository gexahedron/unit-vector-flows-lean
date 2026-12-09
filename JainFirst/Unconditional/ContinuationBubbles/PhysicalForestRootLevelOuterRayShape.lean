module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
import all JainFirst.StripCompactnessRescaling

/-! Any actual retained chart has a valid old-level centre after undoing
the exact horizontal shift; finite bad indices can be excluded before
choosing the shrinking outer ray. -/

@[expose] public noncomputable section

open Complex Filter Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- This uses the actual saved geometry, not an arbitrary change to the
centres: both distances diverge for a plane, and a signed edge centre
already lies on its precise physical edge. -/
theorem NativePhysicalChartShape.eventually_local_center_in_strip
    {c : ℕ → ℂ} {e : ℕ → ℝ} {S : Set ℂ} (h : NativePhysicalChartShape c e S)
    (a : ℕ → ℝ) (he : ∀ᶠ n in atTop, e n ≠ 0) :
    ∀ᶠ n in atTop, c n - (a n : ℂ) ∈ complexStrip := by
  cases hs : h.edge with
  | none =>
    have hP := h.planeClearance hs
    filter_upwards [hP.1.eventually_ge_atTop (1 : ℝ),hP.2.eventually_ge_atTop (1 : ℝ),he]
      with n hB hT hn
    have hPos : 0 < |e n| := abs_pos.2 hn
    have hB' := (le_div_iff₀ hPos).1 hB
    have hT' := (le_div_iff₀ hPos).1 hT
    change (c n - (a n : ℂ)).im ∈ Icc (0 : ℝ) 1
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact ⟨by linarith,by linarith⟩
  | some top =>
    filter_upwards [h.literalEdge top hs] with n hn
    change (c n).im = if top then 1 else 0 at hn
    change (c n - (a n : ℂ)).im ∈ Icc (0 : ℝ) 1
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero,hn]
    cases top <;> simp

/-- The limit of a saved original signed edge centre has that same
edge coordinate. Unshifting the selected level never changes the
imaginary coordinate, so this is not an inferred or new brane label. -/
theorem NativePhysicalChartShape.literal_edge_root_coordinate
    {c : ℕ → ℂ} {e : ℕ → ℝ} {S : Set ℂ} (h : NativePhysicalChartShape c e S)
    {a : ℕ → ℝ} {p : ℝ × ℝ} (hA : NativeAffineRootAnchor a c e p)
    {top : Bool} (he : h.edge = some top) :
    p.2 = if top then 1 else 0 := by
  have hp : (Complex.equivRealProdCLM.symm p).im = p.2 :=
    congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply p)
  have hLim : Tendsto (fun n ↦ (c n).im) atTop (𝓝 p.2) := by
    simpa only [Function.comp_def,Complex.sub_im,Complex.ofReal_im,sub_zero,hp] using
      (Complex.continuous_im.tendsto (Complex.equivRealProdCLM.symm p)).comp hA.1
  have hConst : Tendsto (fun n ↦ (c n).im) atTop
      (𝓝 (if top then 1 else 0)) :=
    tendsto_const_nhds.congr' ((h.literalEdge top he).mono fun _ hn ↦ hn.symm)
  exact tendsto_nhds_unique hLim hConst

/-- The boundary outer-ray projection is literally the saved signed
chart centre on a true edge, not a second choice of affine chart. -/
theorem NativePhysicalChartShape.local_center_eq_projection_on_edge
    {c : ℕ → ℂ} {e : ℕ → ℝ} {S : Set ℂ} (h : NativePhysicalChartShape c e S)
    (a : ℕ → ℝ) {top : Bool} (he : h.edge = some top) :
    (fun n ↦ compactRootLocalAnchor (some top) (c n - (a n : ℂ))) =ᶠ[atTop]
      (fun n ↦ c n - (a n : ℂ)) := by
  filter_upwards [h.literalEdge top he] with n hn
  change (c n).im = if top then 1 else 0 at hn
  cases top <;> apply Complex.ext <;>
    simp [compactRootLocalAnchor,descendantBoundaryAnchor] <;> exact hn.symm

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.eventually_local_center_in_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.eventually_local_center_in_strip


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.literal_edge_root_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.literal_edge_root_coordinate


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.local_center_eq_projection_on_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.local_center_eq_projection_on_edge
