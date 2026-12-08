module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentReadback

/-! Literal signed edge coordinates for the actual anchored native charts.
Any changes to ensure all-index positivity affect only an initial finite
segment and do not alter the original physical affine rescalings. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction StripCompactness
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

def actualPackedBoundaryWidth (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  if r n = 0 then 1 else |r n|

theorem actualPackedBoundaryWidth_ratio_tendsto
    {r s : ℕ → ℝ} (hr : ∀ᶠ n in atTop, r n ≠ 0) (hs : ∀ᶠ n in atTop, s n ≠ 0)
    (hScale : Tendsto (fun n ↦ r n/s n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ actualPackedBoundaryWidth r n / actualPackedBoundaryWidth s n) atTop (𝓝 0) := by
  have h := hScale.abs
  rw [abs_zero] at h
  refine h.congr' ?_
  filter_upwards [hr,hs] with n hn hm
  change |r n/s n| = actualPackedBoundaryWidth r n / actualPackedBoundaryWidth s n
  simp only [abs_div,actualPackedBoundaryWidth,ite_eq_right hn,ite_eq_right hm]

theorem NativePhysicalChartShape.signed_neck_anchor
    {c : ℕ → ℂ} {r : ℕ → ℝ} {S : Set ℂ} (shape : NativePhysicalChartShape c r S)
    {top : Bool} (hEdge : shape.edge = some top) {shift : ℕ → ℝ} {p : R2}
    (hRoot : NativeAffineRootAnchor shift c r p) :
    let a (n : ℕ) := compactSignedNeckCenter top p (c n-(shift n:ℂ))
    let ε := actualPackedBoundaryWidth r
    p.2 = (if top then 1 else 0) ∧ Tendsto a atTop (𝓝 0) ∧ (∀ n, (a n).im = 0) ∧
    (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, LInv (boundarySourceAffine top p (a n))+(shift n:ℂ) = c n) ∧
    (∀ᶠ n in atTop, ε n = |r n| ∧ (if top then -ε n else ε n) = r n) := by
  dsimp only
  have hp : p.2 = if top then 1 else 0 := by
    have hlim := (Complex.continuous_im.tendsto _).comp hRoot.1
    have him : (LInv p).im = p.2 := congrArg Prod.snd (ContinuousLinearEquiv.apply_symm_apply L p)
    have hFixed : Tendsto (fun n ↦ (c n-(shift n:ℂ)).im) atTop (𝓝 (if top then 1 else 0)) :=
      tendsto_const_nhds.congr' ((shape.literalEdge top hEdge).mono fun n hn ↦ by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hn.symm)
    exact tendsto_nhds_unique (him ▸ hlim) hFixed
  have hW (n : ℕ) : 0 < actualPackedBoundaryWidth r n := by
    by_cases h : r n = 0
    · simp [actualPackedBoundaryWidth,h]
    · simpa only [actualPackedBoundaryWidth,ite_eq_right h] using abs_pos.2 h
  have hSign : ∀ᶠ n in atTop, actualPackedBoundaryWidth r n = |r n| ∧
      (if top then -(actualPackedBoundaryWidth r n) else actualPackedBoundaryWidth r n) = r n := by
    filter_upwards [shape.signedEdge top hEdge] with n hn
    cases top
    · have hpos : 0 < r n := hn
      simp [actualPackedBoundaryWidth,hpos.ne',abs_of_pos hpos]
    · have hneg : r n < 0 := hn
      simp [actualPackedBoundaryWidth,hneg.ne,abs_of_neg hneg]
  have hW0 : Tendsto (actualPackedBoundaryWidth r) atTop (𝓝 0) := by
    have h := hRoot.2.abs
    rw [abs_zero] at h
    exact h.congr' (hSign.mono fun _ hn ↦ hn.1.symm)
  refine ⟨hp,compactSignedNeckCenter_tendsto top hRoot.1,
    fun n ↦ compactSignedNeckCenter_real top p _,hW,hW0,?_,hSign⟩
  filter_upwards [shape.literalEdge top hEdge] with n hn
  have h := compactSignedNeck_boundaryAffine top hp (c n-(shift n:ℂ)) 0 0
  simp only [planeRescale,zero_smul,add_zero] at h
  rw [h,ContinuousLinearEquiv.symm_apply_apply]
  have hCoord : boundaryAffine top (c n-(shift n:ℂ)).re 0 0 = c n-(shift n:ℂ) := by
    cases top <;> apply Complex.ext <;>
      simp [boundaryAffine,hn]
  rw [hCoord,sub_add_cancel]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.signed_neck_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.signed_neck_anchor


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.actualPackedBoundaryWidth_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.actualPackedBoundaryWidth_ratio_tendsto
