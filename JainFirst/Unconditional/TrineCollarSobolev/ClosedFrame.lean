module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! The vertical derivative of the actual completed-strip tube gives smooth
inverse-frame sections on the whole closed source, including the two edges. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "IR" => 𝓘(ℝ, Point)
local notation "IE" => 𝓘(ℝ, E)
local notation "IX" => 𝓘(ℝ, Point × E)
local notation "S" => Floer.closedStrip
local notation "W" => StripW1p δ planes 4

variable (T : SpatialStripTube I (M := M) δ planes)

private theorem partial_mfderivWithin_apply
    {z : Point} (hz : z ∈ S) {a : E} (ha : a ∈ ball 0 T.radius) (v : E) :
    mfderivWithin IX I T.tube (S ×ˢ ball 0 T.radius) (z,a) (0,v) =
      mfderiv IE I (fun x ↦ T.tube (z,x)) a v := by
  have hp : HasFDerivAt (fun x : E ↦ (z,x)) (ContinuousLinearMap.inr ℝ Point E) a :=
    (hasFDerivAt_const z a).prodMk (hasFDerivAt_id a)
  have hc := mfderivWithin_comp a
    (T.tube_smooth.mdifferentiableOn (by simp) (z,a) ⟨hz,ha⟩)
    hp.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    (show MapsTo (fun x : E ↦ (z,x)) (ball 0 T.radius) (S ×ˢ ball 0 T.radius)
      from fun _ hx ↦ ⟨hz,hx⟩)
    (isOpen_ball.uniqueMDiffWithinAt ha)
  rw [mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds ha),
    mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds ha), mfderiv_eq_fderiv, hp.fderiv] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- Smoothness is obtained for the inverse of precisely the original frame
at the completed state, by applying the tangent map of its original tube to
vertical vectors; an auxiliary local trivialization is never substituted. -/
theorem spatial_original_inverse_frame_smooth
    {b : W} (hb : b ∈ T.region)
    (hξ : ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) S)
    (η : Point → E) (hη : ContDiffOn ℝ ∞ η S) :
    ContMDiffOn IR I.tangent ∞
      (fun z ↦ Bundle.TotalSpace.mk' E (stripMap (T.map b) z) ((T.frame b z).symm (η z))) S := by
  let ξ : Point → E := T.fullBoundedValue b
  let X := S ×ˢ ball (0 : E) T.radius
  let arg (z : Point) : TangentBundle IX (Point × E) := ⟨(z,ξ z),(0,η z)⟩
  have hArg : ContMDiffOn IR (IX).tangent ∞ arg S := by
    have h₁ : ContMDiffOn IR IX ∞ (fun z : Point ↦ (z,ξ z)) S :=
      (contDiffOn_id.prodMk hξ).contMDiffOn
    have h₂ : ContMDiffOn IR IX ∞ (fun z : Point ↦ ((0 : Point),η z)) S :=
      (contDiffOn_const.prodMk hη).contMDiffOn
    have h := h₁.prodMk h₂
    rw [chartedSpaceSelf_prod] at h
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := IX)).comp_contMDiffOn h
  have hξball (z : Point) (hz : z ∈ S) : ξ z ∈ ball 0 T.radius := by
    rw [show ξ z = T.value b ⟨z,hz⟩ by
      exact T.fullBoundedValue_apply b z |>.trans
        (congrArg (T.value b) (Subtype.ext (closedStripValuePoint_coe hz)))]
    exact T.value_ball hb ⟨z,hz⟩
  have hU0 : UniqueDiffOn ℝ S := by
    rw [show S = (univ : Set ℝ) ×ˢ Icc 0 1 by ext z; simp]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hU : UniqueMDiffOn IX X :=
    (hU0.prod isOpen_ball.uniqueDiffOn).uniqueMDiffOn
  have htan := T.tube_smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU
  have hs := htan.comp hArg
    (show MapsTo arg S (Bundle.TotalSpace.proj ⁻¹' X) from fun z hz ↦ ⟨hz,hξball z hz⟩)
  refine hs.congr fun z hz ↦ ?_
  have hval : ξ z = T.value b ⟨z,hz⟩ :=
    (T.fullBoundedValue_apply b z).trans
      (congrArg (T.value b) (Subtype.ext (closedStripValuePoint_coe hz)))
  have hmap := T.stripMap_eq_tube hb hz
  have he := T.frame_eq_tubeFrame hb hz
  apply Bundle.TotalSpace.ext
  · exact hmap.trans (congrArg (fun x ↦ T.tube (z,x)) hval.symm)
  · apply heq_of_eq
    change ((T.frame b z).symm (η z) : E) =
      mfderivWithin IX I T.tube X (z,ξ z) (0,η z)
    rw [partial_mfderivWithin_apply T hz (hξball z hz), hval]
    exact (congrArg (fun f : E ≃L[ℝ] E ↦ f.symm (η z)) he).trans
      (T.tube_frame_symm z (T.value b ⟨z,hz⟩) (T.value_ball hb _) (η z))

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.spatial_original_inverse_frame_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.spatial_original_inverse_frame_smooth
