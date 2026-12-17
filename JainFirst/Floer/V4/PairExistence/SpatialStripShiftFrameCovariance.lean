module

public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition

/-! The geometric equation and its actual fibre frame are covariant
under the unchanged longitudinal component shifts. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E} {σ : SmoothTwoForm I M}

local notation "Point" => (ℝ × ℝ)

variable (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (e : E ≃L[ℝ] E) (a : ℝ)

private theorem stripHorizontalShift_mem {z : Point} (hz : z ∈ openStrip) : z+(a,0) ∈ openStrip := by
  change (z+(a,0)).2 ∈ Ioo (0 : ℝ) 1
  rwa [Prod.snd_add,add_zero]

omit [IsManifold I ∞ M] in
/-- The actual tube frame on a shifted exterior chart is exactly the
old frame followed by the fixed change of the displacement. -/
theorem tube_frame_horizontalShift_symm
    {z : Point} (hz : z ∈ openStrip) {x : E}
    (hx : x ∈ ball 0 T.radius) (hs : e x ∈ ball 0 S.radius)
    (hEq : T.tube =ᶠ[𝓝 (z,x)] fun p ↦ S.tube (p.1+(a,0),e p.2)) :
    ((T.tube_frame z x hx).symm : E ≃L[ℝ] E) =
      e.trans ((S.tube_frame (z+(a,0)) (e x) hs).symm : E ≃L[ℝ] E) := by
  let f (v : E) := S.tube (z+(a,0),v)
  have hF : MDifferentiableAt 𝓘(ℝ,E) I f (e x) :=
    ((S.tube_contMDiffAt_of_interior (stripHorizontalShift_mem a hz) hs).comp (e x)
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt (by simp)
  have hG : (fun v ↦ T.tube (z,v)) =ᶠ[𝓝 x] f ∘ e :=
    hEq.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hE : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e x :=
    e.toContinuousLinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt
  have hD : fderiv ℝ (⇑e : E → E) x = e.toContinuousLinearMap :=
    e.toContinuousLinearMap.hasFDerivAt.fderiv
  apply ContinuousLinearEquiv.ext
  funext v
  change (T.tube_frame z x hx).symm v = (S.tube_frame (z+(a,0)) (e x) hs).symm (e v)
  rw [T.tube_frame_symm,S.tube_frame_symm]
  have h₀ : (mfderiv 𝓘(ℝ,E) I (fun q ↦ T.tube (z,q)) x v : E) = mfderiv 𝓘(ℝ,E) I (f ∘ e) x v :=
    DFunLike.congr_fun (hG.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)) v
  have h₁ := mfderiv_comp_apply x hF hE v
  rw [mfderiv_eq_fderiv,hD] at h₁
  exact h₀.trans h₁

omit [IsManifold I ∞ M] in
private theorem tube_base_horizontalShift_fderiv {z : Point} (hz : z ∈ openStrip)
    {x : E} (hs : e x ∈ ball 0 S.radius)
    (hEq : T.tube =ᶠ[𝓝 (z,x)] fun p ↦ S.tube (p.1+(a,0),e p.2)) :
    mfderiv 𝓘(ℝ,Point) I (fun w ↦ T.tube (w,x)) z =
      mfderiv 𝓘(ℝ,Point) I (fun w ↦ S.tube (w,e x)) (z+(a,0)) := by
  let f (w : Point) := S.tube (w,e x)
  let g (w : Point) := w+(a,0)
  have hd : MDifferentiableAt 𝓘(ℝ,Point) I f (z+(a,0)) :=
    ((S.tube_contMDiffAt_of_interior (stripHorizontalShift_mem a hz) hs).comp (z+(a,0))
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).mdifferentiableAt (by simp)
  have hg : HasFDerivAt g (ContinuousLinearMap.id ℝ Point) z := (hasFDerivAt_id z).add_const (a,0)
  have he : (fun w ↦ T.tube (w,x)) =ᶠ[𝓝 z] f ∘ g :=
    hEq.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto
  rw [he.mfderiv_eq,mfderiv_comp z hd hg.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hg.fderiv]
  exact ContinuousLinearMap.comp_id _

/-- Covariance of the genuine displaced principal and lower-order
coefficients, valid in the two exact outer regions of the splice. -/
theorem pairCoefficients_horizontalShift (A : StripData (I := I) σ)
    {z : Point} (hz : z ∈ openStrip) {x : E}
    (hx : x ∈ ball 0 T.radius) (hs : e x ∈ ball 0 S.radius)
    (hEq : T.tube =ᶠ[𝓝 (z,x)] fun p ↦ S.tube (p.1+(a,0),e p.2)) :
    T.pairPrincipalInFrame A z x =
      e.symm.toContinuousLinearMap.comp ((S.pairPrincipalInFrame A (z+(a,0)) (e x)).comp
        e.toContinuousLinearMap) ∧
    T.pairZerothResidualInFrame A z x = e.symm (S.pairZerothResidualInFrame A (z+(a,0)) (e x)) := by
  let F := T.tube_frame z x hx
  let G := S.tube_frame (z+(a,0)) (e x) hs
  have hF : (F.symm : E ≃L[ℝ] E) = e.trans (G.symm : E ≃L[ℝ] E) :=
    S.tube_frame_horizontalShift_symm T e a hz hx hs hEq
  have hF' : (F : E ≃L[ℝ] E) = (G : E ≃L[ℝ] E).trans e.symm :=
    congrArg ContinuousLinearEquiv.symm hF
  have hT : T.tube (z,x) = S.tube (z+(a,0),e x) := hEq.self_of_nhds
  have ht : (z+(a,0)).2 = z.2 := add_zero _
  have hD := S.tube_base_horizontalShift_fderiv T e a hz hs hEq
  constructor
  · simp only [pairPrincipalInFrame,dite_eq_left hx,dite_eq_left hs]
    change F.toContinuousLinearMap.comp
      ((A.complexStructure.tangentEndomorphism (z.2,T.tube (z,x))).comp F.symm.toContinuousLinearMap) = _
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply]
    change F (A.complexStructure.tangentEndomorphism (z.2,T.tube (z,x)) (F.symm v)) =
      e.symm (G (A.complexStructure.tangentEndomorphism ((z+(a,0)).2,S.tube (z+(a,0),e x))
        (G.symm (e v))))
    rw [hF,hF',ht,hT]
    rfl
  · simp only [pairZerothResidualInFrame,dite_eq_left hx,dite_eq_left hs]
    change F _ = e.symm (G _)
    rw [hD,ht,hT,hF']
    rfl

end JainFirst.NativeInterface.V2.SpatialStripTube
