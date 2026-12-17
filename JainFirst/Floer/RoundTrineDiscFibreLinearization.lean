module

public import JainFirst.Floer.RoundTrineDiscFiniteTube
import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts

/-!
# Exact differential of the actual round disc fibre tube

The physical frame is the true differential of the moment flattening
composed with the true product chart frame. Its inverse is the actual
vertical differential of the constructed tube at every point of the
uniform neighbourhood. Differentiating the exact boundary identity gives
the linearized tangent-plane identity at the displaced point.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2700000

local notation "V" => TrineComplexCoordinates

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- At each actual target point of the fibre inverse, the two vertical
derivatives are inverse continuous linear maps. -/
theorem exists_roundTrineDiscVerticalEquiv (i : Fin 3)
    (e : OpenPartialHomeomorph (ℂ × V) (ℂ × V))
    (he : ∀ p : ℂ × V, e p = (p.1, roundTrineDiscFlattening i p))
    (hC : ContDiffOn ℝ ∞ e.symm e.target)
    (z : ℂ) (s : V) (hs : (z, s) ∈ e.target) :
    ∃ B : V ≃L[ℝ] V,
      B.toContinuousLinearMap = fiberDerivative (roundTrineDiscFlattening i) (z, (e.symm (z, s)).2) ∧
      B.symm.toContinuousLinearMap = fiberDerivative (fun p ↦ (e.symm p).2) (z, s) := by
  let v := (e.symm (z, s)).2
  let a := fun p : V ↦ roundTrineDiscFlattening i (z, p)
  let b := fun p : V ↦ (e.symm (z, p)).2
  let A := fiberDerivative (roundTrineDiscFlattening i) (z, v)
  let D := fiberDerivative (fun p ↦ (e.symm p).2) (z, s)
  have heq (p : V) (hp : (z, p) ∈ e.target) : e.symm (z, p) = (z, b p) := by
    have H := e.right_inv hp
    rw [he] at H
    have H₁ := congrArg (fun q : ℂ × V ↦ q.1) H
    exact Prod.ext H₁ rfl
  have hvs : (z, v) ∈ e.source := heq s hs ▸ e.map_target hs
  have hab (p : V) (hp : (z, p) ∈ e.target) : a (b p) = p := by
    have H := e.right_inv hp
    rw [he] at H
    have H₂ := congrArg (fun q : ℂ × V ↦ q.2) H
    exact (congrArg (roundTrineDiscFlattening i) (heq p hp).symm).trans H₂
  have ha : HasFDerivAt a A v := hasFDerivAt_fiberDerivative _ (p := (z, v))
    ((contDiff_roundTrineDiscFlattening i).differentiable (by simp) _)
  have hb : HasFDerivAt b D s := hasFDerivAt_fiberDerivative _ (p := (z, s))
    (((hC.snd).contDiffAt (e.open_target.mem_nhds hs)).differentiableAt (by simp))
  have h₀ : a v = s := hab s hs
  have hc : Continuous (fun p : V ↦ (z, p)) := continuous_const.prodMk continuous_id
  have hL : b ∘ a =ᶠ[𝓝 v] id := by
    filter_upwards [hc.continuousAt.eventually (e.open_source.mem_nhds hvs)] with p hp
    have hl := e.left_inv hp
    rw [he] at hl
    have he₂ := congrArg (fun q : ℂ × V ↦ q.2) hl
    exact he₂
  have hR : a ∘ b =ᶠ[𝓝 s] id := by
    filter_upwards [hc.continuousAt.eventually (e.open_target.mem_nhds hs)] with p hp
    exact hab p hp
  have hb' : HasFDerivAt b D (a v) := by rwa [h₀]
  have hDA : D.comp A = ContinuousLinearMap.id ℝ V :=
    ((hb'.comp v ha).congr_of_eventuallyEq hL.symm).unique (hasFDerivAt_id v)
  have hAD : A.comp D = ContinuousLinearMap.id ℝ V :=
    ((ha.comp s hb).congr_of_eventuallyEq hR.symm).unique (hasFDerivAt_id s)
  exact ⟨ContinuousLinearEquiv.equivOfInverse' A D hAD hDA, rfl, rfl⟩

/-- The displaced literal boundary differential is the fixed tangent-plane
readout composed with the actual vertical derivative of the flattening. -/
theorem roundTrineDiscFlattening_boundary_fderiv (i : Fin 3) (w : Circle) (v : V) :
    (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w + v)) =
      (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)).comp
        (fiberDerivative (roundTrineDiscFlattening i) (w, v)) := by
  let m := triangleChartMoment i
  let x := triangleDiscCoordinates i w
  let D := fderiv ℝ m x
  let f := roundTrineDiscFlattening i
  have hF := hasFDerivAt_fiberDerivative f (p := ((w : ℂ), v))
    ((contDiff_roundTrineDiscFlattening i).differentiable (by simp) _)
  have hA := D.hasFDerivAt.comp v hF
  have he : (fun p : V ↦ D (f (w, p))) = fun p ↦ m (x + p) :=
    funext (roundTrineDiscFlattening_boundary i w)
  rw [show (D ∘ fun p : V ↦ f (w, p)) = (fun p : V ↦ m (x + p)) from he] at hA
  have hm := (((contDiff_triangleChartMoment i).differentiable (by simp) (x + v)).hasFDerivAt.comp v
    ((hasFDerivAt_id (𝕜 := ℝ) v).const_add x))
  rw [ContinuousLinearMap.comp_id] at hm
  exact hm.unique hA

/-- The actual frame for each physical round fibre has exactly the inverse
vertical derivative, and compares the tangent plane with the literal
displaced defining-map derivative on every boundary fibre. -/
theorem exists_roundTrineDiscPhysicalFibreFrame (i : Fin 3) (g : TriangleRotationGroup)
    (e : OpenPartialHomeomorph (ℂ × V) (ℂ × V))
    (he : ∀ p : ℂ × V, e p = (p.1, roundTrineDiscFlattening i p))
    (hC : ContDiffOn ℝ ∞ e.symm e.target)
    (z : ℂ) (s : V) (hs : (z, s) ∈ e.target) :
    let ψ := trineRotatedAffineChart i g
    let y := triangleDiscCoordinates i z + (e.symm (z, s)).2
    let t := fun p : V ↦ ψ.symm (triangleDiscCoordinates i z + (e.symm (z, p)).2)
    ∃ frame : TangentSpace triangleModel (t s) ≃L[ℝ] V,
      HasMFDerivAt 𝓘(ℝ, V) triangleModel t s frame.symm.toContinuousLinearMap ∧
      ∀ (w : Circle), (w : ℂ) = z → ∀ u : TangentSpace triangleModel (t s),
        frame u ∈ triangleTangentPlanesOf (triangleFactorRotation i) w ↔
          (fderiv ℝ (triangleChartMoment i) y)
            (mfderiv triangleModel 𝓘(ℝ, V) ψ (t s) u) = 0 := by
  let ψ := trineRotatedAffineChart i g
  let y := triangleDiscCoordinates i z + (e.symm (z, s)).2
  let t (p : V) := ψ.symm (triangleDiscCoordinates i z + (e.symm (z, p)).2)
  have hT : y ∈ ψ.target := by rw [trineRotatedAffineChart_target]; trivial
  have ht : t s ∈ ψ.source := ψ.map_target hT
  let C := partialChartFrame ψ (t s) ht
  obtain ⟨B, hB, hBs⟩ := exists_roundTrineDiscVerticalEquiv i e he hC z s hs
  let frame := C.trans B
  have hV : HasFDerivAt (fun p : V ↦ triangleDiscCoordinates i z + (e.symm (z, p)).2)
      B.symm.toContinuousLinearMap s := by
    rw [hBs]
    exact (hasFDerivAt_fiberDerivative (fun p ↦ (e.symm p).2) (p := (z, s))
      (((hC.snd).contDiffAt (e.open_target.mem_nhds hs)).differentiableAt (by simp))).const_add _
  have hM := (ψ.symm.mdifferentiableAt (by simp) hT).hasMFDerivAt.comp s hV.hasMFDerivAt
  have hframe : (mfderiv 𝓘(ℝ, V) triangleModel ψ.symm y).comp B.symm.toContinuousLinearMap =
      frame.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    have hc := partialChartFrame_symm_apply ψ (t s) ht (B.symm p)
    have hψ : ψ (t s) = y := ψ.right_inv hT
    rw [hψ] at hc
    exact hc.symm
  refine ⟨frame, ?_, ?_⟩
  · rw [← hframe]
    exact hM
  · intro w hw u
    subst z
    rw [← triangleChartTangent_boundary]
    change (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)) (B (C u)) = 0 ↔ _
    rw [roundTrineDiscFlattening_boundary_fderiv i w, ← hB,
      ContinuousLinearMap.comp_apply, ← partialChartFrame_toContinuousLinearMap ψ (t s) ht]
    rfl

end JainFirst.PaperFaithful.Pearl2
