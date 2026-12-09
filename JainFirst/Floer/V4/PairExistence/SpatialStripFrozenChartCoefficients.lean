module

public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrozenRoundEnd
public import JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum

/-! Exact nonlinear coefficient readout around an arbitrary approximate
map in a frozen chord chart. The centre residual may be nonzero. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Floer.V4 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)

variable (T : SpatialStripTube I (M := M) δ P) (A : PairData (form := form))
  (hform : form.IsNondegenerate) (J : SmoothAlmostComplexStructure I M)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)

local notation "T₀" => T.undoHamiltonian A hform
local notation "Jψ" => J.chartPushforward ψ.toOpenPartialHomeomorph

/-- In the autonomous chart the physical transverse coefficient uses the
same inverse fibre Jacobian as the actual displaced residual. -/
theorem pairFrozenCoefficients_eq_coordinateTube
    {z : Point} (hz : z ∈ openStrip) {x : E} (hx : x ∈ ball 0 T.radius)
    (hy : (T₀).tube (z,x) ∈ ψ.source)
    (hJ : ∀ v : E, chordFlowPulledStructure A hform ((T₀).tube (z,x)) z.2 v =
      J.toEndomorphism ((T₀).tube (z,x)) v) :
    let Φ := (T₀).coordinateTube ψ
    let D := chartFibreFDeriv Φ z x
    T.pairPrincipalInFrame A z x = D.inverse.comp ((Jψ (Φ (z,x))).comp D) ∧
      T.pairZerothResidualInFrame A z x =
        D.inverse (spatialChartCRResidual Φ Jψ (1,0) (0,1) z x) := by
  have hx₀ : x ∈ ball 0 (T₀).radius := hx
  have hTube := T.forward_undoHamiltonian_tube_eventually A hform hz x
  have hX : T.tube (z,x) = chordFlow A 0 z.2 ((T₀).tube (z,x)) := hTube.self_of_nhds
  have hE := T.tube_frame_forward_flow_symm T₀ A hform hz hx hx₀ hTube
  let e : E ≃L[ℝ] E := chordFlowTangentTransport A hform ((T₀).tube (z,x)) z.2
  let C : E ≃L[ℝ] E := partialChartFrame ψ ((T₀).tube (z,x)) hy
  let F : E ≃L[ℝ] E := T.tube_frame z x hx
  let F₀ : E ≃L[ℝ] E := (T₀).tube_frame z x hx₀
  let B := (T₀).coordinateTubeFibreEquiv ψ z x hx₀ hy
  let Φ := (T₀).coordinateTube ψ
  have hInv (v : E) : F (e v) = F₀ v := by
    apply F.symm.injective
    rw [F.symm_apply_apply]
    rw [show F.symm = F₀.symm.trans e from hE]
    change e v = e (F₀.symm (F₀ v))
    rw [F₀.symm_apply_apply]
  change T.pairPrincipalInFrame A z x = (chartFibreFDeriv Φ z x).inverse.comp
      ((Jψ (Φ (z,x))).comp (chartFibreFDeriv Φ z x)) ∧ _
  refine ⟨?_,?_⟩
  · rw [(T₀).chartFibreFDeriv_coordinateTube_eq ψ hz hx₀ hy,ContinuousLinearMap.inverse_equiv]
    apply ContinuousLinearMap.ext
    intro v
    simp only [pairPrincipalInFrame,dite_eq_left hx,ContinuousLinearMap.comp_apply]
    change F (A.complexStructure.tangentEndomorphism (z.2,T.tube (z,x)) (F.symm v)) =
      B.symm (Jψ (Φ (z,x)) (B v))
    change _ = F₀ (C.symm (Jψ (ψ ((T₀).tube (z,x))) (C (F₀.symm v))))
    have hC : C (J.toEndomorphism ((T₀).tube (z,x)) (F₀.symm v)) =
        Jψ (ψ ((T₀).tube (z,x))) (C (F₀.symm v)) :=
      partialChartFrame_structure J ψ hy (F₀.symm v)
    rw [← hC,C.symm_apply_apply]
    have hRead := hJ (F₀.symm v)
    change e.symm (A.complexStructure.tangentEndomorphism
      (z.2,chordFlow A 0 z.2 ((T₀).tube (z,x))) (e (F₀.symm v))) =
        J.toEndomorphism ((T₀).tube (z,x)) (F₀.symm v) at hRead
    rw [hX,show F.symm = F₀.symm.trans e from hE, ← hRead,← hInv,e.apply_symm_apply]
    rfl
  · exact (T.pairZerothResidualInFrame_eq_of_forward_flow T₀ A hform J hz hx hx₀ hTube hJ).trans
      ((T₀).geometricResidualInFrame_eq_coordinateTube ψ J hz hx₀ hy)

/-- The finite chart coefficients are the actual nonlinear coefficients
at every neck point where the shifted model agrees on a neighbourhood. -/
theorem pairFrozenCoefficients_eq_finiteSplice
    (Φ : Z × E → E) (q : Point → Z) {z : Point} (hz : z ∈ openStrip)
    {x : E} (hx : x ∈ ball 0 T.radius) (hy : (T₀).tube (z,x) ∈ ψ.source)
    (hJ : ∀ v : E, chordFlowPulledStructure A hform ((T₀).tube (z,x)) z.2 v =
      J.toEndomorphism ((T₀).tube (z,x)) v)
    (hΦ : DifferentiableAt ℝ Φ (q z,x)) (hq : DifferentiableAt ℝ q z)
    (hEq : (T₀).coordinateTube ψ =ᶠ[𝓝 (z,x)] fun p ↦ Φ (q p.1,p.2)) :
    T.pairPrincipalInFrame A z x = compactSplicePrincipal Φ Jψ ((q z,fderiv ℝ q z),x) ∧
    T.pairZerothResidualInFrame A z x = compactSpliceLowerOrder Φ Jψ ((q z,fderiv ℝ q z),x) := by
  have hFibre : fderiv ℝ (fun v ↦ (T₀).coordinateTube ψ (z,v)) x =
      fderiv ℝ (fun v ↦ Φ (q z,v)) x :=
    (hEq.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto).fderiv_eq
  have hBase : fderiv ℝ (fun w ↦ (T₀).coordinateTube ψ (w,x)) z =
      fderiv ℝ (fun w ↦ Φ (q w,x)) z :=
    (hEq.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto).fderiv_eq
  have hc := T.pairFrozenCoefficients_eq_coordinateTube A hform J ψ hz hx hy hJ
  have hf := compactSpliceCoefficients_eq_actual Φ Jψ q hΦ hq
  refine ⟨hc.1.trans ?_,hc.2.trans ?_⟩
  · rw [hf.1,hEq.self_of_nhds]
    unfold chartFibreFDeriv
    rw [hFibre]
  · rw [hf.2]
    unfold spatialChartCRResidual chartFibreFDeriv chartBaseFDeriv
    rw [hFibre,hBase,hEq.self_of_nhds]

end JainFirst.NativeInterface.V2.SpatialStripTube
