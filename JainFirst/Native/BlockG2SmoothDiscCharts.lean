module

public import JainFirst.Native.BlockG2EndpointModels
public import JainFirst.J0SmoothBoundaryChart
import all JainFirst.DiscSobolevHemisphereChart
import all JainFirst.DiscLinearizationHemisphere
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.DiscLinearizationTrine
import all JainFirst.DiscLinearization
import all JainFirst.DiscFrameTransportHemisphere
import all JainFirst.EquatorDiscRegularity
import all JainFirst.EquatorTorusDisc
import all JainFirst.EquatorDisc
import all JainFirst.DiscSobolev

/-!
# Smooth nonlinear disc charts for the nine block models

The integrated smooth Sobolev inverse function theorem upgrades the cyclic
triangle charts to all orders. The six standard product hemisphere discs have
entire affine coordinate maps, so the exact quadratic circle flattening supplies
smooth charts directly. Their actual coordinate evaluations have the specified
trace derivatives and equation-kernel evaluation acceptance.

The completion is the existing weak disc graph. The comparison with V2's raw
jet closure, its brane-coordinate evaluation, and ghost smoothing are not inferred.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Module Set TauCeti
open JainFirst.DiscSobolev
open scoped ComplexConjugate ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- A smooth normalized boundary chart exists at each actual cyclic triangle disc. -/
theorem exists_smooth_triangleDisc_boundaryChart (i : Fin 3) :
    ∃ e : OpenPartialHomeomorph
        (boundaryModel hq (triangleTangentPlanesOf (triangleFactorRotation i)))
        (boundaryMapSet hq (triangleChartLagrangian i)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc (p := q) hq i ∧
      ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).val)
        (boundaryModel hq (triangleTangentPlanesOf (triangleFactorRotation i))).subtypeL 0 := by
  have hb : ContDiff ℝ ∞ (triangleDiscCoordinates i) :=
    (show ContDiff ℂ ∞ (triangleDiscCoordinates i) from
      (differentiable_triangleDiscCoordinates i).contDiff).restrict_scalars ℝ
  have hΛ : (fun w : Circle ↦
      (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)).ker) =
        triangleTangentPlanesOf (triangleFactorRotation i) :=
    funext (triangleChartTangent_boundary i)
  rw [← hΛ]
  exact exists_smooth_boundaryChart_of_regular_definingMap hq (triangleChartMoment i)
    (contDiff_triangleChartMoment i) (triangleDiscCoordinates i) hb
    (triangleBoundaryDisc (p := q) hq i) (representativeL_triangleDiscSobolev hq i)
    (surjective_fderiv_triangleChartMoment_boundary i)

/-- In that native model chart the CR section is smooth in all orders and both
its derivative and its actual marked evaluation are realized. -/
theorem exists_smooth_triangleChart_evaluation_acceptance (i : Fin 3) (z : Circle) :
    ∃ e : OpenPartialHomeomorph
        (boundaryModel hq (triangleTangentPlanesOf (triangleFactorRotation i)))
        (boundaryMapSet hq (triangleChartLagrangian i)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc (p := q) hq i ∧
      triangleDiscNonlinearDbar hq i e 0 = 0 ∧
      ContDiffOn ℝ ∞ (triangleDiscNonlinearDbar hq i e) e.source ∧
      HasFDerivAt (triangleDiscNonlinearDbar hq i e)
        (boundaryDbarL hq id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 ∧
      HasFDerivAt (chartBoundaryEvaluation hq e z)
        (((triangleTangentPlanesOf (triangleFactorRotation i) z).subtypeL).comp
          (boundaryEvaluation hq (triangleTangentPlanesOf (triangleFactorRotation i)) z)) 0 ∧
      NativeInterface.SingleEvaluationAcceptance
        (fderiv ℝ (triangleDiscNonlinearDbar hq i e) 0)
        (boundaryEvaluation hq (triangleTangentPlanesOf (triangleFactorRotation i)) z) := by
  obtain ⟨e, h0, hbase, hC, hlin⟩ := exists_smooth_triangleDisc_boundaryChart hq i
  have hFD : HasFDerivAt (triangleDiscNonlinearDbar hq i e)
      (boundaryDbarL hq id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 :=
    hasFDerivAt_chartDbar hlin
  have hzero : triangleDiscNonlinearDbar hq i e 0 = 0 := by
    change dbarL (e 0).val = 0
    rw [hbase]
    exact dbarL_triangleDiscSobolev i
  refine ⟨e, h0, hbase, hzero,
    (dbarL (E := TrineComplexCoordinates) (p := (q : ℝ≥0∞))).contDiff
    |>.comp_contDiffOn hC, hFD, hasFDerivAt_chartBoundaryEvaluation hq e hlin z, ?_⟩
  rw [hFD.fderiv]
  exact rotatedTriangle_singleEvaluation_acceptance hq (triangleFactorRotation i) z

/-- The fixed phase of a standard hemisphere in its covering product chart. -/
def hemisphereModelPhase (v : Fin 3 × Bool) (p : Fin 3 → Circle) (j : Fin 3) : Circle :=
  if j = v.1 ∧ v.2 = true then (p j)⁻¹ else p j

/-- The actual affine coordinate disc for any of the six standard hemispheres. -/
def hemisphereModelCoordinates (v : Fin 3 × Bool) (p : Fin 3 → Circle)
    (z : ℂ) (j : Fin 3) : ℂ :=
  if j = v.1 then (hemisphereModelPhase v p j : ℂ) * z else hemisphereModelPhase v p j

/-- Its actual circle-valued boundary. -/
def hemisphereModelBoundary (v : Fin 3 × Bool) (p : Fin 3 → Circle)
    (j : Fin 3) (w : Circle) : Circle :=
  if j = v.1 then hemisphereModelPhase v p j * w else hemisphereModelPhase v p j

/-- The affine coordinates are the actual coordinate expression of the standard disc. -/
theorem hemisphereModelCoordinates_realizes (v : Fin 3 × Bool) (p : Fin 3 → Circle)
    (z : ℂ) :
    hemisphereDiscChartCoordinates (EquatorTorusDisc.standardThrough v p)
      (fun j ↦ if j = v.1 then v.2 else false) z = hemisphereModelCoordinates v p z := by
  funext j
  by_cases hj : j = v.1
  · simp only [hemisphereDiscChartCoordinates, EquatorTorusDisc.standardThrough,
      hj, ite_true, EquatorDisc.standard_apply, hemisphereChart_apply_symm,
      hemisphereModelCoordinates, hemisphereModelPhase, true_and]
  · simp [hemisphereDiscChartCoordinates, EquatorTorusDisc.standardThrough, hj,
      EquatorDisc.const, hemisphereChart, hemisphereModelCoordinates, hemisphereModelPhase]

private theorem hemisphereModelCoordinates_smooth (v : Fin 3 × Bool) (p : Fin 3 → Circle) :
    ContDiff ℝ ∞ (hemisphereModelCoordinates v p) := by
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = v.1 <;> simp only [hemisphereModelCoordinates, hj, ite_true, ite_false]
  · fun_prop
  · exact contDiff_const

private theorem hemisphereModelCoordinates_holomorphic
    (v : Fin 3 × Bool) (p : Fin 3 → Circle) :
    Differentiable ℂ (hemisphereModelCoordinates v p) := by
  apply differentiable_pi.mpr
  intro j
  by_cases hj : j = v.1 <;> simp only [hemisphereModelCoordinates, hj, ite_true, ite_false]
  · fun_prop
  · exact differentiable_const _

private theorem hemisphereModelBoundary_values (v : Fin 3 × Bool) (p : Fin 3 → Circle)
    (j : Fin 3) (w : Circle) :
    hemisphereModelCoordinates v p w j = (hemisphereModelBoundary v p j w : ℂ) := by
  by_cases hj : j = v.1 <;>
    simp [hemisphereModelCoordinates, hemisphereModelBoundary, hj]

private theorem smooth_cliffordChart_of_extension
    (c : Fin 3 → Circle → Circle) (f : ℂ → Fin 3 → ℂ) (hf : ContDiff ℝ ∞ f)
    (a : boundaryMapSet hq (cliffordChartLagrangian 3))
    (ha : ∀ z : closedBall (0 : ℂ) 1, representativeL hq a.val z = f z)
    (hc : ∀ j (w : Circle), f w j = (c j w : ℂ)) :
    ∃ e : OpenPartialHomeomorph (boundaryModel hq (hemisphereTangentPlanes c))
        (boundaryMapSet hq (cliffordChartLagrangian 3)),
      0 ∈ e.source ∧ e 0 = a ∧ ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).val)
        (boundaryModel hq (hemisphereTangentPlanes c)).subtypeL 0 := by
  let g : ℂ × (Fin 3 → ℂ) → Fin 3 → ℂ :=
    fun x j ↦ x.2 j + (Complex.normSq (x.2 j) / 2) • f x.1 j
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_pi.mpr
    intro j
    have hv : ContDiff ℝ ∞ (fun x : ℂ × (Fin 3 → ℂ) ↦ x.2 j) :=
      contDiff_pi.mp contDiff_snd j
    have hq' : ContDiff ℝ ∞ (fun x : ℂ × (Fin 3 → ℂ) ↦ Complex.normSq (x.2 j)) := by
      simp only [Complex.normSq_apply]
      exact ((Complex.reCLM.contDiff.comp hv).mul (Complex.reCLM.contDiff.comp hv)).add
        ((Complex.imCLM.contDiff.comp hv).mul (Complex.imCLM.contDiff.comp hv))
    exact hv.add ((hq'.div_const 2).smul ((contDiff_pi.mp hf j).comp contDiff_fst))
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1, g (z, 0) = 0 := by
    intro z _
    ext j
    simp [g]
  have hnorm : ∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivAt (fun v ↦ g (z, v)) (ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) 0 := by
    intro z _
    apply hasFDerivAt_pi'.mpr
    intro j
    let P : (Fin 3 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
    have hP : HasFDerivAt (fun v : Fin 3 → ℂ ↦ v j) P 0 := P.hasFDerivAt
    have hr := Complex.reCLM.hasFDerivAt.comp 0 hP
    have hi := Complex.imCLM.hasFDerivAt.comp 0 hP
    have hq' : HasFDerivAt (fun v : Fin 3 → ℂ ↦ Complex.normSq (v j))
        (0 : (Fin 3 → ℂ) →L[ℝ] ℝ) 0 := by
      simpa only [Complex.normSq_apply, Pi.zero_apply, Complex.zero_re, Complex.zero_im,
        zero_smul, add_zero, Pi.add_def, Pi.mul_def, Function.comp_def,
        Complex.reCLM_apply, Complex.imCLM_apply] using (hr.mul hr).add (hi.mul hi)
    have hhalf : HasFDerivAt (fun v : Fin 3 → ℂ ↦ Complex.normSq (v j) / 2)
        (0 : (Fin 3 → ℂ) →L[ℝ] ℝ) 0 := by
      simpa only [div_eq_mul_inv, smul_zero] using hq'.mul_const ((2 : ℝ)⁻¹)
    simpa only [g, Pi.add_def, ContinuousLinearMap.zero_smulRight, add_zero,
      ContinuousLinearMap.comp_id, P] using hP.add (hhalf.smul_const (f z j))
  apply exists_smooth_boundaryChart_of_flattening hq _ _ a g hg hzero hnorm
  intro w v
  simp only [hemisphereTangentPlanes, Submodule.mem_pi, mem_univ, forall_const,
    cliffordChartLagrangian, mem_ofPred_eq, Pi.add_apply, ha, circleInclusion]
  apply forall_congr'
  intro j
  simpa only [g, hc] using quadratic_circle_flatten (c j w) (v j)

/-- The six actual standard hemisphere discs have smooth normalized nonlinear
boundary charts whose origins are their literal coordinate maps. -/
theorem exists_smooth_hemisphereModel_boundaryChart (v : Fin 3 × Bool)
    (p : Fin 3 → Circle) :
    ∃ (a : boundaryMapSet hq (cliffordChartLagrangian 3))
      (e : OpenPartialHomeomorph
        (boundaryModel hq (hemisphereTangentPlanes (hemisphereModelBoundary v p)))
        (boundaryMapSet hq (cliffordChartLagrangian 3))),
      (∀ z : closedBall (0 : ℂ) 1,
        representativeL hq a.val z = hemisphereModelCoordinates v p z) ∧
      0 ∈ e.source ∧ e 0 = a ∧ ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).val)
        (boundaryModel hq (hemisphereTangentPlanes (hemisphereModelBoundary v p))).subtypeL 0 := by
  have hf := hemisphereModelCoordinates_smooth v p
  obtain ⟨u, hu, _⟩ := exists_of_contDiff (p := (q : ℝ≥0∞)) (hf.of_le (by simp))
  have hrep (z : closedBall (0 : ℂ) 1) :
      representativeL hq u z = hemisphereModelCoordinates v p z :=
    representativeL_eq_of_ae_eq hq u hf.continuous.continuousOn hu z
  let a : boundaryMapSet hq (cliffordChartLagrangian 3) := ⟨u, fun w j ↦ by
    rw [hrep]
    change ‖hemisphereModelCoordinates v p w j‖ = 1
    rw [hemisphereModelBoundary_values]
    exact Circle.norm_coe _⟩
  obtain ⟨e, h0, hbase, hC, hlin⟩ := smooth_cliffordChart_of_extension hq
    (hemisphereModelBoundary v p) (hemisphereModelCoordinates v p) hf a hrep
    (hemisphereModelBoundary_values v p)
  exact ⟨a, e, hrep, h0, hbase, hC, hlin⟩

/-- Single boundary evaluation is regular on the literal standard hemisphere planes,
with the phase frame specified rather than left as an existential chart choice. -/
theorem hemisphereModel_singleEvaluation_acceptance (v : Fin 3 × Bool)
    (p : Fin 3 → Circle) (z : Circle) :
    NativeInterface.SingleEvaluationAcceptance
      (boundaryDbarL hq id (hemisphereTangentPlanes (hemisphereModelBoundary v p)))
      (boundaryEvaluation hq (hemisphereTangentPlanes (hemisphereModelBoundary v p)) z) := by
  let c := hemisphereModelPhase v p
  let g : Fin 3 → ℂ → ℂ := fun j _ ↦ (Complex.I * (c j : ℂ))⁻¹
  have hg (j : Fin 3) : Differentiable ℂ (g j) := differentiable_const _
  have hne (j : Fin 3) (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) : g j w ≠ 0 :=
    inv_ne_zero (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero (c j)))
  let Φ := diagonalInvFrame g hg hne
  have hcL (j : Fin 3) (w : Circle) :
      (equatorTangentLine (hemisphereModelBoundary v p j w)).map
        ((LinearMap.lsmul ℂ ℂ (g j w)).restrictScalars ℝ) =
          rotatingLine (hemispherePartialIndex v.1 j) w := by
    by_cases hj : j = v.1
    · simpa only [hemisphereModelBoundary, hj, ite_true, hemispherePartialIndex,
        g, c, undoCirclePhase] using
        equatorTangentLine_standard_normalized (hemisphereModelPhase v p j) w
    · simpa only [hemisphereModelBoundary, hj, ite_false, hemispherePartialIndex,
        g, c, undoCirclePhase] using
        equatorTangentLine_const_normalized (hemisphereModelPhase v p j) w
  have hΛ (w : Circle) :
      (splitRotatingPlanes (hemispherePartialIndex v.1) w).map
        ((Φ.frame.toFun (w : ℂ)).toLinearMap.restrictScalars ℝ) =
          hemisphereTangentPlanes (hemisphereModelBoundary v p) w :=
    diagonalInvFrame_map_pi g hg hne
      (L := fun j w ↦ equatorTangentLine (hemisphereModelBoundary v p j w))
      (L' := fun j w ↦ rotatingLine (hemispherePartialIndex v.1 j) w) hcL w
  exact singleEvaluation_acceptance_of_frame hq Φ
    (splitRotatingPlanes (hemispherePartialIndex v.1))
    (hemisphereTangentPlanes (hemisphereModelBoundary v p)) hΛ z
    (hemisphere_singleEvaluation_acceptance hq v.1 z)

/-- The smooth standard hemisphere chart realizes the actual nonlinear derivative
and marked evaluation and has the frozen equation-kernel evaluation acceptance. -/
theorem exists_smooth_hemisphereModel_evaluation_acceptance (v : Fin 3 × Bool)
    (p : Fin 3 → Circle) (z : Circle) :
    ∃ (a : boundaryMapSet hq (cliffordChartLagrangian 3))
      (e : OpenPartialHomeomorph
        (boundaryModel hq (hemisphereTangentPlanes (hemisphereModelBoundary v p)))
        (boundaryMapSet hq (cliffordChartLagrangian 3))),
      (∀ w : closedBall (0 : ℂ) 1,
        representativeL hq a.val w = hemisphereModelCoordinates v p w) ∧
      0 ∈ e.source ∧ e 0 = a ∧
      hemisphereDiscNonlinearDbar hq (hemisphereModelBoundary v p) e 0 = 0 ∧
      ContDiffOn ℝ ∞ (hemisphereDiscNonlinearDbar hq (hemisphereModelBoundary v p) e) e.source ∧
      HasFDerivAt (hemisphereDiscNonlinearDbar hq (hemisphereModelBoundary v p) e)
        (boundaryDbarL hq id (hemisphereTangentPlanes (hemisphereModelBoundary v p))) 0 ∧
      HasFDerivAt (chartBoundaryEvaluation hq e z)
        (((hemisphereTangentPlanes (hemisphereModelBoundary v p) z).subtypeL).comp
          (boundaryEvaluation hq (hemisphereTangentPlanes (hemisphereModelBoundary v p)) z)) 0 ∧
      NativeInterface.SingleEvaluationAcceptance
        (fderiv ℝ (hemisphereDiscNonlinearDbar hq (hemisphereModelBoundary v p) e) 0)
        (boundaryEvaluation hq (hemisphereTangentPlanes (hemisphereModelBoundary v p)) z) := by
  obtain ⟨a, e, hrep, h0, hbase, hC, hlin⟩ :=
    exists_smooth_hemisphereModel_boundaryChart hq v p
  have hFD : HasFDerivAt
      (hemisphereDiscNonlinearDbar hq (hemisphereModelBoundary v p) e)
      (boundaryDbarL hq id (hemisphereTangentPlanes (hemisphereModelBoundary v p))) 0 :=
    hasFDerivAt_chartDbar hlin
  have hzero : hemisphereDiscNonlinearDbar hq (hemisphereModelBoundary v p) e 0 = 0 := by
    change dbarL (e 0).val = 0
    rw [hbase]
    apply dbarL_eq_zero_of_holomorphic
      (hemisphereModelCoordinates_holomorphic v p).differentiableOn
    filter_upwards [representativeL_ae hq a.val,
      ae_restrict_mem disc.isOpen.measurableSet] with w hw hwD
    exact (hw hwD).symm.trans (hrep ⟨w, ball_subset_closedBall hwD⟩)
  refine ⟨a, e, hrep, h0, hbase, hzero,
    (dbarL (E := Fin 3 → ℂ) (p := (q : ℝ≥0∞))).contDiff.comp_contDiffOn hC,
    hFD, hasFDerivAt_chartBoundaryEvaluation hq e hlin z, ?_⟩
  rw [hFD.fderiv]
  exact hemisphereModel_singleEvaluation_acceptance hq v p z

end JainFirst.Native.BlockG2
