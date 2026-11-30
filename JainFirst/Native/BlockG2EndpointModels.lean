module

public import JainFirst.Native.BlockG2Evaluation
public import JainFirst.DiscSobolevTriangleChart
public import JainFirst.DiscSobolevHemisphereChart
public import JainFirst.Native.GluingNodalMatching
import all JainFirst.DiscFrameTransport
import all JainFirst.DiscFrameTransportHemisphere
import all JainFirst.EquatorDiscRegularity
import all JainFirst.DiscLinearization
import all JainFirst.DiscLinearizationTrine
import all JainFirst.DiscLinearizationHemisphere
import all JainFirst.DiscSobolev

/-!
# Actual disc-chart derivatives and their marked evaluation

Single evaluation regularity is transported by the existing holomorphic frame,
including its action on the continuous Sobolev representative. The normalized
nonlinear boundary-map charts already in the library then realize both the CR
derivative and the derivative of the actual coordinate evaluation. This covers
the cyclic triangle models and every parametrized product hemisphere disc.

These are statements in the existing weak `DiscW1p` completion. They do not
silently identify it with V2's raw jet closure, remove the two marked-disc
automorphisms, or assert smoothing of a constant-strip/disc node.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Module Set TauCeti
open JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

section Frame

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- Holomorphic frame transport preserves the exact equation-kernel evaluation
condition, with evaluation taken on the continuous representative. -/
theorem singleEvaluation_acceptance_of_frame (Φ : HolomorphicDiscFrame E F)
    (Λs : Circle → Submodule ℝ E) (Λ : Circle → Submodule ℝ F)
    (hΛ : ∀ z, (Λs z).map
      ((Φ.frame.toFun (z : ℂ)).toLinearMap.restrictScalars ℝ) = Λ z)
    (z : Circle)
    (h : NativeInterface.SingleEvaluationAcceptance (boundaryDbarL hq id Λs)
      (boundaryEvaluation hq Λs z)) :
    NativeInterface.SingleEvaluationAcceptance (boundaryDbarL hq id Λ)
      (boundaryEvaluation hq Λ z) := by
  obtain ⟨hs, hf⟩ := Φ.boundaryDbarL_transport hq id Λs Λ hΛ
  refine ⟨(hf h.1).1, hs h.2.1, ?_⟩
  intro v
  let w : Λs z := ⟨Φ.inv.toFun z v.val, Φ.inv_mem hΛ z v.val v.property⟩
  obtain ⟨x, hx, he⟩ := h.2.2 w
  let y := Φ.boundaryEquiv hq id Λs Λ hΛ x
  refine ⟨y, ?_, ?_⟩
  · have hc := DFunLike.congr_fun (Φ.lpEquiv_comp_boundaryDbarL hq id Λs Λ hΛ) x
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hx, map_zero] using hc.symm
  · apply Subtype.ext
    change representativeL hq (Φ.frame.w1pL hq x.val) (circleInclusion z) = v.val
    rw [HolomorphicDiscMultiplier.representativeL_w1pL]
    have hev := congrArg Subtype.val he
    change representativeL hq x.val (circleInclusion z) = Φ.inv.toFun z v.val at hev
    rw [hev]
    exact Φ.frame_apply_inv (sphere_subset_closedBall z.property) v.val

private def constantFrame (P : E ≃L[ℂ] F) : HolomorphicDiscFrame E F where
  frame := ⟨univ, isOpen_univ, subset_univ _, fun _ ↦ P.toContinuousLinearMap,
    differentiableOn_const _⟩
  inv := ⟨univ, isOpen_univ, subset_univ _, fun _ ↦ P.symm.toContinuousLinearMap,
    differentiableOn_const _⟩
  inv_comp z hz := by ext; simp
  comp_inv z hz := by ext; simp

end Frame

section CoordinateEvaluation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℝ E] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
  (hq : 2 < q) {Λ : Circle → Submodule ℝ E} {L : Set E}

/-- The actual marked coordinate evaluation in a nonlinear boundary-map chart. -/
@[expose] def chartBoundaryEvaluation
    (e : OpenPartialHomeomorph (boundaryModel hq Λ) (boundaryMapSet hq L))
    (z : Circle) (x : boundaryModel hq Λ) : E :=
  representativeL hq (e x).val (circleInclusion z)

/-- A normalized boundary-map chart realizes the trace operator as the derivative
of its actual marked coordinate evaluation. -/
theorem hasFDerivAt_chartBoundaryEvaluation
    (e : OpenPartialHomeomorph (boundaryModel hq Λ) (boundaryMapSet hq L))
    (hlin : HasFDerivAt (fun x ↦ (e x).val) (boundaryModel hq Λ).subtypeL 0)
    (z : Circle) :
    HasFDerivAt (chartBoundaryEvaluation hq e z)
      ((Λ z).subtypeL.comp (boundaryEvaluation hq Λ z)) 0 := by
  exact (((ContinuousMap.evalCLM ℝ (circleInclusion z)).comp
    (representativeL hq)).hasFDerivAt.comp 0 hlin)

end CoordinateEvaluation

section Triangle

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- All cyclic triangle models satisfy single evaluation regularity on their actual
rotated tangent planes. -/
theorem rotatedTriangle_singleEvaluation_acceptance
    (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates) (z : Circle) :
    NativeInterface.SingleEvaluationAcceptance
      (boundaryDbarL hq id (triangleTangentPlanesOf P))
      (boundaryEvaluation hq (triangleTangentPlanesOf P) z) := by
  apply singleEvaluation_acceptance_of_frame hq (constantFrame P) triangleTangentPlanes
    (triangleTangentPlanesOf P) (fun _ ↦ rfl) z
  exact triangle_singleEvaluation_acceptance hq z

set_option maxHeartbeats 4000000 in
/-- The native cyclic triangle boundary chart realizes the nonlinear CR derivative
and marked evaluation, and that specified derivative has single-evaluation acceptance. -/
theorem exists_triangleChart_evaluation_acceptance (i : Fin 3) (z : Circle) :
    ∃ e : OpenPartialHomeomorph
        (boundaryModel hq (triangleTangentPlanesOf (triangleFactorRotation i)))
        (boundaryMapSet hq (triangleChartLagrangian i)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc (p := q) hq i ∧
      ContDiffOn ℝ 1 (triangleDiscNonlinearDbar hq i e) e.source ∧
      HasFDerivAt (triangleDiscNonlinearDbar hq i e)
        (boundaryDbarL hq id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 ∧
      HasFDerivAt (chartBoundaryEvaluation hq e z)
        (((triangleTangentPlanesOf (triangleFactorRotation i) z).subtypeL).comp
          (boundaryEvaluation hq (triangleTangentPlanesOf (triangleFactorRotation i)) z)) 0 ∧
      NativeInterface.SingleEvaluationAcceptance
        (fderiv ℝ (triangleDiscNonlinearDbar hq i e) 0)
        (boundaryEvaluation hq (triangleTangentPlanesOf (triangleFactorRotation i)) z) := by
  obtain ⟨e, h0, hbase, hC, hlin⟩ := exists_triangleDisc_boundaryChart (p := q) hq i
  obtain ⟨hFC, hFD, _⟩ := triangleDisc_linearization_of_chart hq i e hC hlin
  refine ⟨e, h0, hbase, hFC, hFD, hasFDerivAt_chartBoundaryEvaluation hq e hlin z, ?_⟩
  rw [hFD.fderiv]
  exact rotatedTriangle_singleEvaluation_acceptance hq (triangleFactorRotation i) z

end Triangle

section Hemisphere

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- Every parametrized hemisphere disc has actual covering coordinates whose tangent
operator has single-evaluation acceptance at every marked boundary point. -/
theorem exists_hemisphere_singleEvaluation_acceptance {n : ℕ}
    (u : EquatorTorusDisc n) (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v) :
    ∃ (b : Fin n → Bool) (c : Fin n → Circle → Circle),
      (∀ j, ∀ w ∈ closedBall (0 : ℂ) 1, u j w ∈ (hemisphereChart (b j)).source) ∧
      (∀ j (w : Circle), hemisphereChart (b j) (u j (w : ℂ)) = (c j w : ℂ)) ∧
      ∀ z, NativeInterface.SingleEvaluationAcceptance
        (boundaryDbarL hq id (hemisphereTangentPlanes c))
        (boundaryEvaluation hq (hemisphereTangentPlanes c) z) := by
  choose b g hg hne hsrc hc using fun j ↦ exists_rotatingBoundaryFrame u v hu j
  choose c hcv hcL using hc
  let Φ := diagonalInvFrame g hg hne
  have hΛ (w : Circle) :
      (splitRotatingPlanes (hemispherePartialIndex v.1) w).map
        ((Φ.frame.toFun (w : ℂ)).toLinearMap.restrictScalars ℝ) =
          hemisphereTangentPlanes c w :=
    diagonalInvFrame_map_pi g hg hne (L := fun j w ↦ equatorTangentLine (c j w))
      (L' := fun j w ↦ rotatingLine (hemispherePartialIndex v.1 j) w) hcL w
  refine ⟨b, c, hsrc, hcv, fun z ↦ ?_⟩
  apply singleEvaluation_acceptance_of_frame hq Φ
    (splitRotatingPlanes (hemispherePartialIndex v.1)) (hemisphereTangentPlanes c) hΛ z
  have hk : (fun j : Fin n ↦ ((if j = v.1 then 2 else 0 : ℕ) : ℤ)) =
      hemispherePartialIndex v.1 := by
    funext j
    by_cases hj : j = v.1 <;> simp [hemispherePartialIndex, hj]
  rw [← hk]
  exact split_singleEvaluation_acceptance hq (fun j : Fin n ↦ if j = v.1 then 2 else 0) z

set_option maxHeartbeats 4000000 in
/-- The nonlinear hemisphere chart realizes both derivatives at the actual map,
with no open chart-existence or evaluation-surjectivity premise. -/
theorem exists_hemisphereChart_evaluation_acceptance {n : ℕ}
    (u : EquatorTorusDisc n) (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v) :
    ∃ (b : Fin n → Bool) (c : Fin n → Circle → Circle)
      (e : OpenPartialHomeomorph (boundaryModel hq (hemisphereTangentPlanes c))
        (boundaryMapSet hq (cliffordChartLagrangian n))),
      (∀ j, ∀ w ∈ closedBall (0 : ℂ) 1, u j w ∈ (hemisphereChart (b j)).source) ∧
      (∀ j (w : Circle), hemisphereChart (b j) (u j (w : ℂ)) = (c j w : ℂ)) ∧
      0 ∈ e.source ∧
      (∀ w : closedBall (0 : ℂ) 1,
        representativeL hq (e 0).val w = hemisphereDiscChartCoordinates u b w) ∧
      ContDiffOn ℝ 1 (hemisphereDiscNonlinearDbar hq c e) e.source ∧
      HasFDerivAt (hemisphereDiscNonlinearDbar hq c e)
        (boundaryDbarL hq id (hemisphereTangentPlanes c)) 0 ∧
      ∀ z : Circle,
        HasFDerivAt (chartBoundaryEvaluation hq e z)
          (((hemisphereTangentPlanes c z).subtypeL).comp
            (boundaryEvaluation hq (hemisphereTangentPlanes c) z)) 0 ∧
        NativeInterface.SingleEvaluationAcceptance
          (fderiv ℝ (hemisphereDiscNonlinearDbar hq c e) 0)
          (boundaryEvaluation hq (hemisphereTangentPlanes c) z) := by
  obtain ⟨b, c, hsrc, hc, heval⟩ :=
    exists_hemisphere_singleEvaluation_acceptance hq u v hu
  obtain ⟨e, h0, hC, hlin, hbase⟩ :=
    exists_hemisphereDisc_boundaryChart hq u v hu b c hsrc hc
  have hFD : HasFDerivAt (hemisphereDiscNonlinearDbar hq c e)
      (boundaryDbarL hq id (hemisphereTangentPlanes c)) 0 :=
    hasFDerivAt_chartDbar (hp := hq) (Λ := hemisphereTangentPlanes c) hlin
  refine ⟨b, c, e, hsrc, hc, h0, hbase,
    contDiffOn_chartDbar (hp := hq) (Λ := hemisphereTangentPlanes c) hC, hFD, ?_⟩
  intro z
  refine ⟨hasFDerivAt_chartBoundaryEvaluation hq e hlin z, ?_⟩
  rw [hFD.fderiv]
  exact heval z

end Hemisphere

end JainFirst.Native.BlockG2
