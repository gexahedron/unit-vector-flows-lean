module

public import JainFirst.Native.BlockG2EndpointModels
import all JainFirst.Native.BlockG2EndpointModels
import all JainFirst.DiscSobolevTriangleChart
import all JainFirst.DiscLinearizationTrine

/-!
# One actual J0 triangle chart for every single boundary mark

The explicit holomorphic splitting proves the homogeneous-label regularity
conclusion directly for each cyclic triangle model. A single nonlinear boundary
chart realizes the same CR derivative and every boundary evaluation derivative.
No generic almost-complex perturbation is required for these model discs.

This is the verified model-disc part of Evans--Lekili's Lemma 3.3.1, not its
full source statement or an identification with the native raw-jet completion.
Transport to all geometrically equivalent representatives and the automorphism
slice in `NativeInterface.V2.DiscEndpointAcceptance` remain separate.
-/

public noncomputable section

open Complex Function Metric Module Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)

/-- CE03/AD03, adaptation. One specified nonlinear chart of actual trine-boundary maps
realizes the fixed J0 CR derivative and all single-boundary-evaluation derivatives.
Both Fredholm index and kernel evaluation are imposed on that actual derivative. -/
def TriangleRegularBoundaryChart (i : Fin 3)
    (e : OpenPartialHomeomorph
      (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i)))
      (boundaryMapSet hp (triangleChartLagrangian i))) : Prop :=
  0 ∈ e.source ∧ e 0 = triangleBoundaryDisc (p := p) hp i ∧
    ContDiffOn ℝ 1 (triangleDiscNonlinearDbar hp i e) e.source ∧
    HasFDerivAt (triangleDiscNonlinearDbar hp i e)
      (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 ∧
    (fderiv ℝ (triangleDiscNonlinearDbar hp i e) 0).IsFredholm ∧
    (fderiv ℝ (triangleDiscNonlinearDbar hp i e) 0).index = 5 ∧
    ∀ z : Circle,
      HasFDerivAt (chartBoundaryEvaluation hp e z)
        (((triangleTangentPlanesOf (triangleFactorRotation i) z).subtypeL).comp
          (boundaryEvaluation hp (triangleTangentPlanesOf (triangleFactorRotation i)) z)) 0 ∧
      NativeInterface.SingleEvaluationAcceptance
        (fderiv ℝ (triangleDiscNonlinearDbar hp i e) 0)
        (boundaryEvaluation hp (triangleTangentPlanesOf (triangleFactorRotation i)) z)

/-- CE03/AD03, adaptation. Each explicit cyclic Maslov-two triangle model has one
actual nonlinear J0 chart regular for every single boundary evaluation. No existence,
splitting-frame, Fredholm, index, or regularity hypothesis remains. -/
theorem exists_triangleRegularBoundaryChart (i : Fin 3) :
    ∃ e, TriangleRegularBoundaryChart hp i e := by
  obtain ⟨e, h0, hbase, hC, hlin⟩ := exists_triangleDisc_boundaryChart (p := p) hp i
  obtain ⟨hFC, hFD, _, hFred, hindex⟩ :=
    triangleDisc_linearization_of_chart hp i e hC hlin
  refine ⟨e, h0, hbase, hFC, hFD, ?_, ?_, fun z ↦ ?_⟩
  · rwa [hFD.fderiv]
  · rwa [hFD.fderiv]
  · refine ⟨hasFDerivAt_chartBoundaryEvaluation hp e hlin z, ?_⟩
    rw [hFD.fderiv]
    exact rotatedTriangle_singleEvaluation_acceptance hp (triangleFactorRotation i) z

end JainFirst.PaperFaithful.Pearl2
