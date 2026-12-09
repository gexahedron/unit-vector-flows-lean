module

public import JainFirst.Native.BlockG2EndpointModels
import all JainFirst.Native.BlockG2EndpointModels
import all JainFirst.EquatorDiscRegularity
import all JainFirst.DiscFrameTransportHemisphere
import all JainFirst.DiscLinearizationHemisphere
import all JainFirst.DiscSobolevHemisphereChart
import all JainFirst.DiscSplit

/-!
# The same actual hemisphere chart for the operator and all boundary marks

Every actual Maslov-two product-equator disc has a nonlinear weak-W1p chart
whose actual CR derivative is onto and Fredholm of index `n + 2`. That same
chart realizes every single boundary evaluation derivative, onto on the CR
kernel. The existing split model has partial index two in the active factor
and zero in every constant factor; its holomorphic frame and chart engines
are consumed here without a new analytic or native-map carrier.

Identification with V2's raw-jet closure and its automorphism slice remains
the shared native realization task. Twisting affects coefficients, rather
than this real analytic operator.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)

private theorem hemisphere_tangent_allMarks {n : ℕ}
    (u : EquatorTorusDisc n) (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v) :
    ∃ (b : Fin n → Bool) (c : Fin n → Circle → Circle),
      (∀ j, ∀ w ∈ closedBall (0 : ℂ) 1, u j w ∈ (hemisphereChart (b j)).source) ∧
      (∀ j (w : Circle), hemisphereChart (b j) (u j (w : ℂ)) = (c j w : ℂ)) ∧
      (boundaryDbarL hp id (hemisphereTangentPlanes c)).IsFredholm ∧
      (boundaryDbarL hp id (hemisphereTangentPlanes c)).index = (n : ℤ) + 2 ∧
      ∀ z : Circle, NativeInterface.SingleEvaluationAcceptance
        (boundaryDbarL hp id (hemisphereTangentPlanes c))
        (boundaryEvaluation hp (hemisphereTangentPlanes c) z) := by
  choose b g hg hne hsrc hc using fun j ↦ exists_rotatingBoundaryFrame u v hu j
  choose c hcv hcL using hc
  let Φ := diagonalInvFrame g hg hne
  have hΛ (w : Circle) :
      (splitRotatingPlanes (hemispherePartialIndex v.1) w).map
        ((Φ.frame.toFun (w : ℂ)).toLinearMap.restrictScalars ℝ) =
          hemisphereTangentPlanes c w :=
    diagonalInvFrame_map_pi g hg hne (L := fun j w ↦ equatorTangentLine (c j w))
      (L' := fun j w ↦ rotatingLine (hemispherePartialIndex v.1 j) w) hcL w
  obtain ⟨_, hF, hindex⟩ := hemisphereBoundaryDbar_regular hp v.1
  obtain ⟨_, htransport⟩ := Φ.boundaryDbarL_transport hp id
    (splitRotatingPlanes (hemispherePartialIndex v.1)) (hemisphereTangentPlanes c) hΛ
  obtain ⟨hFred, hindex'⟩ := htransport hF
  refine ⟨b, c, hsrc, hcv, hFred, hindex'.trans hindex, fun z ↦ ?_⟩
  apply singleEvaluation_acceptance_of_frame hp Φ
    (splitRotatingPlanes (hemispherePartialIndex v.1)) (hemisphereTangentPlanes c) hΛ z
  have hk : (fun j : Fin n ↦ ((if j = v.1 then 2 else 0 : ℕ) : ℤ)) =
      hemispherePartialIndex v.1 := by
    funext j
    by_cases hj : j = v.1 <;> simp [hemispherePartialIndex, hj]
  rw [← hk]
  exact split_singleEvaluation_acceptance hp (fun j : Fin n ↦ if j = v.1 then 2 else 0) z

/-- CE03/AD03, adaptation. The same actual nonlinear product-equator chart realizes
the fixed J0 CR derivative, its index, and every single boundary-evaluation derivative.
The base representative is the actual parametrized disc in the displayed target charts. -/
def HemisphereRegularBoundaryChart {n : ℕ} (u : EquatorTorusDisc n)
    (b : Fin n → Bool) (c : Fin n → Circle → Circle)
    (e : OpenPartialHomeomorph (boundaryModel hp (hemisphereTangentPlanes c))
      (boundaryMapSet hp (cliffordChartLagrangian n))) : Prop :=
  (∀ j, ∀ w ∈ closedBall (0 : ℂ) 1, u j w ∈ (hemisphereChart (b j)).source) ∧
    (∀ j (w : Circle), hemisphereChart (b j) (u j (w : ℂ)) = (c j w : ℂ)) ∧
    0 ∈ e.source ∧
    (∀ w : closedBall (0 : ℂ) 1,
      representativeL hp (e 0).val w = hemisphereDiscChartCoordinates u b w) ∧
    ContDiffOn ℝ 1 (hemisphereDiscNonlinearDbar hp c e) e.source ∧
    HasFDerivAt (hemisphereDiscNonlinearDbar hp c e)
      (boundaryDbarL hp id (hemisphereTangentPlanes c)) 0 ∧
    (fderiv ℝ (hemisphereDiscNonlinearDbar hp c e) 0).IsFredholm ∧
    (fderiv ℝ (hemisphereDiscNonlinearDbar hp c e) 0).index = (n : ℤ) + 2 ∧
    ∀ z : Circle,
      HasFDerivAt (chartBoundaryEvaluation hp e z)
        (((hemisphereTangentPlanes c z).subtypeL).comp
          (boundaryEvaluation hp (hemisphereTangentPlanes c) z)) 0 ∧
      NativeInterface.SingleEvaluationAcceptance
        (fderiv ℝ (hemisphereDiscNonlinearDbar hp c e) 0)
        (boundaryEvaluation hp (hemisphereTangentPlanes c) z)

/-- CE03/AD03, adaptation. Every actual parametrized product hemisphere has one
genuine nonlinear J0 chart regular at every single boundary mark, with real index n+2.
No splitting-frame, chart-existence, Fredholm, index, or regularity premise remains. -/
theorem exists_hemisphereRegularBoundaryChart {n : ℕ}
    (u : EquatorTorusDisc n) (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v) :
    ∃ b c e, HemisphereRegularBoundaryChart hp u b c e := by
  obtain ⟨b, c, hsrc, hc, hF, hindex, heval⟩ := hemisphere_tangent_allMarks hp u v hu
  obtain ⟨e, h0, hC, hlin, hbase⟩ :=
    exists_hemisphereDisc_boundaryChart hp u v hu b c hsrc hc
  have hFD : HasFDerivAt (hemisphereDiscNonlinearDbar hp c e)
      (boundaryDbarL hp id (hemisphereTangentPlanes c)) 0 :=
    hasFDerivAt_chartDbar (hp := hp) (Λ := hemisphereTangentPlanes c) hlin
  refine ⟨b, c, e, hsrc, hc, h0, hbase,
    contDiffOn_chartDbar (hp := hp) (Λ := hemisphereTangentPlanes c) hC,
    hFD, ?_, ?_, fun z ↦ ?_⟩
  · rwa [hFD.fderiv]
  · rwa [hFD.fderiv]
  · refine ⟨hasFDerivAt_chartBoundaryEvaluation hp e hlin z, ?_⟩
    rw [hFD.fderiv]
    exact heval z

/-- CE03/AD03, adaptation. Every actual Maslov-two product-equator disc, including
its constant factors, has the same-chart regularity assertion. The hemisphere class
is obtained by the integrated exhaustive disc classification, rather than assumed. -/
theorem exists_hemisphereRegularBoundaryChart_of_maslovTwo {n : ℕ}
    (u : EquatorTorusDisc n) (hμ : equatorTorusRelativeMaslov n u.relClass = 2) :
    ∃ b c e, HemisphereRegularBoundaryChart hp u b c e := by
  obtain ⟨v, hv⟩ := u.maslov_eq_two_iff.mp hμ
  exact exists_hemisphereRegularBoundaryChart hp u v hv

end JainFirst.PaperFaithful.Pearl2
