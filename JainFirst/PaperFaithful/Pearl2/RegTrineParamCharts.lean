module

public import JainFirst.PaperFaithful.Pearl2.RegTrineParamFrame
public import JainFirst.DiscSobolevTriangleChart
import all JainFirst.PaperFaithful.Pearl2.RegTrineParamFrame
import all JainFirst.DiscSobolevTriangleChart
import all JainFirst.DiscLinearizationTrine
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.DiscSobolev
import all JainFirst.DiscLinearization
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Genuine weak boundary charts at every Blaschke-parametrized triangle model

The actual coordinate curve and its actual moment right inverse are smooth on
a neighbourhood of the closed disc. Extend them smoothly with the existing
compact-set extension theorem, then apply the existing defining-map boundary
chart theorem. The rational holomorphic frame proves regularity of the actual
chart derivative and every single boundary evaluation. No Sobolev change of
source variable, native raw-jet chart or automorphism slice is postulated.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

namespace Parametric

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

/-- CE03/AD03, adaptation. The actual holomorphic product-chart coordinates
of the cyclic triangle disc with the specified Blaschke source parameter. -/
@[expose] def trineMobiusCoordinates (i : Fin 3) (a : Complex.UnitDisc) (c : Circle)
    (z : ℂ) : TrineComplexCoordinates :=
  triangleDiscCoordinates i (sourceParameter a c z)

private theorem contDiffAt_sourceParameter_closed (a : Complex.UnitDisc) (c : Circle)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ContDiffAt ℂ 2 (sourceParameter a c) z := by
  have he : sourceParameter a c = fun z : ℂ ↦
      (c : ℂ) * ((z - (a : ℂ)) / (1 - conj (a : ℂ) * z)) := by
    funext w
    rw [sourceParameter, blaschkeFactor_of_norm_lt_one a.norm_lt_one]
  rw [he]
  exact contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).div
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
    (denominator_ne_zero a hz))

private theorem exists_coordinate_extension (i : Fin 3) (a : Complex.UnitDisc)
    (c : Circle) :
    ∃ b : ℂ → TrineComplexCoordinates, ContDiff ℝ 2 b ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, b z = trineMobiusCoordinates i a c z := by
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      ContDiffAt ℝ 2 (trineMobiusCoordinates i a c) z := by
    have h : ContDiff ℂ 2 (triangleDiscCoordinates i) :=
      (differentiable_triangleDiscCoordinates i).contDiff
    exact (h.contDiffAt.comp z (contDiffAt_sourceParameter_closed a c hz)).restrict_scalars ℝ
  obtain ⟨b, hb, _, he⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_contDiff_eventuallyEq 2 hb
  exact ⟨b, hb, fun z hz ↦ (he z hz).self_of_nhds⟩

private theorem exists_momentRightInverse_extension (i : Fin 3) (a : Complex.UnitDisc)
    (c : Circle) :
    ∃ R : ℂ → (ℂ × ℝ) →L[ℝ] TrineComplexCoordinates, ContDiff ℝ 2 R ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        R z = JainFirst.rotatedMomentRightInverse i (sourceParameter a c z) := by
  have hR : ContDiff ℝ ∞ (JainFirst.rotatedMomentRightInverse i) :=
    contDiff_const.clm_comp JainFirst.contDiff_momentRightInverse
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      ContDiffAt ℝ 2
        (fun w ↦ JainFirst.rotatedMomentRightInverse i (sourceParameter a c w)) z :=
    (hR.of_le (by simp)).contDiffAt.comp z
      ((contDiffAt_sourceParameter_closed a c hz).restrict_scalars ℝ)
  obtain ⟨R, hR, _, he⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_contDiff_eventuallyEq 2 hb
  exact ⟨R, hR, fun z hz ↦ (he z hz).self_of_nhds⟩

private theorem holomorphic_trineMobiusCoordinates (i : Fin 3) (a : Complex.UnitDisc)
    (c : Circle) : DifferentiableOn ℂ (trineMobiusCoordinates i a c) disc := by
  have hφ := (differentiableOn_sourceParameter a c).mono
    (ball_subset_closedBall.trans (closedBall_subset_poleFree a))
  exact (differentiable_triangleDiscCoordinates i).differentiableOn.comp hφ (mapsTo_univ _ _)

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)

/-- CE03/AD03, adaptation. The actual nonlinear weak chart assertion for
one parametrized triangle model. The weak base is tied on the entire closed
source to the literal coordinate curve, and every derivative is that chart's
actual derivative. This is separate from native raw-jet/sliced acceptance. -/
def TrineMobiusRegularBoundaryChart (i : Fin 3) (a : Complex.UnitDisc) (c : Circle)
    (u : boundaryMapSet hp (triangleChartLagrangian i))
    (e : OpenPartialHomeomorph (boundaryModel hp (trineMobiusTangentPlanes i a c))
      (boundaryMapSet hp (triangleChartLagrangian i))) : Prop :=
  (∀ z : closedBall (0 : ℂ) 1,
      representativeL hp u.val z = trineMobiusCoordinates i a c z) ∧
    dbarL u.val = 0 ∧ 0 ∈ e.source ∧ e 0 = u ∧
    ContDiffOn ℝ 1 (chartDbar (hp := hp) (Λ := trineMobiusTangentPlanes i a c)
      (fun ξ ↦ (e ξ).val)) e.source ∧
    HasFDerivAt (chartDbar (hp := hp) (Λ := trineMobiusTangentPlanes i a c)
      (fun ξ ↦ (e ξ).val)) (boundaryDbarL hp id (trineMobiusTangentPlanes i a c)) 0 ∧
    (fderiv ℝ (chartDbar (hp := hp) (Λ := trineMobiusTangentPlanes i a c)
      (fun ξ ↦ (e ξ).val)) 0).IsFredholm ∧
    (fderiv ℝ (chartDbar (hp := hp) (Λ := trineMobiusTangentPlanes i a c)
      (fun ξ ↦ (e ξ).val)) 0).index = 5 ∧
    ∀ z : Circle,
      HasFDerivAt (chartBoundaryEvaluation hp e z)
        (((trineMobiusTangentPlanes i a c z).subtypeL).comp
          (boundaryEvaluation hp (trineMobiusTangentPlanes i a c) z)) 0 ∧
      NativeInterface.SingleEvaluationAcceptance
        (fderiv ℝ (chartDbar (hp := hp) (Λ := trineMobiusTangentPlanes i a c)
          (fun ξ ↦ (e ξ).val)) 0)
        (boundaryEvaluation hp (trineMobiusTangentPlanes i a c) z)

/-- CE01/CE03/AD03, construction-existence and adaptation. Every explicit
Blaschke-parametrized cyclic triangle disc has one genuine nonlinear weak
boundary chart, regular at every single boundary mark. No chart, frame,
Fredholm, index, source-composition or regularity premise remains. -/
theorem exists_trineMobiusRegularBoundaryChart (i : Fin 3) (a : Complex.UnitDisc)
    (c : Circle) : ∃ u e, TrineMobiusRegularBoundaryChart hp i a c u e := by
  obtain ⟨b, hb, hbeq⟩ := exists_coordinate_extension i a c
  obtain ⟨v, hv, _⟩ := exists_of_contDiff (p := (p : ℝ≥0∞)) (hb.of_le (by norm_num))
  have hrep (z : closedBall (0 : ℂ) 1) : representativeL hp v z = b z :=
    representativeL_eq_of_ae_eq hp v hb.continuous.continuousOn hv z
  have hboundary (w : Circle) : representativeL hp v (circleInclusion w) ∈
      triangleChartLagrangian i := by
    change triangleChartMoment i (representativeL hp v (circleInclusion w)) = 0
    rw [hrep]
    change triangleChartMoment i (b (w : ℂ)) = 0
    rw [hbeq _ (sphere_subset_closedBall w.property)]
    exact triangleChartMoment_boundary i (boundaryParameter a c w)
  let u : boundaryMapSet hp (triangleChartLagrangian i) := ⟨v, hboundary⟩
  have huv : (∀ z : closedBall (0 : ℂ) 1,
      representativeL hp u.val z = trineMobiusCoordinates i a c z) :=
    fun z ↦ (hrep z).trans (hbeq z z.property)
  have hval : valueL v =ᵐ[discMeasure] trineMobiusCoordinates i a c := by
    filter_upwards [hv, ae_restrict_mem disc.isOpen.measurableSet] with z hz hzdisc
    exact hz.trans (hbeq z (ball_subset_closedBall hzdisc))
  have hzero : dbarL u.val = 0 :=
    dbarL_eq_zero_of_holomorphic (holomorphic_trineMobiusCoordinates i a c) hval
  obtain ⟨R, hR, hReq⟩ := exists_momentRightInverse_extension i a c
  have hright (w : Circle) :
      (fderiv ℝ (triangleChartMoment i) (b w)).comp (R w) = ContinuousLinearMap.id ℝ _ := by
    rw [hbeq _ (sphere_subset_closedBall w.property),
      hReq _ (sphere_subset_closedBall w.property)]
    exact JainFirst.rotatedMomentRightInverse_boundary i (boundaryParameter a c w)
  have hplanes : (fun w : Circle ↦ (fderiv ℝ (triangleChartMoment i) (b w)).ker) =
      trineMobiusTangentPlanes i a c := by
    funext w
    rw [hbeq _ (sphere_subset_closedBall w.property)]
    exact triangleChartTangent_boundary i (boundaryParameter a c w)
  have hchart := exists_boundaryChart_of_definingMap hp (triangleChartMoment i)
    (contDiff_triangleChartMoment i) b hb u hrep R hR hright
  rw [hplanes] at hchart
  obtain ⟨e, h₀, he, hC, hlin⟩ := hchart
  have hFD := hasFDerivAt_chartDbar (hp := hp) (Λ := trineMobiusTangentPlanes i a c) hlin
  obtain ⟨_, hFred, hindex, heval⟩ := trineMobiusTangent_regular hp i a c
  refine ⟨u, e, huv, hzero, h₀, he, contDiffOn_chartDbar hC, hFD, ?_, ?_, fun z ↦ ?_⟩
  · rwa [hFD.fderiv]
  · rwa [hFD.fderiv]
  · refine ⟨hasFDerivAt_chartBoundaryEvaluation hp e hlin z, ?_⟩
    rw [hFD.fderiv]
    exact heval z

end Parametric

end JainFirst.PaperFaithful.Pearl2
