module

public import JainFirst.Floer.RoundTrineDiscFibreLinearization
public import JainFirst.Floer.RoundTrineDiscSmoothGraph
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.MinimalDiscWeakSmoothness
import all JainFirst.DiscSobolevComposition
import all JainFirst.DiscSobolev
import all JainFirst.DiscLinearizationTrine

/-!
# The true moving-fibre CR residual and its round derivative

The vertical derivative of the same moment flattening multiplies the
Cartesian residual of the actual graph map, in the completed Lᵖ norm.
This residual is smooth. At the round zero the genuine frame is the
identity in the rotated affine coordinates, so the complete nonlinear
derivative is the original Cartesian operator, with its exact scalar
convention and no zero-order correction left over.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2900000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private def roundTrineFrameCoefficient (i : Fin 3) : ℂ × V → V →L[ℝ] V :=
  fiberDerivative (roundTrineDiscFlattening i)

private theorem contDiff_roundTrineFrameCoefficient (i : Fin 3) :
    ContDiff ℝ ∞ (roundTrineFrameCoefficient i) := by
  change ContDiff ℝ ∞ (fun p ↦ (fderiv ℝ (roundTrineDiscFlattening i) p).comp (ContinuousLinearMap.inr ℝ ℂ V))
  exact ((contDiff_roundTrineDiscFlattening i).fderiv_right (by simp)).clm_comp contDiff_const

private theorem roundTrineFrameCoefficient_centre (i : Fin 3) (z : ℂ) :
    roundTrineFrameCoefficient i (z, 0) = ContinuousLinearMap.id ℝ V :=
  (hasFDerivAt_fiberDerivative (roundTrineDiscFlattening i) (p := (z, 0))
    ((contDiff_roundTrineDiscFlattening i).differentiable (by simp) _)).unique
      (hasFDerivAt_roundTrineDiscFlattening_vertical_zero i z)

private def roundTrineFrameField (hq : 2 < q) (i : Fin 3) (x : DiscW1p V q) : C(K, V →L[ℝ] V) :=
  composeField hq (roundTrineFrameCoefficient i) (contDiff_roundTrineFrameCoefficient i).continuous
    (x - (triangleBoundaryDisc hq i).val)

private theorem roundTrineFrameField_apply (hq : 2 < q) (i : Fin 3) (x : DiscW1p V q) (z : K) :
    roundTrineFrameField hq i x z =
      fiberDerivative (roundTrineDiscFlattening i)
        (z, representativeL hq x z - triangleDiscCoordinates i z) := by
  change (composeField hq (roundTrineFrameCoefficient i) _ (x - (triangleBoundaryDisc hq i).val)) z = _
  simp only [composeField, ContinuousMap.comp_apply, ContinuousMap.coe_mk, graphRepresentative_apply,
    map_sub, ContinuousMap.sub_apply]
  change roundTrineFrameCoefficient i (z, representativeL hq x z -
    representativeL hq (triangleDiscSobolev i) z) = _
  rw [representativeL_triangleDiscSobolev]
  rfl

private def roundTrineFrameAction (hq : 2 < q) (i : Fin 3) (x : DiscW1p V q) :
    DiscLp V q →L[ℝ] DiscLp V q :=
  applyFieldL q (roundTrineFrameField hq i x)

private theorem contDiff_roundTrineFrameAction (hq : 2 < q) (i : Fin 3) :
    ContDiff ℝ ∞ (roundTrineFrameAction hq i) := by
  let L : C(K, V →L[ℝ] V) →L[ℝ] (DiscLp V q →L[ℝ] DiscLp V q) := applyFieldL q
  let F := composeField hq (roundTrineFrameCoefficient i) (contDiff_roundTrineFrameCoefficient i).continuous
  change ContDiff ℝ ∞ ((L : _ → _) ∘ F ∘ fun x : DiscW1p V q ↦ x - (triangleBoundaryDisc hq i).val)
  have hC : ContDiff ℝ ∞ F := contDiff_composeField_infty hq (contDiff_roundTrineFrameCoefficient i)
  exact L.contDiff.comp (hC.comp (contDiff_id.sub contDiff_const))

private theorem roundTrineFrameAction_reference (hq : 2 < q) (i : Fin 3) :
    roundTrineFrameAction hq i (triangleBoundaryDisc hq i).val = ContinuousLinearMap.id ℝ (DiscLp V q) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [applyFieldL_ae (q : ℝ≥0∞) (roundTrineFrameField hq i (triangleBoundaryDisc hq i).val) u,
    ae_restrict_mem disc.isOpen.measurableSet] with z h hz
  let z' : K := ⟨z, ball_subset_closedBall hz⟩
  change roundTrineFrameAction hq i (triangleBoundaryDisc hq i).val u z = u z
  rw [roundTrineFrameAction, h, extendField, dite_eq_left z'.property]
  have hrep := representativeL_triangleDiscSobolev hq i z'
  rw [roundTrineFrameField_apply]
  change roundTrineFrameCoefficient i (z, representativeL hq (triangleDiscSobolev i) z' -
    triangleDiscCoordinates i z') (u z) = u z
  rw [hrep, sub_self, roundTrineFrameCoefficient_centre, ContinuousLinearMap.id_apply]

/-- The actual moving-frame Cartesian section written on the completed
nonlinear boundary graph. The reference round moving frame acts by identity. -/
def roundTrineDiscFramedResidual (hq : 2 < q) (i : Fin 3) (x : DiscW1p V q) : DiscLp V q :=
  roundTrineFrameAction hq i x ((-2 * Complex.I : ℂ) • dbarL x)

theorem contDiff_roundTrineDiscFramedResidual (hq : 2 < q) (i : Fin 3) :
    ContDiff ℝ ∞ (roundTrineDiscFramedResidual hq i) :=
  (contDiff_roundTrineFrameAction hq i).clm_apply
    ((dbarL (E := V) (p := (q : ℝ≥0∞))).contDiff.const_smul (-2 * Complex.I : ℂ))

/-- The completed residual is the literal Cartesian weak derivative
multiplied by the geometric flattening differential at the actual point. -/
theorem roundTrineDiscFramedResidual_ae (hq : 2 < q) (i : Fin 3) (x : DiscW1p V q) :
    ∀ᵐ z ∂discMeasure, ∀ hz : z ∈ K,
      roundTrineDiscFramedResidual hq i x z =
        fiberDerivative (roundTrineDiscFlattening i)
          (z, representativeL hq x ⟨z, hz⟩ - triangleDiscCoordinates i z)
          (derivativeL x z Complex.I - Complex.I • derivativeL x z 1) := by
  let c : ℂ := -2 * Complex.I
  filter_upwards [applyFieldL_ae (q : ℝ≥0∞) (roundTrineFrameField hq i x) (c • dbarL x),
    Lp.coeFn_smul c (dbarL x), (conjWirtingerPartL (E := V)).coeFn_compLpL (derivativeL x)]
    with z hf hs hL hz
  change (applyFieldL q (roundTrineFrameField hq i x) (c • dbarL x)) z = _
  rw [hf, hs, extendField, dite_eq_left hz, roundTrineFrameField_apply]
  apply congrArg (fiberDerivative (roundTrineDiscFlattening i) _)
  change c • (dbarL x) z = _
  unfold dbarL
  rw [ContinuousLinearMap.comp_apply, hL]
  change c • ((2 : ℂ)⁻¹ • (derivativeL x z 1 + I • derivativeL x z I)) = _
  rw [smul_smul, show c * (2 : ℂ)⁻¹ = -I by dsimp [c]; ring, smul_add, smul_smul]
  simp only [neg_mul, I_mul_I, neg_neg, one_smul, neg_smul]
  abel

private theorem hasFDerivAt_frameApplied_at_zeroResidual {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X → Y →L[ℝ] Y} {G : X → Y} {D : X →L[ℝ] Y} {x : X}
    (hA : DifferentiableAt ℝ A x) (hG : HasFDerivAt G D x)
    (hAx : A x = ContinuousLinearMap.id ℝ Y) (hGx : G x = 0) :
    HasFDerivAt (fun a ↦ A a (G a)) D x := by
  have h := hA.hasFDerivAt.clm_apply hG
  rw [hAx, hGx, ContinuousLinearMap.id_comp, map_zero, add_zero] at h
  exact h

/-- At the actual round zero the derivative of the nonlinear moving-frame
residual, in the constructed boundary chart, is exactly the affine reference
CR operator with the native Cartesian scaling. -/
theorem hasFDerivAt_roundTrineDiscFramedResidual_chart (hq : 2 < q) (i : Fin 3)
    (e : OpenPartialHomeomorph (RoundTrineDiscWeakGraph hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (he₀ : 0 ∈ e.source) (he : e 0 = triangleBoundaryDisc hq i)
    (hC : ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source)
    (hD : HasFDerivAt (fun ξ ↦ (e ξ).val) (RoundTrineDiscWeakGraph hq i).subtypeL 0) :
    HasFDerivAt (fun ξ ↦ roundTrineDiscFramedResidual hq i (e ξ).val)
      ((-2 * Complex.I : ℂ) • boundaryDbarL hq id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 := by
  let X := RoundTrineDiscWeakGraph hq i
  let c : ℂ := -2 * Complex.I
  let A (ξ : X) := roundTrineFrameAction hq i (e ξ).val
  let G (ξ : X) := c • dbarL (e ξ).val
  have ha : ContDiffAt ℝ ∞ A 0 :=
    (contDiff_roundTrineFrameAction hq i).contDiffAt.comp 0 (hC.contDiffAt (e.open_source.mem_nhds he₀))
  have hg : HasFDerivAt (fun ξ : X ↦ dbarL (e ξ).val)
      (boundaryDbarL hq id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 := by
    change HasFDerivAt (triangleDiscNonlinearDbar hq i e) _ 0
    exact (triangleDisc_linearization_of_chart hq i e (hC.of_le (by simp)) hD).2.1
  have hG : HasFDerivAt G (c • boundaryDbarL hq id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 :=
    hg.const_smul c
  have hA₀ : A 0 = ContinuousLinearMap.id ℝ (DiscLp V q) := by
    change roundTrineFrameAction hq i (e 0).val = _
    rw [he, roundTrineFrameAction_reference]
  have hG₀ : G 0 = 0 := by
    change c • dbarL (e 0).val = 0
    rw [he]
    change c • dbarL (triangleDiscSobolev i) = 0
    rw [dbarL_triangleDiscSobolev, smul_zero]
  change HasFDerivAt (fun ξ : X ↦ A ξ (G ξ)) _ 0
  exact hasFDerivAt_frameApplied_at_zeroResidual (ha.differentiableAt (by simp)) hG hA₀ hG₀

end JainFirst.PaperFaithful.Pearl2
