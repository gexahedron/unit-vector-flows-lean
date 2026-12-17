module

public import JainFirst.DiscSobolevBoundaryChart
public import JainFirst.DiscLinearizationTrine
import all JainFirst.DiscLinearizationTrine
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.TrineMaslovLoop
import all JainFirst.DiscLinearization
import all JainFirst.DiscSobolev

/-!
# Normalized Sobolev charts at the triangle discs

The rotational covariance of the trine moment map transports a single right inverse of
its derivative around the disc boundary. Conjugation extends that family smoothly over
the whole disc. The defining-map chart theorem then supplies the normalized Sobolev
boundary chart and removes the chart hypotheses from the triangle moduli results.
-/

public noncomputable section

open Complex Metric Set TauCeti JainFirst.DiscSobolev
open scoped ComplexConjugate ENNReal NNReal ContDiff unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

private abbrev V := TrineComplexCoordinates
private abbrev G := ℂ × ℝ

private def discRotation (z : ℂ) : V →L[ℝ] V :=
  (ContinuousLinearMap.mul ℝ ℂ (conj z)).prodMap
    ((ContinuousLinearMap.mul ℝ ℂ z).prodMap (ContinuousLinearMap.mul ℝ ℂ z))

private def momentRotation (z : ℂ) : G →L[ℝ] G :=
  (ContinuousLinearMap.mul ℝ ℂ z).prodMap (ContinuousLinearMap.id ℝ ℝ)

private theorem contDiff_discRotation : ContDiff ℝ ∞ discRotation := by
  have hm : ContDiff ℝ ∞ (ContinuousLinearMap.mul ℝ ℂ : ℂ → ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.contDiff _
  have h₂ : ContDiff ℝ ∞ (fun z : ℂ ↦
      (ContinuousLinearMap.mul ℝ ℂ z).prodMap (ContinuousLinearMap.mul ℝ ℂ z)) :=
    (ContinuousLinearMap.prodMapL ℝ ℂ ℂ ℂ ℂ).contDiff.comp (hm.prodMk hm)
  exact (ContinuousLinearMap.prodMapL ℝ ℂ ℂ (ℂ × ℂ) (ℂ × ℂ)).contDiff.comp
    ((hm.comp Complex.conjCLE.contDiff).prodMk h₂)

private theorem contDiff_momentRotation : ContDiff ℝ ∞ momentRotation := by
  have hm : ContDiff ℝ ∞ (ContinuousLinearMap.mul ℝ ℂ : ℂ → ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.contDiff _
  exact (ContinuousLinearMap.prodMapL ℝ ℂ ℂ ℝ ℝ).contDiff.comp
    (hm.prodMk contDiff_const)

private theorem discRotation_circle (w : Circle) :
    discRotation w = (trineBoundaryRotation w).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  change (conj (w : ℂ) * v.1, (w : ℂ) * v.2.1, (w : ℂ) * v.2.2) =
    trineBoundaryRotation w v
  rw [trineBoundaryRotation_apply]
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]

private theorem momentRotation_circle (w : Circle) :
    momentRotation w = (rotateMoment w).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem momentRotation_conj (w : Circle) (v : G) :
    momentRotation w (momentRotation (conj (w : ℂ)) v) = v := by
  apply Prod.ext
  · change (w : ℂ) * (conj (w : ℂ) * v.1) = v.1
    rw [← mul_assoc]
    simp [Complex.mul_conj', w.norm_coe]
  · rfl

private theorem surjective_initialMoment : Function.Surjective
    (fderiv ℝ trineChartMoment (0, trineDiscScale, -trineDiscScale)) := by
  simpa using surjective_fderiv_trineChartMoment_boundary (0 : I)

private def initialMomentRightInverse : G →L[ℝ] V :=
  (ContinuousLinearMap.exists_rightInverse_of_surjective
    (fderiv ℝ trineChartMoment (0, trineDiscScale, -trineDiscScale))
      (LinearMap.range_eq_top.2 surjective_initialMoment)).choose

private theorem initialMomentRightInverse_apply (v : G) :
    fderiv ℝ trineChartMoment (0, trineDiscScale, -trineDiscScale)
      (initialMomentRightInverse v) = v := by
  have h := (ContinuousLinearMap.exists_rightInverse_of_surjective
    (fderiv ℝ trineChartMoment (0, trineDiscScale, -trineDiscScale))
      (LinearMap.range_eq_top.2 surjective_initialMoment)).choose_spec
  exact DFunLike.congr_fun h v

private def momentRightInverse (z : ℂ) : G →L[ℝ] V :=
  (discRotation z).comp (initialMomentRightInverse.comp (momentRotation (conj z)))

private theorem contDiff_momentRightInverse : ContDiff ℝ ∞ momentRightInverse :=
  contDiff_discRotation.clm_comp
    (contDiff_const.clm_comp (contDiff_momentRotation.comp Complex.conjCLE.contDiff))

private theorem momentRightInverse_boundary (w : Circle) :
    (fderiv ℝ trineChartMoment
      (0, trineDiscScale * w, -(trineDiscScale * w))).comp (momentRightInverse w) =
        ContinuousLinearMap.id ℝ G := by
  let A := (trineBoundaryRotation w).restrictScalars ℝ
  let B := rotateMoment w
  let a : V := (0, trineDiscScale, -trineDiscScale)
  have hA : A a = (0, trineDiscScale * w, -(trineDiscScale * w)) := by
    simp [A, a, trineBoundaryRotation_apply, mul_comm]
  have hfun : trineChartMoment ∘ A = B ∘ trineChartMoment :=
    funext fun v ↦ trineChartMoment_rotation w v
  have h₁ := (differentiable_trineChartMoment (A a)).hasFDerivAt.comp a
    A.toContinuousLinearMap.hasFDerivAt
  have h₂ := B.toContinuousLinearMap.hasFDerivAt.comp a
    (differentiable_trineChartMoment a).hasFDerivAt
  rw [hfun] at h₁
  have hD := h₁.unique h₂
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ trineChartMoment _ (discRotation w
    (initialMomentRightInverse (momentRotation (conj (w : ℂ)) v))) = v
  rw [discRotation_circle, ← hA]
  have h := DFunLike.congr_fun hD
    (initialMomentRightInverse (momentRotation (conj (w : ℂ)) v))
  change fderiv ℝ trineChartMoment (A a)
      (A (initialMomentRightInverse (momentRotation (conj (w : ℂ)) v))) =
    B (fderiv ℝ trineChartMoment a
      (initialMomentRightInverse (momentRotation (conj (w : ℂ)) v))) at h
  rw [initialMomentRightInverse_apply] at h
  refine h.trans ?_
  exact (DFunLike.congr_fun (momentRotation_circle w)
    (momentRotation (conj (w : ℂ)) v)).symm.trans (momentRotation_conj w v)

private def rotatedMomentRightInverse (i : Fin 3) (z : ℂ) : G →L[ℝ] V :=
  ((triangleFactorRotation i).restrictScalars ℝ).toContinuousLinearMap.comp
    (momentRightInverse z)

private theorem rotatedMomentRightInverse_boundary (i : Fin 3) (w : Circle) :
    (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)).comp
      (rotatedMomentRightInverse i w) = ContinuousLinearMap.id ℝ G := by
  let P := (triangleFactorRotation i).restrictScalars ℝ
  have hD : fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w) =
      (fderiv ℝ trineChartMoment
        (0, trineDiscScale * w, -(trineDiscScale * w))).comp P.symm.toContinuousLinearMap := by
    have hfun : trineChartMoment ∘ P.symm = triangleChartMoment i := by
      funext x
      rfl
    have hb : P.symm (triangleDiscCoordinates i w) =
        (0, trineDiscScale * w, -(trineDiscScale * w)) :=
      (triangleFactorRotation i).symm_apply_apply _
    have hd := (differentiable_trineChartMoment
      (P.symm (triangleDiscCoordinates i w))).hasFDerivAt
    have h := (hd.comp (triangleDiscCoordinates i w)
      P.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rwa [hfun, hb] at h
  apply ContinuousLinearMap.ext
  intro v
  rw [hD]
  change fderiv ℝ trineChartMoment _ (P.symm (P (momentRightInverse w v))) = v
  rw [P.symm_apply_apply]
  exact DFunLike.congr_fun (momentRightInverse_boundary w) v

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Every actual triangle disc admits a normalized `C¹` Sobolev boundary chart. -/
theorem exists_triangleDisc_boundaryChart (hp : 2 < p) (i : Fin 3) :
    ∃ e : OpenPartialHomeomorph
        (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i)))
        (boundaryMapSet hp (triangleChartLagrangian i)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc (p := p) hp i ∧
      ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1)
        (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i))).subtypeL 0 := by
  have hb : ContDiff ℝ ∞ (triangleDiscCoordinates i) :=
    (show ContDiff ℂ ∞ (triangleDiscCoordinates i) from
      (differentiable_triangleDiscCoordinates i).contDiff).restrict_scalars ℝ
  have hR : ContDiff ℝ ∞ (rotatedMomentRightInverse i) :=
    contDiff_const.clm_comp contDiff_momentRightInverse
  have hΛ : (fun w : Circle ↦
      (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w)).ker) =
        triangleTangentPlanesOf (triangleFactorRotation i) :=
    funext (triangleChartTangent_boundary i)
  rw [← hΛ]
  exact exists_boundaryChart_of_definingMap hp (triangleChartMoment i)
    (contDiff_triangleChartMoment i) (triangleDiscCoordinates i) (hb.of_le (by simp))
    (triangleBoundaryDisc (p := p) hp i) (representativeL_triangleDiscSobolev hp i)
    (rotatedMomentRightInverse i) (hR.of_le (by simp)) (rotatedMomentRightInverse_boundary i)

/-- The actual triangle-disc solution set has a local slice with five-dimensional tangent. -/
theorem triangleDisc_moduliSlice (hp : 2 < p) (i : Fin 3) :
    HasBoundaryModuliSlice (hp := hp)
      (Λ := triangleTangentPlanesOf (triangleFactorRotation i))
      (triangleChartLagrangian i) (triangleBoundaryDisc (p := p) hp i) ∧
      Module.finrank ℝ (boundaryDbarL hp id
        (triangleTangentPlanesOf (triangleFactorRotation i))).ker = 5 := by
  obtain ⟨e, h0, hbase, hC, hlin⟩ := exists_triangleDisc_boundaryChart (p := p) hp i
  exact triangleDisc_moduliSlice_of_chart hp i e h0 hbase hC hlin

/-- There is a normalized triangle-disc chart in which the actual Cauchy–Riemann map is
`C¹`, its derivative is surjective and Fredholm of index five, and its zero set has a
local coordinate chart in `ℝ⁵`. -/
theorem triangleDisc_linearization_moduli (hp : 2 < p) (i : Fin 3) :
    ∃ e : OpenPartialHomeomorph
        (boundaryModel hp (triangleTangentPlanesOf (triangleFactorRotation i)))
        (boundaryMapSet hp (triangleChartLagrangian i)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc (p := p) hp i ∧
      ContDiffOn ℝ 1 (triangleDiscNonlinearDbar hp i e) e.source ∧
      HasFDerivAt (triangleDiscNonlinearDbar hp i e)
        (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))) 0 ∧
      Function.Surjective
        (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))) ∧
      (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))).IsFredholm ∧
      (boundaryDbarL hp id (triangleTangentPlanesOf (triangleFactorRotation i))).index = 5 ∧
      HasDiscZeroChart (hp := hp)
        (Λ := triangleTangentPlanesOf (triangleFactorRotation i)) (fun ξ ↦ (e ξ).1) 5 := by
  obtain ⟨e, h0, hbase, hC, hlin⟩ := exists_triangleDisc_boundaryChart (p := p) hp i
  obtain ⟨hFC, hFD, hS, hF, hi⟩ := triangleDisc_linearization_of_chart hp i e hC hlin
  exact ⟨e, h0, hbase, hFC, hFD, hS, hF, hi,
    triangleDisc_zeroChart_of_chart hp i e h0 hbase hC hlin⟩

end JainFirst
