module

public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoEvaluationInverse
public import JainFirst.PaperFaithful.Pearl2.DiscParametricWeakEquation
public import JainFirst.DiscSobolevTriangleChart
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoEvaluationInverse
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse
import all JainFirst.DiscSobolevTriangleChart
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The normalized compact-disc weak equation has a local implicit
chart when its actual target coefficient varies smoothly. -/

public noncomputable section

open Complex Function Metric Module Set TauCeti
open JainFirst.DiscSobolev
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 5400000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

private def splitPlaneProjection : (Fin 3 → ℂ) →L[ℝ] TrineSplitPlane :=
  splitPlaneRealCoordinates.symm.toLinearMap.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j ↦ Complex.reCLM.comp (ContinuousLinearMap.proj j)))

private theorem splitPlaneProjection_subtype (u : TrineSplitPlane) : splitPlaneProjection u.val = u := by
  change splitPlaneRealCoordinates.symm (splitPlaneRealCoordinates u) = u
  exact splitPlaneRealCoordinates.symm_apply_apply u

private def normalizedTrace (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates)
    (z : closedBall (0 : ℂ) 1) : DiscW1p TrineComplexCoordinates q →L[ℝ] (Fin 3 → ℂ) :=
  (((triangleShear z).comp P.symm.toContinuousLinearMap).restrictScalars ℝ).comp
    ((ContinuousMap.evalCLM ℝ z).comp (representativeL hq))

private def rawTrineReadout (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates) :
    DiscW1p TrineComplexCoordinates q →L[ℝ] TrineSplitPlane × (ℝ × ℝ) :=
  (splitPlaneProjection.comp (normalizedTrace hq P (circleInclusion 1))).prod
    (((-Complex.imCLM).prod Complex.reCLM).comp
      ((ContinuousLinearMap.proj (2 : Fin 3)).comp (normalizedTrace hq P ⟨0, by simp⟩)))

private theorem rawTrineReadout_subtype (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates) :
    (rawTrineReadout hq P).comp (boundarySubmodule hq id (triangleTangentPlanesOf P)).subtypeL =
      trineMarkedReadout hq P := by
  apply ContinuousLinearMap.ext
  intro u
  apply Prod.ext
  · change splitPlaneProjection (normalizedTrace hq P (circleInclusion 1) u.val) = (trineMarkedReadout hq P u).1
    have he : normalizedTrace hq P (circleInclusion 1) u.val = ((trineMarkedReadout hq P u).1).val :=
      (trineMarkedReadout_boundary hq P u).symm
    rw [he, splitPlaneProjection_subtype]
  · rw [show (rawTrineReadout hq P).comp (boundarySubmodule hq id (triangleTangentPlanesOf P)).subtypeL u =
      rawTrineReadout hq P u.val from rfl, trineMarkedReadout_contact]
    let x := P.symm (representativeL hq u.val ⟨0, by simp⟩)
    change (-((triangleShear (0 : ℂ) x) 2).im, ((triangleShear (0 : ℂ) x) 2).re) = _
    rw [triangleShear_apply]
    rfl

abbrev TrineWeakDomain (i : Fin 3) := boundaryModel hq (triangleTangentPlanesOf (triangleFactorRotation i))

abbrev TrineWeakCorrection (T : Type) := T × TrineComplexCoordinates →
    (ℂ →L[ℝ] TrineComplexCoordinates) →L[ℝ] TrineComplexCoordinates

/-- The varying weak equation and the fixed geometric trace conditions
on the literal trine boundary chart. -/
def normalizedTrineWeakEquation (i : Fin 3) (e : OpenPartialHomeomorph (TrineWeakDomain hq i)
    (boundaryMapSet hq (triangleChartLagrangian i))) (A : TrineWeakCorrection T) (hA : Continuous A)
    (v : T × TrineWeakDomain hq i) : DiscLp TrineComplexCoordinates q × (TrineSplitPlane × (ℝ × ℝ)) :=
  (parametricDiscDbar hq A hA (v.1, (e v.2).val),
    rawTrineReadout hq (triangleFactorRotation i) ((e v.2).val - (e 0).val))

private theorem exists_implicit_branch_on [CompleteSpace T] {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : T × X → Y) (hF : ContDiffAt ℝ 1 F (0, 0))
    (hD : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ T X).IsInvertible)
    (U : Set X) (hU : U ∈ 𝓝 0) :
    ∃ g : T → X, g 0 = 0 ∧ ContDiffAt ℝ 1 g 0 ∧
      (∀ᶠ t in 𝓝 0, g t ∈ U ∧ F (t, g t) = F (0, 0)) ∧
      ∀ᶠ x in 𝓝 (0, 0), F x = F (0, 0) ↔ g x.1 = x.2 := by
  let g := hF.implicitFunction (by simp) hD
  have h0 : g 0 = 0 := hF.implicitFunction_apply_self (by simp) hD
  have hC : ContDiffAt ℝ 1 g 0 := hF.contDiffAt_implicitFunction (by simp) hD
  have hg : ∀ᶠ t in 𝓝 0, g t ∈ U := hC.continuousAt.preimage_mem_nhds (h0.symm ▸ hU)
  have hF' : ∀ᶠ t in 𝓝 0, F (t, g t) = F (0, 0) := hF.eventually_apply_implicitFunction (by simp) hD
  exact ⟨g, h0, hC, hg.and hF', hF.eventually_apply_eq_iff_implicitFunction (by simp) hD⟩

private theorem invertible_of_right_and_left_inverse {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X →L[ℝ] Y) (Q : Y →L[ℝ] X)
    (hR : F.comp Q = ContinuousLinearMap.id ℝ Y)
    (hL : Q.comp F = ContinuousLinearMap.id ℝ X) : F.IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse' F Q hR hL, rfl⟩

/-- Existence and local uniqueness for the changing weak equation with
a varying boundary readout and the fixed centre-contact constraint. -/
theorem exists_normalizedTrineWeak_branch [CompleteSpace T] (i : Fin 3) (A : TrineWeakCorrection T) (hA : ContDiff ℝ 1 A)
    (hA₀ : ∀ x, A (0, x) = 0) (a : T → TrineSplitPlane) (ha : ContDiffAt ℝ 1 a 0) (ha₀ : a 0 = 0) :
    ∃ (e : OpenPartialHomeomorph (TrineWeakDomain hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
      (q : T → TrineWeakDomain hq i),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧ q 0 = 0 ∧ ContDiffAt ℝ 1 q 0 ∧
      (∀ᶠ t in 𝓝 (0 : T), q t ∈ e.source ∧
        normalizedTrineWeakEquation hq i e A hA.continuous (t, q t) = (0, (a t, 0))) ∧
      ∀ᶠ v in 𝓝 ((0 : T), (0 : TrineWeakDomain hq i)),
        normalizedTrineWeakEquation hq i e A hA.continuous v = (0, (a v.1, 0)) ↔ q v.1 = v.2 := by
  obtain ⟨e, h0, he, hC, hlin⟩ := exists_triangleDisc_boundaryChart hq i
  let G := normalizedTrineWeakEquation hq i e A hA.continuous
  let F := fun x : T × TrineWeakDomain hq i ↦ G x - (0, (a x.1, 0))
  let b : T × TrineWeakDomain hq i := (0, 0)
  have hC' := hC.contDiffAt (e.open_source.mem_nhds h0)
  have hfst : ContDiffAt ℝ 1 (Prod.fst : T × TrineWeakDomain hq i → T) b := contDiffAt_fst
  have hsnd : ContDiffAt ℝ 1 (Prod.snd : T × TrineWeakDomain hq i → TrineWeakDomain hq i) b :=
    contDiffAt_snd
  have hc : ContDiffAt ℝ 1 (fun v : T × TrineWeakDomain hq i ↦ (e v.2).val) b := by
    exact ContDiffAt.comp (g := fun ξ : TrineWeakDomain hq i ↦ (e ξ).val) b hC' hsnd
  have hParam : ContDiffAt ℝ 1 (fun v : T × TrineWeakDomain hq i ↦ (v.1, (e v.2).val)) b :=
    hfst.prodMk hc
  have hG : ContDiffAt ℝ 1 G b :=
    ((parametricDiscDbar_contDiff hq A hA).contDiffAt.comp b hParam).prodMk
      ((rawTrineReadout hq (triangleFactorRotation i)).contDiff.contDiffAt.comp b
        (hc.sub contDiffAt_const))
  have hF : ContDiffAt ℝ 1 F b :=
    hG.sub (contDiffAt_const.prodMk ((ha.comp b hfst).prodMk contDiffAt_const))
  have hG₀ : G (0, 0) = 0 := by
    unfold G normalizedTrineWeakEquation
    rw [parametricDiscDbar_zero _ _ _ hA₀, he]
    change (dbarL (triangleDiscSobolev i), rawTrineReadout hq (triangleFactorRotation i) (_ - _)) = 0
    rw [dbarL_triangleDiscSobolev, sub_self, map_zero]
    rfl
  have hf₀ : F (0, 0) = 0 := by
    change G (0, 0) - (0, (a 0, 0)) = 0
    rw [hG₀, ha₀]
    exact sub_self _
  let D := boundaryDbarL hq id (triangleTangentPlanesOf (triangleFactorRotation i))
  let R := trineMarkedReadout hq (triangleFactorRotation i)
  have hD : HasFDerivAt (fun x ↦ F (0, x)) (D.prod R) 0 := by
    have hEq : (fun x ↦ parametricDiscDbar hq A hA.continuous (0, (e x).val)) =
        triangleDiscNonlinearDbar hq i e := by
      funext x
      exact parametricDiscDbar_zero _ _ _ hA₀ _
    have hD₁ := (triangleDisc_linearization_of_chart hq i e hC hlin).2.1
    rw [← hEq] at hD₁
    have hD₂ := (rawTrineReadout hq (triangleFactorRotation i)).hasFDerivAt.comp 0 (hlin.sub_const (e 0).val)
    rw [rawTrineReadout_subtype] at hD₂
    exact (hD₁.prodMk hD₂).sub_const (0, (a 0, 0))
  have hpartial : fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ T (TrineWeakDomain hq i) = D.prod R := by
    have h' := hF.differentiableAt (by simp)
    exact ((h'.hasFDerivAt.comp 0 (ContinuousLinearMap.inr ℝ T (TrineWeakDomain hq i)).hasFDerivAt).fderiv).symm.trans hD.fderiv
  obtain ⟨Q, hQR, hQL⟩ := trineMarked_inverse hq (triangleFactorRotation i)
  have hi : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ T (TrineWeakDomain hq i)).IsInvertible := by
    rw [hpartial]
    exact invertible_of_right_and_left_inverse (D.prod R) Q hQR hQL
  obtain ⟨q, hq₀, hqC, hqF, hqUnique⟩ := exists_implicit_branch_on F hF hi e.source
    (e.open_source.mem_nhds h0)
  refine ⟨e, q, h0, he, hq₀, hqC, ?_, ?_⟩
  · filter_upwards [hqF] with t ht
    exact ⟨ht.1, sub_eq_zero.1 (ht.2.trans hf₀)⟩
  · filter_upwards [hqUnique] with v hv
    change G v - (0, (a v.1, 0)) = F (0, 0) ↔ _ at hv
    rwa [hf₀, sub_eq_zero] at hv

end JainFirst.PaperFaithful.Pearl2
