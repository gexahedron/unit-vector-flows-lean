module

public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse
import all JainFirst.TriangleDiscRegularity
import all JainFirst.TriangleDiscRegularityConjugation
import all JainFirst.DiscSplit

/-! Carry the normalized marked inverse back through the actual
holomorphic trine frame, with pointwise readback at both source points. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2
open scoped ComplexConjugate ENNReal NNReal

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
  (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates)

abbrev TrineMarkedDomain := boundarySubmodule hq id (triangleTangentPlanesOf P)

private def trineMarkedDomainFrame : TrineMarkedDomain hq P ≃L[ℝ] TrineSplitDomain hq :=
  triangleHoloBoundaryEquiv (fun w : ℂ ↦ w ^ 2) differentiable_sq hq (shearOfConst P) (shearOfQuad P)
    (shearOfInvConst P) (shearOfInvQuad P) (shearOf_inv_left P) (shearOf_inv_right P) _ _
    (mem_triangleTangentPlanesOf_iff P)

private def trineMarkedRangeFrame : DiscLp TrineComplexCoordinates q ≃L[ℝ] DiscLp (Fin 3 → ℂ) q :=
  triangleHoloLpEquiv (fun w : ℂ ↦ w ^ 2) differentiable_sq (shearOfConst P) (shearOfQuad P)
    (shearOfInvConst P) (shearOfInvQuad P) (shearOf_inv_left P) (shearOf_inv_right P)

private theorem trineMarkedDbar_transport (u : TrineMarkedDomain hq P) :
    splitBoundaryDbarL hq triangleTwists (trineMarkedDomainFrame hq P u) =
      trineMarkedRangeFrame P (boundaryDbarL hq id (triangleTangentPlanesOf P) u) := by
  have h := DFunLike.congr_fun (triangleHolo_conj_boundaryDbarL (fun w : ℂ ↦ w ^ 2)
    differentiable_sq hq (shearOfConst P) (shearOfQuad P) (shearOfInvConst P) (shearOfInvQuad P)
    (shearOf_inv_left P) (shearOf_inv_right P) _ _ (mem_triangleTangentPlanesOf_iff P)) u
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, splitBoundaryDbarL,
    trineMarkedDomainFrame, trineMarkedRangeFrame] using h.symm

private theorem trineMarkedFrame_value (u : TrineMarkedDomain hq P) (z : closedBall (0 : ℂ) 1) :
    representativeL hq (trineMarkedDomainFrame hq P u).val z =
      triangleShear z (P.symm (representativeL hq u.val z)) := by
  have h := triangleHoloBoundaryEquiv_coe (fun w : ℂ ↦ w ^ 2) differentiable_sq hq
    (shearOfConst P) (shearOfQuad P) (shearOfInvConst P) (shearOfInvQuad P)
    (shearOf_inv_left P) (shearOf_inv_right P) _ _ (mem_triangleTangentPlanesOf_iff P) u
  have hg := TriangleSmoothFrame.representative_mulW1pL
    (triangleHoloFrame (fun w : ℂ ↦ w ^ 2) differentiable_sq (shearOfConst P) (shearOfQuad P)) hq u.val z
  rw [triangleHoloFrame_toFun_apply, ← h] at hg
  exact hg.trans (shearOf_apply P _ _)

/-- The actual two linear readouts in the untransformed trine coordinates. -/
def trineMarkedReadout : TrineMarkedDomain hq P →L[ℝ] TrineSplitPlane × (ℝ × ℝ) :=
  (trineSplitMarkedReadout hq).comp (trineMarkedDomainFrame hq P).toContinuousLinearMap

theorem trineMarkedReadout_boundary (u : TrineMarkedDomain hq P) :
    ((trineMarkedReadout hq P u).1).val =
      triangleShear 1 (P.symm (representativeL hq u.val (circleInclusion 1))) := by
  change (boundaryEvaluation hq (splitRotatingPlanes triangleTwists) 1
    (trineMarkedDomainFrame hq P u)).val = _
  rw [boundaryEvaluation_apply, trineMarkedFrame_value]
  rfl

/-- In the cyclic coordinate chart the contact equation is the
equality of the two coordinates that meet on its diagonal. -/
theorem trineMarkedReadout_contact (u : TrineMarkedDomain hq P) :
    let y := P.symm (representativeL hq u.val ⟨0, by simp⟩)
    let d := -Complex.I * (y.2.1 - y.2.2)
    (trineMarkedReadout hq P u).2 = (-d.im, d.re) := by
  dsimp only
  change (-((representativeL hq (trineMarkedDomainFrame hq P u).val ⟨0, by simp⟩ (2 : Fin 3)).im),
    (representativeL hq (trineMarkedDomainFrame hq P u).val ⟨0, by simp⟩ (2 : Fin 3)).re) = _
  rw [trineMarkedFrame_value, triangleShear_apply]
  rfl

/-- A bounded inverse for the actual normalized trine equation,
including both the boundary evaluation and the interior diagonal constraint. -/
theorem trineMarked_inverse :
    ∃ Q : (DiscLp TrineComplexCoordinates q × (TrineSplitPlane × (ℝ × ℝ))) →L[ℝ] TrineMarkedDomain hq P,
      ((boundaryDbarL hq id (triangleTangentPlanesOf P)).prod (trineMarkedReadout hq P)).comp Q =
        ContinuousLinearMap.id ℝ _ ∧
      Q.comp ((boundaryDbarL hq id (triangleTangentPlanesOf P)).prod (trineMarkedReadout hq P)) =
        ContinuousLinearMap.id ℝ _ := by
  obtain ⟨Q, hQR, hQL⟩ := trineSplitMarked_inverse hq
  let T := (boundaryDbarL hq id (triangleTangentPlanesOf P)).prod (trineMarkedReadout hq P)
  let S := (splitBoundaryDbarL hq triangleTwists).prod (trineSplitMarkedReadout hq)
  let V := trineMarkedDomainFrame hq P
  let W := (trineMarkedRangeFrame (q := q) P).prodCongr (ContinuousLinearEquiv.refl ℝ (TrineSplitPlane × (ℝ × ℝ)))
  have h (u : TrineMarkedDomain hq P) : S (V u) = W (T u) := Prod.ext (trineMarkedDbar_transport hq P u) rfl
  let R := V.symm.toContinuousLinearMap.comp (Q.comp W.toContinuousLinearMap)
  refine ⟨R, ContinuousLinearMap.ext ?_, ContinuousLinearMap.ext ?_⟩
  · intro y
    change T (V.symm (Q (W y))) = y
    apply W.injective
    rw [← h, V.apply_symm_apply]
    exact DFunLike.congr_fun hQR (W y)
  · intro u
    change V.symm (Q (W (T u))) = u
    rw [← h]
    have he : Q (S (V u)) = V u := DFunLike.congr_fun hQL (V u)
    rw [he, V.symm_apply_apply]

end JainFirst.PaperFaithful.Pearl2
