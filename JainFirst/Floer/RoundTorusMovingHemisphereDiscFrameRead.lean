module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameBounds
public import JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
public import JainFirst.Floer.RoundDiscProductEquatorRealChart
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameBounds
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! The exact native frame, actual off-shell boundary values, and Cartesian
raw readout for the moving spherical factor in the original tangent model. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "L" => roundDiscEquatorModelLinear
local notation "G" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "D" => compactDiscResidualL (p := (q : ℝ≥0∞)) roundTorusMovingHemisphereDiscScalarPlanes
local notation "J" => TiltedTorus.sphereStructure
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "I𝕍" => 𝓘(ℝ, F)
local notation "t" => roundTorusMovingHemisphereDiscPhysicalFibre

/-- The placed finite coordinate is pointwise the genuinely represented raw value. -/
theorem roundTorusMovingHemisphereDiscNativeValue_of_represented (hq : 2 < q) (x : W) {ξ : ℂ → F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hx : (x.val : ℂ → F × F × F) =ᵐ[μ] jet ξ) (z : K) :
    roundTorusMovingHemisphereDiscNativeValue hq x z = ξ z := by
  have h := compactDiscRawSlotMapLp_represented (L).toContinuousLinearMap x.val hξ hx
  have hv : (G x).val = compactDiscRawSlotMapLp (L).toContinuousLinearMap x.val :=
    realCompactDiscJetEquiv_val _ _ x
  rw [← hv] at h
  apply (L).injective
  rw [roundTorusMovingHemisphereDiscNativeValue_complex]
  exact representativeL_compactDiscWeakL_of_represented _ hq (G x) ((L) ∘ ξ)
    ((L).continuous.comp_continuousOn hξ.continuousOn) h z

/-- The uniform radius in the original model and its exact complex readout. -/
theorem roundTorusMovingHemisphereDiscNativeValue_lt (hq : 2 < q) {x : W}
    (hx : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq) (z : K) :
    ‖roundTorusMovingHemisphereDiscNativeValue hq x z‖ < 1 / 2 :=
  (ContinuousMap.norm_coe_le_norm (roundTorusMovingHemisphereDiscNativeValue hq x) z).trans_lt
    (mem_ball_zero_iff.1 hx)

theorem roundTorusMovingHemisphereDiscHalfBall (v : F) (hv : ‖v‖ < 1 / 2) :
    ‖L v‖ < 1 := by
  rw [show ‖L v‖ = ‖v‖ from Complex.orthonormalBasisOneI.repr.symm.norm_map v]
  exact hv.trans (by norm_num)

/-- A total frame whose active part is exactly the inverse fibre differential. -/
def roundTorusMovingHemisphereDiscNativeFrame (hq : 2 < q) (a : Circle) (x : W) (z : ℂ) :
    TangentSpace (𝓡 2) (roundTorusMovingHemisphereDiscNativeMap hq a x z) ≃L[ℝ] F := by
  classical
  exact if hz : z ∈ K then
    if hv : ‖roundTorusMovingHemisphereDiscNativeValue hq x ⟨z, hz⟩‖ < 1 / 2 then
      (tangentSpaceCastModel (𝓡 2) _).trans
      ((tangentSpaceCastModel (𝓡 2) (t a z (roundTorusMovingHemisphereDiscNativeValue hq x ⟨z, hz⟩))).symm.trans
        (roundTorusMovingHemisphereDiscFrameAt a z (roundTorusMovingHemisphereDiscNativeValue hq x ⟨z, hz⟩)
          (roundTorusMovingHemisphereDiscHalfBall _ hv)))
    else tangentSpaceCastModel (𝓡 2) _
  else tangentSpaceCastModel (𝓡 2) _

theorem roundTorusMovingHemisphereDiscNativeFrame_read (hq : 2 < q) (a : Circle) {x : W}
    (hx : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq) (z : K)
    (w : TangentSpace (𝓡 2) (roundTorusMovingHemisphereDiscNativeMap hq a x z)) :
    roundTorusMovingHemisphereDiscNativeFrame hq a x z w =
      roundTorusMovingHemisphereDiscFrameAt a z (roundTorusMovingHemisphereDiscNativeValue hq x z)
        (roundTorusMovingHemisphereDiscHalfBall _ (roundTorusMovingHemisphereDiscNativeValue_lt hq hx z)) (w : F) := by
  rw [roundTorusMovingHemisphereDiscNativeFrame, dite_eq_left z.property,
    dite_eq_left (roundTorusMovingHemisphereDiscNativeValue_lt hq hx z)]
  rfl

theorem exists_roundTorusMovingHemisphereDiscNativeFrame_bounds (hq : 2 < q) (a : Circle) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ roundTorusMovingHemisphereDiscNativeRegion hq, ∀ z ∈ closedDisc,
      ∀ w : TangentSpace (𝓡 2) (roundTorusMovingHemisphereDiscNativeMap hq a x z),
        ‖roundTorusMovingHemisphereDiscNativeFrame hq a x z w‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) _ w‖ ∧
        ‖tangentSpaceCastModel (𝓡 2) _ w‖ ≤ C * ‖roundTorusMovingHemisphereDiscNativeFrame hq a x z w‖ := by
  obtain ⟨C, hC, h⟩ := exists_roundTorusMovingHemisphereDiscFrameAt_bounds a
  refine ⟨C, hC, fun x hx z hz v ↦ ?_⟩
  let w : K := ⟨z, hz⟩
  let hv := roundTorusMovingHemisphereDiscNativeValue_lt hq hx w
  let v₀ : F := v
  have H := h z hz (roundTorusMovingHemisphereDiscNativeValue hq x w) hv
    (roundTorusMovingHemisphereDiscHalfBall _ hv) v₀
  change ‖roundTorusMovingHemisphereDiscNativeFrame hq a x w v‖ ≤ C * ‖v₀‖ ∧
    ‖v₀‖ ≤ C * ‖roundTorusMovingHemisphereDiscNativeFrame hq a x w v‖
  rw [roundTorusMovingHemisphereDiscNativeFrame_read hq a hx w v]
  exact H

/-- Literal real Cayley trace at every point of the entire true boundary. -/
theorem roundTorusMovingHemisphereDiscNativeMap_real_boundary (hq : 2 < q) (a : Circle)
    (x : W) (w : Circle) :
    ∃ r : ℝ, L (roundTorusMovingHemisphereDiscNativeValue hq x (circleInclusion w)) = (w : ℂ) * r ∧
      roundTorusMovingHemisphereDiscNativeMap hq a x w = (roundDiscEquatorRealPoint (a * w) (r / 2)).val := by
  obtain ⟨r, hr⟩ := (roundTorusMovingHemisphereDisc_scalar_boundary w _).1
    (roundTorusMovingHemisphereDiscNativeValue_boundary hq x w)
  refine ⟨r, hr, ?_⟩
  change roundTorusMovingHemisphereDiscNativeMap hq a x ((circleInclusion w : K) : ℂ) = _
  rw [roundTorusMovingHemisphereDiscNativeMap_apply]
  change roundTorusMovingHemisphereDiscSpherePoint
    (roundTorusMovingHemisphereDiscCoordinate a w (L (roundTorusMovingHemisphereDiscNativeValue hq x (circleInclusion w)))) =
    (roundDiscEquatorCoordinate (a * w)).symm ((r / 2 : ℝ) : ℂ)
  rw [hr, roundTorusMovingHemisphereDiscCoordinate_boundary_cayley, roundDiscEquatorCoordinate_symm_apply]
  rfl

/-- The Cartesian operator in the sphere's original model. -/
def roundTorusMovingHemisphereDiscNativeResidual : W →L[ℝ] Lp F q μ :=
  (roundDiscEquatorTargetEquiv (q := q)).symm.toContinuousLinearMap.comp ((D).comp (G).toContinuousLinearMap)

theorem roundTorusMovingHemisphereDiscNativeResidual_regular (hq : 2 < q) :
    (roundTorusMovingHemisphereDiscNativeResidual (q := q)).IsFredholm ∧
      (roundTorusMovingHemisphereDiscNativeResidual (q := q)).index = 3 ∧
      Surjective (roundTorusMovingHemisphereDiscNativeResidual (q := q)) := by
  obtain ⟨hF, hI, hS⟩ := roundTorusMovingHemisphereDiscScalarResidual_regular hq
  let e := roundDiscEquatorTargetEquiv (q := q)
  refine ⟨(hF.comp_equiv G).equiv_comp e.symm, ?_, ?_⟩
  · rw [roundTorusMovingHemisphereDiscNativeResidual, ContinuousLinearMap.index_equiv_comp,
      ContinuousLinearMap.index_comp_equiv, hI]
  · exact e.symm.surjective.comp (hS.comp (G).surjective)

/-- The original real completed residual reads the two literal geometric
Cartesian derivative slots of any represented smooth field. -/
theorem roundTorusMovingHemisphereDiscNativeResidual_represented (x : W) {ξ : ℂ → F}
    (_hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hx : (x.val : ℂ → F × F × F) =ᵐ[μ] jet ξ) :
    roundTorusMovingHemisphereDiscNativeResidual x =ᵐ[μ] fun z ↦
      (L).symm (L (fderivWithin ℝ ξ closedDisc z I) - I * L (fderivWithin ℝ ξ closedDisc z 1)) := by
  let A : (ℂ × ℂ × ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)) -
      I • ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))
  have hA : D (G x) =ᵐ[μ] fun z ↦ A ((G x).val z) := A.coeFn_compLpL (G x).val
  have hT : roundTorusMovingHemisphereDiscNativeResidual x =ᵐ[μ] fun z ↦ (L).symm (D (G x) z) :=
    (L).symm.toContinuousLinearMap.coeFn_compLpL (D (G x))
  have hG := compactDiscRawSlotMapLp_ae (L).toContinuousLinearMap x.val
  have hh : (G x).val = compactDiscRawSlotMapLp (L).toContinuousLinearMap x.val :=
    realCompactDiscJetEquiv_val _ _ x
  rw [← hh] at hG
  filter_upwards [hT, hA, hG, hx] with z h₀ h₁ h₂ hₓ
  rw [h₀, h₁, h₂, hₓ]
  simp [A, compactDiscRawSlotMap, surfaceJet, compactDiscNorm, smul_eq_mul]

end JainFirst.NativeInterface.V2
