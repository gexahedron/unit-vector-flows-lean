module

public import JainFirst.Floer.RoundDiscProductEquatorNativeTube
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Native.CompactDiscWeakCompletion
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The exact inverse vertical derivative and its two-sided native norm bounds
for the actual constant sphere factor. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 110000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "e" => roundDiscEquatorModelLinear
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

private local instance : T2Space Vec3 := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 3)))

/-- The finite physical fibre of the same original native tube. -/
def roundDiscEquatorPhysicalFibre (a : Circle) (v : F) : UnitSphere :=
  (roundDiscEquatorCoordinate a).symm (e v)

/-- The exact vertical inverse in the original round model. -/
def roundDiscEquatorFrameAt (a : Circle) (v : F) (hv : ‖v‖ < 1 / 2) :
    TangentSpace (𝓡 2) (roundDiscEquatorPhysicalFibre a v) ≃L[ℝ] F := by
  let z := e v
  have hz : z + Complex.I ≠ 0 := (roundDiscEquatorCoordinate_target a z).1
    (roundDiscEquatorCoordinate_target_halfBall a v hv)
  let D := roundDiscEquatorCoordinateDerivative a z hz
  exact (D.symm.trans (tangentSpaceCastModel 𝓘(ℝ, ℂ) z)).trans (e).symm

theorem roundDiscEquatorFrameAt_derivative (a : Circle) (v : F) (hv : ‖v‖ < 1 / 2) :
    HasMFDerivAt 𝓘(ℝ, F) (𝓡 2) (roundDiscEquatorPhysicalFibre a) v
      (roundDiscEquatorFrameAt a v hv).symm.toContinuousLinearMap := by
  have h := hasMFDerivAt_roundDiscEquatorCoordinate_symm a (e v)
    ((roundDiscEquatorCoordinate_target a (e v)).1 (roundDiscEquatorCoordinate_target_halfBall a v hv))
  exact h.comp v ((e).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt)

/-- A compact half-ball of actual inverse differentials has common two-sided
bounds in the true preferred round tangent model. -/
theorem exists_roundDiscEquatorFrameAt_bounds (a : Circle) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : F) (hv : ‖v‖ < 1 / 2),
      ∀ w : TangentSpace (𝓡 2) (roundDiscEquatorPhysicalFibre a v),
        ‖roundDiscEquatorFrameAt a v hv w‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) _ w‖ ∧
        ‖tangentSpaceCastModel (𝓡 2) _ w‖ ≤ C * ‖roundDiscEquatorFrameAt a v hv w‖ := by
  let t := roundDiscEquatorPhysicalFibre a
  let ψ := roundDiscEquatorCoordinate a
  let U := (e) ⁻¹' ψ.target
  have hU : IsOpen U := ψ.open_target.preimage (e).continuous
  let i : UnitSphere → Vec3 := Subtype.val
  let D (v : F) := fderiv ℝ (i ∘ t) v
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ, Vec3) ∞ i := contMDiff_coe_sphere
  have ht : ContMDiffOn 𝓘(ℝ, F) (𝓡 2) ∞ t U :=
    ψ.symm.contMDiffOn.comp (e).toContinuousLinearMap.contDiff.contMDiff.contMDiffOn (fun _ hx ↦ hx)
  have hD : ContinuousOn D U :=
    (hi.comp_contMDiffOn ht).contDiffOn.continuousOn_fderiv_of_isOpen hU (by simp)
  have he (v : F) (hv : v ∈ U) :
      ∃ B : TangentSpace (𝓡 2) (t v) ≃L[ℝ] F,
        ∀ w : F, ‖D v w‖ = ‖tangentSpaceCastModel (𝓡 2) (t v) (B.symm w)‖ := by
    have hw : e v ∈ ψ.target := hv
    let z := e v
    have hn := (roundDiscEquatorCoordinate_target a z).1 hw
    have h := hasMFDerivAt_roundDiscEquatorCoordinate_symm a z hn
    -- Use the actual derivative only; no norm hypothesis is part of the frame.
    let A := roundDiscEquatorCoordinateDerivative a z hn
    let B := ((A.symm.trans (tangentSpaceCastModel 𝓘(ℝ, ℂ) z)).trans (e).symm)
    have ht' : HasMFDerivAt 𝓘(ℝ, F) (𝓡 2) t v B.symm.toContinuousLinearMap :=
      h.comp v ((e).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt)
    have hd := ((hi (t v)).mdifferentiableAt (by simp)).hasMFDerivAt.comp v ht'
    refine ⟨B, fun w ↦ ?_⟩
    change ‖fderiv ℝ (i ∘ t) v w‖ = _
    rw [hd.hasFDerivAt.fderiv]
    exact Floer.V4.norm_mvfderiv_unitSphere_coe _ _
  have hnorm (v : F) (hv : ‖v‖ < 1 / 2) (w : F) :
      ‖D v w‖ = ‖tangentSpaceCastModel (𝓡 2) (t v) ((roundDiscEquatorFrameAt a v hv).symm w)‖ := by
    have hd := ((hi (t v)).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      (roundDiscEquatorFrameAt_derivative a v hv)
    change ‖fderiv ℝ (i ∘ t) v w‖ = _
    rw [hd.hasFDerivAt.fderiv]
    exact Floer.V4.norm_mvfderiv_unitSphere_coe _ _
  let C₀ := closedBall (0 : F) (1 / 2)
  have hSub : C₀ ⊆ U := by
    intro v hv
    change e v ∈ ψ.target
    apply (roundDiscEquatorCoordinate_target a (e v)).2
    intro h
    have he' : e v = -Complex.I := by linear_combination h
    have hh := Complex.orthonormalBasisOneI.repr.symm.norm_map v
    change ‖e v‖ = ‖v‖ at hh
    rw [he', norm_neg, Complex.norm_I] at hh
    have hn := mem_closedBall_zero_iff.1 hv
    linarith
  have hInjective (v : F) (hv : v ∈ C₀) : Injective (D v) := by
    obtain ⟨B, hB⟩ := he v (hSub hv)
    apply (D v).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    change D v w = 0 at hw
    have H := hB w
    rw [hw, norm_zero, eq_comm, norm_eq_zero] at H
    exact B.symm.injective ((tangentSpaceCastModel (𝓡 2) (t v)).injective (by simpa only [map_zero] using H))
  obtain ⟨C, hC, hbound⟩ := Floer.V4.exists_norm_bounds_of_compact_injective_family
    (isCompact_closedBall (0 : F) (1 / 2)) D (hD.mono hSub) hInjective
  refine ⟨C, hC, fun v hv w ↦ ?_⟩
  have H := hbound v (mem_closedBall_zero_iff.2 hv.le) (roundDiscEquatorFrameAt a v hv w)
  rw [hnorm v hv, ContinuousLinearEquiv.symm_apply_apply] at H
  exact ⟨H.2, H.1⟩

end JainFirst.NativeInterface.V2
