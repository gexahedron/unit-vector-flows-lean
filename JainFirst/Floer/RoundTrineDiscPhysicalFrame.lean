module

public import JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
public import JainFirst.Floer.RoundTrineDiscPhysicalTangent
import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Exact real-model frame of the physical round disc tube

The native frame is the inverse vertical derivative of the same
nonlinear fibre tube. It is the product of the actual trine chart
differential, the actual vertical flattening derivative, and the
constant orthonormal change to the original real manifold model.
-/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 105000
set_option maxHeartbeats 2700000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- The actual tube fibre, with its source base fixed. -/
def roundTrineNativeFibre (i : Fin 3) (g : TriangleRotationGroup)
    (d : OpenPartialHomeomorph (ℂ × V) (ℂ × V)) (z : ℂ) (s : V) : TrineProduct :=
  (trineRotatedAffineChart i g).symm (triangleDiscCoordinates i z + (d.symm (z, s)).2)

/-- The literal native frame at each point is the inverse physical vertical
differential, and sends the tangent of the embedded trine to the supplied
native boundary plane at every displaced boundary point on the brane. -/
theorem exists_roundTrineDiscNativeFibreFrame (i : Fin 3) (g : TriangleRotationGroup)
    (d : OpenPartialHomeomorph (ℂ × V) (ℂ × V))
    (hd : ∀ p : ℂ × V, d p = (p.1, roundTrineDiscFlattening i p))
    (hC : ContDiffOn ℝ ∞ d.symm d.target) (z : ℂ) (s : V) (hs : (z, s) ∈ d.target) :
    let ψ := trineRotatedAffineChart i g
    let t := roundTrineNativeFibre i g d z
    let v := (d.symm (z, s)).2
    ∃ frame : TangentSpace triangleModel (t s) ≃L[ℝ] T,
      (∀ a, roundTrineAmbientLinear (frame a) =
        fiberDerivative (roundTrineDiscFlattening i) (z, v)
          (mfderiv triangleModel 𝓘(ℝ, V) ψ (t s) a)) ∧
      HasMFDerivAt 𝓘(ℝ, V) triangleModel t s
        (frame.symm.toContinuousLinearMap.comp roundTrineAmbientLinear.symm.toContinuousLinearMap) ∧
      ∀ (w : Circle), (w : ℂ) = z → ∀ ht : t s ∈ triangle, ∀ a,
        frame a ∈ roundTrineAmbientPlanes i w ↔
          a ∈ (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) ⟨t s, ht⟩).range := by
  let ψ := trineRotatedAffineChart i g
  let t := roundTrineNativeFibre i g d z
  let v := (d.symm (z, s)).2
  let y := triangleDiscCoordinates i z + v
  let L := roundTrineAmbientLinear
  have hY : y ∈ ψ.target := by rw [trineRotatedAffineChart_target]; trivial
  have hT : t s ∈ ψ.source := ψ.map_target hY
  let C := partialChartFrame ψ (t s) hT
  obtain ⟨B, hB, hB'⟩ := exists_roundTrineDiscVerticalEquiv i d hd hC z s hs
  let frame := (C.trans B).trans L.symm
  have hFrame (a : TangentSpace triangleModel (t s)) :
      L (frame a) = fiberDerivative (roundTrineDiscFlattening i) (z, v)
        (mfderiv triangleModel 𝓘(ℝ, V) ψ (t s) a) := by
    change L (L.symm (B (C a))) = _
    rw [L.apply_symm_apply, ← hB, ← partialChartFrame_toContinuousLinearMap ψ (t s) hT]
    rfl
  have hV : HasFDerivAt (fun p : V ↦ triangleDiscCoordinates i z + (d.symm (z, p)).2)
      B.symm.toContinuousLinearMap s := by
    rw [hB']
    exact (hasFDerivAt_fiberDerivative (fun p ↦ (d.symm p).2) (p := (z, s))
      (((hC.snd).contDiffAt (d.open_target.mem_nhds hs)).differentiableAt (by simp))).const_add _
  have hM := (ψ.symm.mdifferentiableAt (by simp) hY).hasMFDerivAt.comp s hV.hasMFDerivAt
  have hi : (mfderiv 𝓘(ℝ, V) triangleModel ψ.symm y).comp B.symm.toContinuousLinearMap =
      frame.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    have hc := partialChartFrame_symm_apply ψ (t s) hT (B.symm p)
    have hψ : ψ (t s) = y := ψ.right_inv hY
    rw [hψ] at hc
    change mfderiv 𝓘(ℝ, V) triangleModel ψ.symm y (B.symm p) =
      C.symm (B.symm (L (L.symm p)))
    rw [L.apply_symm_apply]
    exact hc.symm
  refine ⟨frame, hFrame, ?_, ?_⟩
  · rw [← hi]
    exact hM
  · intro w hw ht a
    subst z
    let p : TrineLevel := ⟨t s, ht⟩
    have hψ : ψ (t s) = y := ψ.right_inv hY
    have hS : Surjective (fderiv ℝ (triangleChartMoment i) (ψ p.val)) := by
      change Surjective (fderiv ℝ (triangleChartMoment i) (ψ (t s)))
      rw [hψ]
      exact roundTrineDiscPhysicalFibre_momentDerivative_surjective i d hd hC w s hs
    change roundTrineAmbientLinear (frame a) ∈ roundTrineNativePlanes i (w : ℂ) ↔ _
    rw [roundTrineNativePlanes_circle, hFrame, ← triangleChartTangent_boundary,
      trineLevelTangent_range_eq_rotatedAffineMomentKernel i g p hT hS]
    change (fderiv ℝ (triangleChartMoment i) (triangleDiscCoordinates i w))
      (fiberDerivative (roundTrineDiscFlattening i) (w, v)
        (mfderiv triangleModel 𝓘(ℝ, V) ψ (t s) a)) = 0 ↔
      (fderiv ℝ (triangleChartMoment i) (ψ (t s)))
        (mfderiv triangleModel 𝓘(ℝ, V) ψ (t s) a) = 0
    rw [hψ, roundTrineDiscFlattening_boundary_fderiv]
    rfl

end JainFirst.NativeInterface.V2
