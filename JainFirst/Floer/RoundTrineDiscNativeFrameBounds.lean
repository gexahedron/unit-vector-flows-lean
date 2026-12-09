module

public import JainFirst.Floer.RoundTrineDiscPhysicalFrame
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.Floer.RoundTrineDiscPhysicalFrame
import all JainFirst.Pairwise.TrineArcFrameBounds
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform bounds for the actual native round-disc frame

In the sphere-product inclusion the genuine inverse vertical derivative
forms a continuous family of injective maps on one real model space.
Its ambient norm is exactly the original tangent model norm. Compactness
therefore bounds the frame and inverse without comparing different chart
choices or making any a priori bound assumption.
-/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open JainFirst.Pairwise.TrineAmbient (trineInclusion trineInclusion_contMDiff norm_mvfderiv_trineInclusion)
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 140000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "W" => Vec3 × (Vec3 × Vec3)
local notation "Iᵥ" => 𝓘(ℝ, V)
local notation "Iₐ" => 𝓘(ℝ, W)

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- On any compact subset of the actual finite tube, one constant bounds
both directions of every frame identified by the genuine vertical
differential. In particular it applies to the frame that already reads
the exact embedded-brane tangent planes. -/
theorem exists_roundTrineDiscNativeUniformFrameBounds (i : Fin 3) (g : TriangleRotationGroup)
    (d : OpenPartialHomeomorph (ℂ × V) (ℂ × V))
    (hd : ∀ p : ℂ × V, d p = (p.1, roundTrineDiscFlattening i p))
    (hC : ContDiffOn ℝ ∞ d.symm d.target) {Kf : Set (ℂ × V)} (hKf : IsCompact Kf)
    (hTarget : Kf ⊆ d.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ z s, (z, s) ∈ Kf →
      ∀ (B : TangentSpace triangleModel (roundTrineNativeFibre i g d z s) ≃L[ℝ] T),
        HasMFDerivAt Iᵥ triangleModel (roundTrineNativeFibre i g d z) s
          (B.symm.toContinuousLinearMap.comp roundTrineAmbientLinear.symm.toContinuousLinearMap) →
        ∀ v, ‖B v‖ ≤ C * ‖tangentSpaceCastModel triangleModel (roundTrineNativeFibre i g d z s) v‖ ∧
          ‖tangentSpaceCastModel triangleModel (roundTrineNativeFibre i g d z s) v‖ ≤ C * ‖B v‖ := by
  let ψ := trineRotatedAffineChart i g
  let L := roundTrineAmbientLinear
  let t (p : ℂ × V) := roundTrineNativeFibre i g d p.1 p.2
  let F : ℂ × V → W := trineInclusion ∘ t
  let A (p : ℂ × V) : T →L[ℝ] W := (fiberDerivative F p).comp L.toContinuousLinearMap
  have hb : ContDiff ℝ ∞ (triangleDiscCoordinates i) :=
    (differentiable_triangleDiscCoordinates i).contDiff.restrict_scalars ℝ
  have ht : ContMDiffOn 𝓘(ℝ, ℂ × V) triangleModel ∞ t d.target := by
    have hP : ContDiffOn ℝ ∞ (fun p : ℂ × V ↦ triangleDiscCoordinates i p.1 + (d.symm p).2)
        d.target := (hb.comp contDiff_fst).contDiffOn.add hC.snd
    exact ψ.symm.contMDiffOn.comp hP.contMDiffOn (fun p _ ↦ by
      change triangleDiscCoordinates i p.1 + (d.symm p).2 ∈ (trineRotatedAffineChart i g).target
      rw [trineRotatedAffineChart_target]
      exact mem_univ _)
  have hF : ContDiffOn ℝ ∞ F d.target :=
    (trineInclusion_contMDiff.comp_contMDiffOn ht).contDiffOn
  have hA : ContinuousOn A d.target := by
    unfold A fiberDerivative
    exact ((hF.continuousOn_fderiv_of_isOpen d.open_target (by simp)).clm_comp
      continuousOn_const).clm_comp continuousOn_const
  have hNorm (p : ℂ × V) (hp : p ∈ d.target)
      (B : TangentSpace triangleModel (t p) ≃L[ℝ] T)
      (hB : HasMFDerivAt Iᵥ triangleModel (roundTrineNativeFibre i g d p.1) p.2
        (B.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap)) (w : T) :
      ‖A p w‖ = ‖tangentSpaceCastModel triangleModel (t p) (B.symm w)‖ := by
    have hD := ((hF p hp).contDiffAt (d.open_target.mem_nhds hp)).differentiableAt (by simp)
    have hI := (trineInclusion_contMDiff (t p)).mdifferentiableAt (by simp)
    have h₁ := hasFDerivAt_fiberDerivative F (p := p) hD
    have h₂ := (hI.hasMFDerivAt.comp p.2 hB).hasFDerivAt
    have h₀ : fiberDerivative F p = (mfderiv triangleModel Iₐ trineInclusion (t p)).comp
        (B.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap) :=
      h₁.unique h₂
    have hEval : A p w = mvfderiv triangleModel trineInclusion (t p) (B.symm w) := by
      change fiberDerivative F p (L w) = _
      rw [h₀]
      change mfderiv triangleModel Iₐ trineInclusion (t p) (B.symm (L.symm (L w))) = _
      rw [L.symm_apply_apply]
      rfl
    exact (congrArg norm hEval).trans (norm_mvfderiv_trineInclusion _ _)
  have hInj (p : ℂ × V) (hp : p ∈ d.target) : Injective (A p) := by
    obtain ⟨B, _, hB, _⟩ := exists_roundTrineDiscNativeFibreFrame i g d hd hC p.1 p.2 hp
    apply (A p).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    change A p w = 0 at hw
    have h := hNorm p hp B hB w
    rw [hw, norm_zero, eq_comm, norm_eq_zero] at h
    apply B.symm.injective
    apply (tangentSpaceCastModel triangleModel (t p)).injective
    simpa only [map_zero] using h
  obtain ⟨C, hCpos, hBound⟩ := exists_norm_bounds_of_compact_injective_family
    hKf A (hA.mono hTarget) (fun p hp ↦ hInj p (hTarget hp))
  refine ⟨C, hCpos, fun z s hp B hB v ↦ ?_⟩
  have h := hBound (z, s) hp (B v)
  have he := hNorm (z, s) (hTarget hp) B hB (B v)
  rw [B.symm_apply_apply] at he
  rw [he] at h
  exact ⟨h.2, h.1⟩

/-- The actual tube's open radius supplies uniform bounds on its closed
half-radius slab, including both the boundary and the disc centre. -/
theorem exists_roundTrineDiscNativeUniformFrameBounds_on_tube
    (i : Fin 3) (g : TriangleRotationGroup) (d : OpenPartialHomeomorph (ℂ × V) (ℂ × V))
    (hd : ∀ p : ℂ × V, d p = (p.1, roundTrineDiscFlattening i p))
    (hC : ContDiffOn ℝ ∞ d.symm d.target) {r : ℝ} (hr : 0 < r)
    (hTarget : ∀ z ∈ closedDisc, ∀ s ∈ ball (0 : V) r, (z, s) ∈ d.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedDisc, ∀ s ∈ closedBall (0 : V) (r / 2),
      ∀ (B : TangentSpace triangleModel (roundTrineNativeFibre i g d z s) ≃L[ℝ] T),
        HasMFDerivAt Iᵥ triangleModel (roundTrineNativeFibre i g d z) s
          (B.symm.toContinuousLinearMap.comp roundTrineAmbientLinear.symm.toContinuousLinearMap) →
        ∀ v, ‖B v‖ ≤ C * ‖tangentSpaceCastModel triangleModel (roundTrineNativeFibre i g d z s) v‖ ∧
          ‖tangentSpaceCastModel triangleModel (roundTrineNativeFibre i g d z s) v‖ ≤ C * ‖B v‖ := by
  let : FiniteDimensional ℝ V := FiniteDimensional.of_injective
    roundTrineAmbientLinear.symm.toLinearMap roundTrineAmbientLinear.symm.injective
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  have hK : IsCompact (closedDisc ×ˢ closedBall (0 : V) (r / 2)) :=
    (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall _ _)
  have hsub : closedDisc ×ˢ closedBall (0 : V) (r / 2) ⊆ d.target := by
    intro p hp
    exact hTarget p.1 hp.1 p.2 (mem_ball.2 ((mem_closedBall.1 hp.2).trans_lt (half_lt_self hr)))
  obtain ⟨C, hCpos, hBound⟩ := exists_roundTrineDiscNativeUniformFrameBounds i g d hd hC hK hsub
  exact ⟨C, hCpos, fun z hz s hs ↦ hBound z s ⟨hz, hs⟩⟩

end JainFirst.NativeInterface.V2
