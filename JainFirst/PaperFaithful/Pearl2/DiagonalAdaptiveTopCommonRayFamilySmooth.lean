module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayField
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Smooth dependence of the actual Eulerian field on the source parameter. -/

public noncomputable section

open Bundle Function TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "𝕌" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕋
local notation "Z" => ℝ × (ℝ × TrineLevel)

private theorem jointCut_smooth :
    ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun p : Z ↦ p.2.1 * topCommonTimeCut p.1) :=
  (contMDiff_fst.comp contMDiff_snd).mul (topCommonTimeCut_smooth.contMDiff.comp contMDiff_fst)

private theorem family_joint_forward :
    ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ topCommonRayFamily p.2.1 p.1 p.2.2) := by
  have hx : ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ p.2.2) :=
    contMDiff_snd.comp (contMDiff_snd : ContMDiff 𝕌 𝕋 ∞ (Prod.snd : Z → ℝ × TrineLevel))
  have hf : ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ trineAdaptiveField_adapted.flow p.1 p.2.2) :=
    trineAdaptiveField_adapted.contMDiff_flow_uncurry.comp (contMDiff_fst.prodMk hx)
  exact topCommonTrineEquiv_smooth.comp (jointCut_smooth.prodMk hf)

private theorem family_joint_inverse :
    ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ (topCommonRayFamily p.2.1 p.1).symm p.2.2) := by
  have hi := topCommonTrineEquiv_inverse_smooth.comp
    (jointCut_smooth.prodMk (contMDiff_snd.comp contMDiff_snd))
  exact trineAdaptiveField_adapted.contMDiff_flow_uncurry.comp (contMDiff_fst.neg.prodMk hi)

/-- The field used on the half-rays is jointly smooth in time, the
source-dependent rotation parameter and the actual trine point. -/
theorem topCommonRayField_joint_smooth :
    ContMDiff 𝕌 (ModelWithCorners.tangent 𝕀) ∞ (fun p : Z ↦
      (⟨p.2.2, topCommonRayField p.2.1 p.1 p.2.2⟩ : TangentBundle 𝕀 TrineLevel)) := by
  let f (p : Z) := topCommonRayFamily p.2.1 p.1 p.2.2
  let g (p : Z) := (p.1, p.2.1, (topCommonRayFamily p.2.1 p.1).symm p.2.2)
  have hf : ContMDiff 𝕌 𝕀 ∞ f := family_joint_forward
  have hg : ContMDiff 𝕌 𝕌 ∞ g :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk family_joint_inverse)
  refine ((Manifold.contMDiff_mfderiv_apply_one_zero hf (by simp)).comp hg).congr fun p ↦ ?_
  have hd := (hf (g p)).mdifferentiableAt (by simp)
  refine TotalSpace.ext ((topCommonRayFamily p.2.1 p.1).apply_symm_apply p.2.2).symm (heq_of_eq ?_)
  change topCommonRayField p.2.1 p.1 p.2.2 = mfderiv 𝕌 𝕀 f (g p) (1, 0)
  rw [topCommonRayField, eulerianField_def, curveVelocity_apply, mfderiv_prod_eq_add_apply hd]
  simp only [map_zero, add_zero]
  rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
