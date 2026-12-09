module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryCutoff
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
import all TauCeti.Geometry.Manifold.Flow.Eulerian
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayFamilySmooth

/-! The common ordered equation is smooth in the source parameter, time, and target. -/

public noncomputable section

open Bundle Function Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "𝕌" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕋
local notation "Z" => ℝ × (ℝ × TrineLevel)

private theorem sharedJointCut_smooth :
    ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun p : Z ↦ p.2.1 * topCommonTimeCut p.1) :=
  (contMDiff_fst.comp contMDiff_snd).mul (topCommonTimeCut_smooth.contMDiff.comp contMDiff_fst)

private theorem sharedFamily_joint_forward :
    ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ sharedBinaryInputFamily p.2.1 p.1 p.2.2) := by
  have hx : ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ p.2.2) :=
    contMDiff_snd.comp (contMDiff_snd : ContMDiff 𝕌 𝕋 ∞ (Prod.snd : Z → ℝ × TrineLevel))
  have hf : ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ trineAdaptiveField_adapted.flow p.1 p.2.2) :=
    trineAdaptiveField_adapted.contMDiff_flow_uncurry.comp (contMDiff_fst.prodMk hx)
  let g (p : Z) := (p.2.1 * topCommonTimeCut p.1, trineAdaptiveField_adapted.flow p.1 p.2.2)
  have hg : ContMDiff 𝕌 𝕋 ∞ g := sharedJointCut_smooth.prodMk hf
  change ContMDiff 𝕌 𝕀 ∞ ((fun p : ℝ × TrineLevel ↦ sharedBinaryMove p.1 p.2) ∘ g)
  exact sharedBinaryMove_smooth.comp hg

private theorem sharedFamily_joint_inverse :
    ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ (sharedBinaryInputFamily p.2.1 p.1).symm p.2.2) := by
  have hi := sharedBinaryMove_inverse_smooth.comp
    (sharedJointCut_smooth.prodMk (contMDiff_snd.comp contMDiff_snd))
  exact trineAdaptiveField_adapted.contMDiff_flow_uncurry.comp (contMDiff_fst.neg.prodMk hi)

theorem sharedBinaryInputField_joint_smooth :
    ContMDiff 𝕌 (ModelWithCorners.tangent 𝕀) ∞ (fun p : Z ↦
      (⟨p.2.2, sharedBinaryInputField p.2.1 p.1 p.2.2⟩ : TangentBundle 𝕀 TrineLevel)) := by
  let f (p : Z) := sharedBinaryInputFamily p.2.1 p.1 p.2.2
  let g (p : Z) := (p.1, p.2.1, (sharedBinaryInputFamily p.2.1 p.1).symm p.2.2)
  have hf : ContMDiff 𝕌 𝕀 ∞ f := sharedFamily_joint_forward
  have hg : ContMDiff 𝕌 𝕌 ∞ g :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk sharedFamily_joint_inverse)
  refine ((Manifold.contMDiff_mfderiv_apply_one_zero hf (by simp)).comp hg).congr fun p ↦ ?_
  have hd := (hf (g p)).mdifferentiableAt (by simp)
  refine TotalSpace.ext ((sharedBinaryInputFamily p.2.1 p.1).apply_symm_apply p.2.2).symm (heq_of_eq ?_)
  change sharedBinaryInputField p.2.1 p.1 p.2.2 = mfderiv 𝕌 𝕀 f (g p) (1, 0)
  rw [sharedBinaryInputField, eulerianField_def, curveVelocity_apply, mfderiv_prod_eq_add_apply hd]
  simp only [map_zero, add_zero]
  rfl

/-- One generator-independent smooth equation on the stabilized unary sources. -/
theorem sharedUnaryCollarField_smooth (R : ℝ) :
    ContMDiff 𝕌 (ModelWithCorners.tangent 𝕀) ∞ (fun p : Z ↦
      (⟨p.2.2, sharedBinaryInputField (sharedUnarySourceParameter R p.2.1) p.1 p.2.2⟩ :
        TangentBundle 𝕀 TrineLevel)) := by
  have hs : ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun p : Z ↦ p.2.1) := contMDiff_fst.comp contMDiff_snd
  have hx : ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ p.2.2) := contMDiff_snd.comp contMDiff_snd
  have ha : ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun p : Z ↦ sharedUnarySourceParameter R p.2.1) :=
    (sharedUnarySourceParameter_smooth R).contMDiff.comp hs
  have hf : ContMDiff 𝕌 𝕌 ∞ (fun p : Z ↦ (p.1, sharedUnarySourceParameter R p.2.1, p.2.2)) :=
    contMDiff_fst.prodMk (ha.prodMk hx)
  exact sharedBinaryInputField_joint_smooth.comp hf

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
