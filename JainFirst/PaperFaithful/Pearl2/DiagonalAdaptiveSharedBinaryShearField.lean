module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryRoots
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryRoots
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayField
import all TauCeti.Geometry.Manifold.Instances.Projectivization
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! The ordered input equations use smooth projective shears on compact time intervals. -/

public noncomputable section

open Bundle Filter Function Projectivization Set TauCeti
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "𝕍" => 𝓘(ℝ, Fin 4 → ℝ)
local notation "𝕎" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕍
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "e" => trineShearCoordinates

private theorem contMDiff_shearVector :
    ContMDiff 𝕎 𝕍 ∞ (fun p : ℝ × (Fin 4 → ℝ) ↦ sharedBinaryShearLinear p.1 p.2) := by
  have ht : ContMDiff 𝕎 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × (Fin 4 → ℝ) ↦ p.1) := contMDiff_fst
  have hv (j : Fin 4) : ContMDiff 𝕎 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × (Fin 4 → ℝ) ↦ p.2 j) :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) j).contMDiff.comp contMDiff_snd
  have h₂ : ContMDiff 𝕎 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ × (Fin 4 → ℝ) ↦ (2 : ℝ)) := contMDiff_const
  have h₃ : ContMDiff 𝕎 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ × (Fin 4 → ℝ) ↦ (3 : ℝ)) := contMDiff_const
  apply contMDiff_pi_module_iff.2
  intro j
  fin_cases j
  · exact (((hv 0).add (ht.mul (hv 1))).add ((ht.pow 2).mul (hv 2))).add ((ht.pow 3).mul (hv 3))
  · exact ((hv 1).add ((h₂.mul ht).mul (hv 2))).add ((h₃.mul (ht.pow 2)).mul (hv 3))
  · exact (hv 2).add ((h₃.mul ht).mul (hv 3))
  · exact hv 3

private theorem projectiveShear_smooth :
    ContMDiff 𝕋 𝕀 ∞
      (fun p : ℝ × ProjectiveTrine ↦ mapDiffeomorph (sharedBinaryShearLinear p.1) ∞ p.2) := by
  intro p
  obtain ⟨j, hj⟩ := exists_mem_affineOpen p.2
  let lift (q : ProjectiveTrine) : Fin 4 → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) j 1 (affineChart j q)
  let F (q : ℝ × ProjectiveTrine) : Fin 4 → ℝ := sharedBinaryShearLinear q.1 (lift q.2)
  have hpre : ContMDiffAt 𝕀 𝕍 ∞ lift p.2 :=
    (contMDiffOn_insertNth_affineChart j ∞).contMDiffAt ((isOpen_affineOpen j).mem_nhds hj)
  have hL : ContMDiffAt 𝕋 𝕍 ∞ (fun q : ℝ × ProjectiveTrine ↦ lift q.2) p :=
    hpre.comp p contMDiffAt_snd
  have hA : ContMDiffAt 𝕋 𝕎 ∞
      (fun q : ℝ × ProjectiveTrine ↦ (q.1, lift q.2)) p := contMDiffAt_fst.prodMk hL
  have hF : ContMDiffAt 𝕋 𝕍 ∞ F p := contMDiff_shearVector.contMDiffAt.comp p hA
  apply contMDiffAt_of_eventually_eq_mk hF
  have hv (q : ProjectiveTrine) : lift q ≠ 0 := Fin.insertNth_one_ne_zero _ _
  filter_upwards [(continuous_snd.continuousAt (x := p)).tendsto.eventually
    ((isOpen_affineOpen j).mem_nhds hj)] with q hq
  change q.2 ∈ affineOpen j at hq
  refine ⟨(map_ne_zero_iff (sharedBinaryShearLinear q.1) (LinearEquiv.injective _)).2 (hv q.2), ?_⟩
  have he : (affineChart j).symm (affineChart j q.2) = q.2 :=
    (affineChart j).left_inv (by rw [affineChart_source]; exact hq)
  calc
    mapDiffeomorph (sharedBinaryShearLinear q.1) ∞ q.2 =
        mapDiffeomorph (sharedBinaryShearLinear q.1) ∞ ((affineChart j).symm (affineChart j q.2)) :=
      congrArg _ he.symm
    _ = _ := by
      rw [affineChart_symm_apply, coe_mapDiffeomorph, map_mk]
      rfl

/-- The same ordered perturbation is smooth at every trine point. -/
theorem sharedBinaryMove_smooth :
    ContMDiff 𝕋 𝕀 ∞ (fun p : ℝ × TrineLevel ↦ sharedBinaryMove p.1 p.2) :=
  (e).symm.contMDiff.comp (projectiveShear_smooth.comp
    (contMDiff_fst.prodMk ((e).contMDiff.comp contMDiff_snd)))

theorem sharedBinaryMove_inverse_smooth :
    ContMDiff 𝕋 𝕀 ∞ (fun p : ℝ × TrineLevel ↦ (sharedBinaryMove p.1).symm p.2) := by
  refine (sharedBinaryMove_smooth.comp (contMDiff_fst.neg.prodMk contMDiff_snd)).congr ?_
  exact fun p ↦ sharedBinaryMove_inverse p.1 p.2

def sharedBinaryInputFamily (a t : ℝ) : TrineLevel ≃ TrineLevel :=
  ((Φ).toHomeomorph t).toEquiv.trans (sharedBinaryMove (a * topCommonTimeCut t)).toEquiv

theorem sharedBinaryInputFamily_zero (a : ℝ) :
    sharedBinaryInputFamily a 0 = (sharedBinaryMove a).toEquiv := by
  apply Equiv.ext
  intro q
  change sharedBinaryMove (a * topCommonTimeCut 0) (Φ 0 q) = _
  rw [topCommonTimeCut_at_zero, mul_one, Flow.map_zero_apply]
  rfl

private theorem binaryInput_forward_smooth (a : ℝ) :
    ContMDiff 𝕋 𝕀 ∞ (fun p : ℝ × TrineLevel ↦ sharedBinaryInputFamily a p.1 p.2) := by
  have hc : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × TrineLevel ↦ a * topCommonTimeCut p.1) :=
    (contDiff_const.mul topCommonTimeCut_smooth).contMDiff.comp contMDiff_fst
  let g (p : ℝ × TrineLevel) := (a * topCommonTimeCut p.1, Φ p.1 p.2)
  have hg : ContMDiff 𝕋 𝕋 ∞ g := hc.prodMk trineAdaptiveField_adapted.contMDiff_flow_uncurry
  change ContMDiff 𝕋 𝕀 ∞ ((fun p : ℝ × TrineLevel ↦ sharedBinaryMove p.1 p.2) ∘ g)
  exact sharedBinaryMove_smooth.comp hg

private theorem binaryInput_inverse_smooth (a : ℝ) :
    ContMDiff 𝕋 𝕀 ∞ (fun p : ℝ × TrineLevel ↦ (sharedBinaryInputFamily a p.1).symm p.2) := by
  have hc : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × TrineLevel ↦ a * topCommonTimeCut p.1) :=
    (contDiff_const.mul topCommonTimeCut_smooth).contMDiff.comp contMDiff_fst
  let h (p : ℝ × TrineLevel) := (a * topCommonTimeCut p.1, p.2)
  have hh : ContMDiff 𝕋 𝕋 ∞ h := hc.prodMk contMDiff_snd
  let g (p : ℝ × TrineLevel) := (-p.1, (sharedBinaryMove (h p).1).symm (h p).2)
  have hg : ContMDiff 𝕋 𝕋 ∞ g :=
    contMDiff_fst.neg.prodMk (sharedBinaryMove_inverse_smooth.comp hh)
  change ContMDiff 𝕋 𝕀 ∞ ((fun p : ℝ × TrineLevel ↦ Φ p.1 p.2) ∘ g)
  exact trineAdaptiveField_adapted.contMDiff_flow_uncurry.comp hg

private theorem binaryInput_curve_differentiable (a : ℝ) (q : TrineLevel) :
    MDifferentiable 𝓘(ℝ, ℝ) 𝕀 (fun t ↦ sharedBinaryInputFamily a t q) :=
  ((binaryInput_forward_smooth a).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)

/-- The actual time-dependent binary input equation, with no critical-label argument. -/
def sharedBinaryInputField (a : ℝ) : ℝ → (q : TrineLevel) → TangentSpace 𝕀 q :=
  eulerianField 𝕀 (sharedBinaryInputFamily a)

theorem sharedBinaryInputField_smooth (a : ℝ) :
    ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun p : ℝ × TrineLevel ↦
      (⟨p.2, sharedBinaryInputField a p.1 p.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
  contMDiff_eulerianField (by simp) (binaryInput_forward_smooth a) (binaryInput_inverse_smooth a)

theorem sharedBinaryInputField_complete (a : ℝ) :
    IsCompleteVectorField (timeDependentSuspensionField (sharedBinaryInputField a)) :=
  isCompleteVectorField_timeDependentSuspensionField_eulerianField (binaryInput_curve_differentiable a)

theorem sharedBinaryInputCurve_solves (a t : ℝ) (q : TrineLevel) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝕀 (fun u ↦ sharedBinaryInputFamily a u q) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sharedBinaryInputField a t (sharedBinaryInputFamily a t q))) :=
  hasMFDerivAt_eulerianField (binaryInput_curve_differentiable a q t)

theorem sharedBinaryInputFamily_far (a : ℝ) {t : ℝ} (ht : 1 ≤ t) (q : TrineLevel) :
    sharedBinaryInputFamily a t q = Φ t q := by
  change sharedBinaryMove (a * topCommonTimeCut t) (Φ t q) = _
  rw [topCommonTimeCut_far_right (by linarith only [ht]), mul_zero, sharedBinaryMove_zero]

theorem sharedBinaryInputField_far (a : ℝ) {t : ℝ} (ht : 1 ≤ t) (q : TrineLevel) :
    sharedBinaryInputField a t q = trineAdaptiveField q := by
  obtain ⟨x, rfl⟩ := (sharedBinaryInputFamily a t).surjective q
  have he : (fun u ↦ sharedBinaryInputFamily a u x) =ᶠ[𝓝 t] fun u ↦ Φ u x := by
    filter_upwards [lt_mem_nhds (show (1 : ℝ) / 2 < t by linarith only [ht])] with u hu
    change sharedBinaryMove (a * topCommonTimeCut u) (Φ u x) = _
    rw [topCommonTimeCut_far_right hu.le, mul_zero, sharedBinaryMove_zero]
  rw [sharedBinaryInputField, eulerianField_apply_apply, Manifold.curveVelocity_apply,
    he.mfderiv_eq, (trineAdaptiveField_adapted.isMIntegralCurve_flow x t).mfderiv]
  change (1 : ℝ) • trineAdaptiveField (Φ t x) = trineAdaptiveField (sharedBinaryInputFamily a t x)
  rw [he.eq_of_nhds, one_smul]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
