module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryFamilySmooth
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
import all TauCeti.Geometry.Manifold.Flow.Eulerian

/-! The same initial shear and terminal Morse flow can be realized
by a jointly smooth nonautonomous field with the two required pure tails. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3950000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "𝕌" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕋
local notation "Z" => ℝ × (ℝ × TrineLevel)
local notation "Φ" => trineAdaptiveField_adapted.flow

private def pureTailTimeCut (t : ℝ) : ℝ := Real.smoothTransition (3 / 2 - 2 * t)

private theorem pureTailTimeCut_smooth : ContDiff ℝ ∞ pureTailTimeCut := by
  unfold pureTailTimeCut
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem pureTailTimeCut_left {t : ℝ} (ht : t ≤ 1 / 4) : pureTailTimeCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [ht])

private theorem pureTailTimeCut_right {t : ℝ} (ht : 3 / 4 ≤ t) : pureTailTimeCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [ht])

/-- The trine flow follows the already applied shear on the left tail,
and follows the original reference point on the right tail. -/
def sharedPureTailFamily (a t : ℝ) : TrineLevel ≃ TrineLevel :=
  (sharedBinaryMove (a * pureTailTimeCut t)).toEquiv.trans ((Φ).toHomeomorph t).toEquiv

theorem sharedPureTailFamily_left (a : ℝ) {t : ℝ} (ht : t ≤ 1 / 4) (q : TrineLevel) :
    sharedPureTailFamily a t q = Φ t (sharedBinaryMove a q) := by
  change Φ t (sharedBinaryMove (a * pureTailTimeCut t) q) = _
  rw [pureTailTimeCut_left ht, mul_one]

theorem sharedPureTailFamily_right (a : ℝ) {t : ℝ} (ht : 3 / 4 ≤ t) (q : TrineLevel) :
    sharedPureTailFamily a t q = Φ t q := by
  change Φ t (sharedBinaryMove (a * pureTailTimeCut t) q) = _
  rw [pureTailTimeCut_right ht, mul_zero, sharedBinaryMove_zero]

theorem sharedPureTailFamily_start (a : ℝ) (q : TrineLevel) :
    sharedPureTailFamily a 0 q = sharedBinaryMove a q := by
  rw [sharedPureTailFamily_left a (t := 0) (by norm_num), Flow.map_zero_apply]

theorem sharedPureTailFamily_zero_parameter (t : ℝ) (q : TrineLevel) :
    sharedPureTailFamily 0 t q = Φ t q := by
  change Φ t (sharedBinaryMove (0 * pureTailTimeCut t) q) = _
  rw [zero_mul, sharedBinaryMove_zero]

private theorem pureTailJointCut_smooth :
    ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun p : Z ↦ p.2.1 * pureTailTimeCut p.1) :=
  (contMDiff_fst.comp contMDiff_snd).mul (pureTailTimeCut_smooth.contMDiff.comp contMDiff_fst)

private theorem pureTailFamily_joint_forward :
    ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ sharedPureTailFamily p.2.1 p.1 p.2.2) := by
  have hx : ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ p.2.2) :=
    contMDiff_snd.comp (contMDiff_snd : ContMDiff 𝕌 𝕋 ∞ (Prod.snd : Z → ℝ × TrineLevel))
  have hg := sharedBinaryMove_smooth.comp (pureTailJointCut_smooth.prodMk hx)
  exact trineAdaptiveField_adapted.contMDiff_flow_uncurry.comp (contMDiff_fst.prodMk hg)

private theorem pureTailFamily_joint_inverse :
    ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ (sharedPureTailFamily p.2.1 p.1).symm p.2.2) := by
  have hx : ContMDiff 𝕌 𝕀 ∞ (fun p : Z ↦ p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hn : ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun p : Z ↦ -p.1) := contMDiff_fst.neg
  let g (p : Z) : TrineLevel := Φ (-p.1) p.2.2
  have hg : ContMDiff 𝕌 𝕀 ∞ g := trineAdaptiveField_adapted.contMDiff_flow_uncurry.comp (hn.prodMk hx)
  let F (p : ℝ × TrineLevel) := (sharedBinaryMove p.1).symm p.2
  let G (p : Z) : ℝ × TrineLevel := (p.2.1 * pureTailTimeCut p.1, g p)
  have hF : ContMDiff 𝕋 𝕀 ∞ F := sharedBinaryMove_inverse_smooth
  have hG : ContMDiff 𝕌 𝕋 ∞ G := pureTailJointCut_smooth.prodMk hg
  change ContMDiff 𝕌 𝕀 ∞ (F ∘ G)
  exact hF.comp hG

private theorem pureTailFamily_curve_differentiable (a : ℝ) (q : TrineLevel) :
    MDifferentiable 𝓘(ℝ, ℝ) 𝕀 (fun t ↦ sharedPureTailFamily a t q) :=
  (pureTailFamily_joint_forward.comp
    (contMDiff_id.prodMk (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝕋 ∞ (fun _ : ℝ ↦ (a, q))))).mdifferentiable
      (by simp)

def sharedPureTailField (a : ℝ) : ℝ → (q : TrineLevel) → TangentSpace 𝕀 q :=
  eulerianField 𝕀 (sharedPureTailFamily a)

theorem sharedPureTailField_joint_smooth :
    ContMDiff 𝕌 (ModelWithCorners.tangent 𝕀) ∞ (fun p : Z ↦
      (⟨p.2.2, sharedPureTailField p.2.1 p.1 p.2.2⟩ : TangentBundle 𝕀 TrineLevel)) := by
  let f (p : Z) := sharedPureTailFamily p.2.1 p.1 p.2.2
  let g (p : Z) := (p.1, p.2.1, (sharedPureTailFamily p.2.1 p.1).symm p.2.2)
  have hf : ContMDiff 𝕌 𝕀 ∞ f := pureTailFamily_joint_forward
  have hg : ContMDiff 𝕌 𝕌 ∞ g :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk pureTailFamily_joint_inverse)
  refine ((Manifold.contMDiff_mfderiv_apply_one_zero hf (by simp)).comp hg).congr fun p ↦ ?_
  have hd := (hf (g p)).mdifferentiableAt (by simp)
  refine TotalSpace.ext ((sharedPureTailFamily p.2.1 p.1).apply_symm_apply p.2.2).symm (heq_of_eq ?_)
  change sharedPureTailField p.2.1 p.1 p.2.2 = mfderiv 𝕌 𝕀 f (g p) (1, 0)
  rw [sharedPureTailField, eulerianField_def, Manifold.curveVelocity_apply, mfderiv_prod_eq_add_apply hd]
  simp only [map_zero, add_zero]
  rfl

theorem sharedPureTailField_complete (a : ℝ) :
    IsCompleteVectorField (timeDependentSuspensionField (sharedPureTailField a)) :=
  isCompleteVectorField_timeDependentSuspensionField_eulerianField (pureTailFamily_curve_differentiable a)

theorem sharedPureTailCurve_solves (a t : ℝ) (q : TrineLevel) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝕀 (fun u ↦ sharedPureTailFamily a u q) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sharedPureTailField a t (sharedPureTailFamily a t q))) :=
  hasMFDerivAt_eulerianField (pureTailFamily_curve_differentiable a q t)

private theorem pureTailField_of_eventual (a t : ℝ) (x y : TrineLevel)
    (h : (fun u ↦ sharedPureTailFamily a u x) =ᶠ[𝓝 t] fun u ↦ Φ u y) :
    sharedPureTailField a t (sharedPureTailFamily a t x) =
      trineAdaptiveField (sharedPureTailFamily a t x) := by
  rw [sharedPureTailField, eulerianField_apply_apply, Manifold.curveVelocity_apply,
    h.mfderiv_eq, (trineAdaptiveField_adapted.isMIntegralCurve_flow y t).mfderiv]
  change (1 : ℝ) • trineAdaptiveField (Φ t y) = trineAdaptiveField (sharedPureTailFamily a t x)
  rw [h.eq_of_nhds, one_smul]

/-- These are the pointwise two pure-tail equations of the actual
source-dependent field, including at the common clock origin. -/
theorem sharedPureTailField_pure (a t : ℝ) (q : TrineLevel) (ht : t ≤ 0 ∨ 1 ≤ t) :
    sharedPureTailField a t q = trineAdaptiveField q := by
  obtain ⟨x, rfl⟩ := (sharedPureTailFamily a t).surjective q
  rcases ht with ht | ht
  · apply pureTailField_of_eventual a t x (sharedBinaryMove a x)
    filter_upwards [Iio_mem_nhds (show t < (1 : ℝ) / 4 by linarith only [ht])] with u hu
    exact sharedPureTailFamily_left a hu.le x
  · apply pureTailField_of_eventual a t x x
    filter_upwards [lt_mem_nhds (show (3 : ℝ) / 4 < t by linarith only [ht])] with u hu
    exact sharedPureTailFamily_right a hu.le x

theorem sharedPureTailField_zero_parameter (t : ℝ) (q : TrineLevel) :
    sharedPureTailField 0 t q = trineAdaptiveField q := by
  obtain ⟨x, rfl⟩ := (sharedPureTailFamily 0 t).surjective q
  exact pureTailField_of_eventual 0 t x x (Eventually.of_forall fun u ↦ sharedPureTailFamily_zero_parameter u x)

/-- The literal starting evaluation and terminal critical condition use
the same stable incidence as the earlier fixed shear equation. -/
theorem sharedPureTailFamily_stable (a : ℝ) (q p : TrineLevel) :
    Tendsto (fun t ↦ sharedPureTailFamily a t ((sharedBinaryMove a).symm q)) atTop (𝓝 p) ↔
      (sharedBinaryMove a).symm q ∈ (Φ).stableSet p := by
  rw [Flow.mem_stableSet]
  apply tendsto_congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact sharedPureTailFamily_right a (by linarith only [ht]) _

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
