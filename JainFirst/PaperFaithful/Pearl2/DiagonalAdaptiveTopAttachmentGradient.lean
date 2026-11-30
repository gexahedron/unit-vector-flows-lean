module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentClock
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptivePureUnary
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentClock
import all TauCeti.Geometry.Manifold.Riemannian.Section

/-! The collared transfer is a negative gradient for a varying potential and metrics. -/

public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀

abbrev TopAttachmentMetric :=
  ContMDiffRiemannianMetric 𝕀 ∞ (Fin 3 → ℝ) (fun q : TrineLevel ↦ TangentSpace 𝕀 q)

def topAttachmentReferenceMetric : TopAttachmentMetric :=
  Classical.choose AdaptiveUnary.trineAdaptiveField_exists_metric

private theorem referenceMetric_gradient (q : TrineLevel) :
    letI : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝕀 p) :=
      ⟨topAttachmentReferenceMetric.toRiemannianMetric⟩;
    -Manifold.mgradient 𝕀 trineShearMorseFunction q = trineAdaptiveField q :=
  (Classical.choose_spec AdaptiveUnary.trineAdaptiveField_exists_metric) q

private theorem auxMetric_exists : ∃ g : TopAttachmentMetric,
    letI : RiemannianBundle (fun q : TrineLevel ↦ TangentSpace 𝕀 q) := ⟨g.toRiemannianMetric⟩
    ∀ q, -Manifold.mgradient 𝕀 topAttachmentMorseFunction q = topAttachmentAuxField q :=
  IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq
    topAttachmentMorseFunction_isMorse.contMDiff topAttachmentAuxField_adapted

private def auxMetric : TopAttachmentMetric := Classical.choose auxMetric_exists

private theorem auxMetric_gradient (q : TrineLevel) :
    letI : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝕀 p) := ⟨auxMetric.toRiemannianMetric⟩;
    -Manifold.mgradient 𝕀 topAttachmentMorseFunction q = topAttachmentAuxField q :=
  (Classical.choose_spec auxMetric_exists) q

private def blend (t : ℝ) : ℝ :=
  Real.smoothTransition (15 * t - 5) * Real.smoothTransition (10 - 15 * t)

private theorem blend_nonneg (t : ℝ) : 0 ≤ blend t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem blend_le_one (t : ℝ) : blend t ≤ 1 := by
  unfold blend
  calc
    _ ≤ Real.smoothTransition (15 * t - 5) * 1 :=
      mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    _ ≤ 1 := by rw [mul_one]; exact Real.smoothTransition.le_one _

private theorem blend_left {t : ℝ} (h : t ≤ 1 / 3) : blend t = 0 := by
  rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem blend_right {t : ℝ} (h : 2 / 3 ≤ t) : blend t = 0 := by
  rw [blend, Real.smoothTransition.zero_of_nonpos (show 10 - 15 * t ≤ 0 by linarith), mul_zero]

private theorem blend_middle {t : ℝ} (h : 2 / 5 ≤ t) (h' : t ≤ 3 / 5) : blend t = 1 := by
  rw [blend, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

section MetricInterpolation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private def mixedMetric (g h : ContMDiffRiemannianMetric I ∞ F V) (s : ℝ)
    (h₀ : 0 ≤ s) (h₁ : s ≤ 1) : ContMDiffRiemannianMetric I ∞ F V :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    ((1 - s) • g.toBilinearSection + s • h.toBilinearSection)
    (Manifold.convex_positiveDefiniteBilinearSections g.toBilinearSection_mem
      h.toBilinearSection_mem (sub_nonneg.2 h₁) h₀ (sub_add_cancel 1 s))

private theorem mixedMetric_zero (g h : ContMDiffRiemannianMetric I ∞ F V)
    (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (hs : s = 0) : mixedMetric g h s h₀ h₁ = g := by
  subst s
  apply ContMDiffRiemannianMetric.ext
  intro x v w
  rw [mixedMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  change (((1 - (0 : ℝ)) • g.inner x + (0 : ℝ) • h.inner x) v w) = g.inner x v w
  simp

private theorem mixedMetric_one (g h : ContMDiffRiemannianMetric I ∞ F V)
    (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (hs : s = 1) : mixedMetric g h s h₀ h₁ = h := by
  subst s
  apply ContMDiffRiemannianMetric.ext
  intro x v w
  rw [mixedMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  change (((1 - (1 : ℝ)) • g.inner x + (1 : ℝ) • h.inner x) v w) = h.inner x v w
  simp

end MetricInterpolation

/-- The metrics interpolate where both terms of the gradient field vanish. -/
def topAttachmentMetric (t : ℝ) : TopAttachmentMetric :=
  mixedMetric topAttachmentReferenceMetric auxMetric (blend t) (blend_nonneg t) (blend_le_one t)

private theorem attachmentMetric_main {t : ℝ} (h : blend t = 0) :
    topAttachmentMetric t = topAttachmentReferenceMetric :=
  mixedMetric_zero _ _ _ _ _ h

private theorem attachmentMetric_aux {t : ℝ} (h : blend t = 1) :
    topAttachmentMetric t = auxMetric :=
  mixedMetric_one _ _ _ _ _ h

def topAttachmentPotential (t : ℝ) : TrineLevel → ℝ :=
  (1 - window t) • trineShearMorseFunction + deriv attachmentClock t • topAttachmentMorseFunction

theorem topAttachmentPotential_smooth :
    ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ topAttachmentPotential a.1 a.2) := by
  have hmain : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ trineShearMorseFunction a.2) :=
    trineShearMorseFunction_isMorse.contMDiff.comp contMDiff_snd
  have haux : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ topAttachmentMorseFunction a.2) :=
    topAttachmentMorseFunction_isMorse.contMDiff.comp contMDiff_snd
  have hw : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ window a.1) :=
    window_smooth.contMDiff.comp contMDiff_fst
  have hd : ContDiff ℝ ∞ (deriv attachmentClock) :=
    (show ContDiff ℝ (∞ + 1) attachmentClock by simpa using attachmentClock_smooth).deriv'
  have hc : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ deriv attachmentClock a.1) :=
    hd.contMDiff.comp contMDiff_fst
  exact ((contMDiff_const.sub hw).mul hmain).add (hc.mul haux)

theorem topAttachmentMetric_collars (t : ℝ) (h : t ≤ 0 ∨ 1 ≤ t) :
    topAttachmentMetric t = topAttachmentReferenceMetric := by
  rcases h with h | h
  · exact attachmentMetric_main (blend_left (by linarith))
  · exact attachmentMetric_main (blend_right (by linarith))

theorem topAttachmentPotential_collars (t : ℝ) (h : t ≤ 0 ∨ 1 ≤ t) :
    topAttachmentPotential t = trineShearMorseFunction := by
  have hh : window t = 0 ∧ deriv attachmentClock t = 0 := by
    rcases h with h | h
    · exact ⟨by rw [window, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul],
        dclock_left (by linarith)⟩
    · exact ⟨by rw [window, Real.smoothTransition.zero_of_nonpos
          (show 3 * (1 - t) ≤ 0 by linarith), mul_zero], dclock_right (by linarith)⟩
  simp [topAttachmentPotential, hh.1, hh.2]

/-- The checked complete attachment field is the negative gradient of
the actual varying potential and metric at every finite time. -/
theorem topAttachmentField_eq_neg_gradient (t : ℝ) (q : TrineLevel) :
    letI : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝕀 p) :=
      ⟨(topAttachmentMetric t).toRiemannianMetric⟩;
    -Manifold.mgradient 𝕀 (topAttachmentPotential t) q = topAttachmentField t q := by
  have hmain (h : blend t = 0) (hr : deriv attachmentClock t = 0) :
      letI : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝕀 p) :=
        ⟨(topAttachmentMetric t).toRiemannianMetric⟩;
      -Manifold.mgradient 𝕀 (topAttachmentPotential t) q = topAttachmentField t q := by
    rw [attachmentMetric_main h]
    simp only [topAttachmentPotential, topAttachmentField, hr, zero_smul, add_zero,
      Manifold.mgradient_smul, Pi.smul_apply, ← smul_neg, referenceMetric_gradient]
  by_cases hlo : t ≤ 1 / 3
  · exact hmain (blend_left hlo) (dclock_left (by linarith))
  by_cases hhi : 2 / 3 ≤ t
  · exact hmain (blend_right hhi) (dclock_right (by linarith))
  have hwin := window_middle (le_of_not_ge hlo) (le_of_not_ge hhi)
  have hzero (hr : deriv attachmentClock t = 0) :
      letI : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝕀 p) :=
        ⟨(topAttachmentMetric t).toRiemannianMetric⟩;
      -Manifold.mgradient 𝕀 (topAttachmentPotential t) q = topAttachmentField t q := by
    let : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝕀 p) :=
      ⟨(topAttachmentMetric t).toRiemannianMetric⟩
    change -Manifold.mgradient 𝕀 (topAttachmentPotential t) q = _
    simp only [topAttachmentPotential, topAttachmentField, hwin, hr, sub_self, zero_smul, zero_add]
    change -Manifold.mgradient 𝕀 (fun _ : TrineLevel ↦ 0) q = 0
    rw [Manifold.mgradient_const, Pi.zero_apply, neg_zero]
  by_cases hlo' : t < 2 / 5
  · exact hzero (dclock_left hlo')
  by_cases hhi' : 3 / 5 < t
  · exact hzero (dclock_right hhi')
  rw [attachmentMetric_aux (blend_middle (le_of_not_gt hlo') (le_of_not_gt hhi'))]
  simp only [topAttachmentPotential, topAttachmentField, hwin, sub_self, zero_smul, zero_add,
    Manifold.mgradient_smul, Pi.smul_apply, ← smul_neg, auxMetric_gradient]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
