module

public import JainFirst.Floer.V4.PairExistence.ChordTailReflection
public import JainFirst.StripEnergyClass
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
import all JainFirst.Floer.V4.PairExistence.ChordTailReflection
import all JainFirst.StripEndsc
import all JainFirst.StripEnergyClass
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-! The affine half-turn transfers the original negative half-strip and its area. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

/-- Reverse both coordinates, interchanging the two boundary edges. -/
def halfStripReflection (z : ℝ × ℝ) : ℝ × ℝ := (0, 1) - z

@[simp] theorem halfStripReflection_apply (s t : ℝ) :
    halfStripReflection (s, t) = (-s, 1 - t) := JainFirst.reverseStrip_apply s t

theorem halfStripReflection_involutive : Involutive halfStripReflection := by
  intro z
  change ((0, 1) : ℝ × ℝ) - ((0, 1) - z) = z
  abel

theorem halfStripReflection_time_mem {t : ℝ} (ht : t ∈ T) : 1 - t ∈ T :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem halfStripReflection_time_mem_interior {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    1 - t ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem halfStripReflection_mapsTo_strip : MapsTo halfStripReflection S S :=
  fun _ hz ↦ JainFirst.reverseStrip_mem.mpr hz

theorem halfStripReflection_preimage_negative (a : ℝ) :
    halfStripReflection ⁻¹' (Iic (-a) ×ˢ T) = Ici a ×ˢ T := by
  change JainFirst.reverseStrip ⁻¹' (Iic (-a) ×ˢ T) = Ici a ×ˢ T
  simpa only [neg_neg] using reverseStrip_preimage_negativeTail (-a)

theorem halfStripReflection_mapsTo_negative (a : ℝ) :
    MapsTo halfStripReflection (Ici a ×ˢ T) (Iic (-a) ×ˢ T) := by
  intro z hz
  change z ∈ halfStripReflection ⁻¹' (Iic (-a) ×ˢ T)
  rwa [halfStripReflection_preimage_negative]

theorem halfStripReflection_contDiff {k : ℕ∞ω} : ContDiff ℝ k halfStripReflection :=
  contDiff_const.sub contDiff_id

theorem halfStripReflection_hasFDerivAt (z : ℝ × ℝ) :
    HasFDerivAt halfStripReflection (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
  JainFirst.reverseStrip_hasFDerivAt z

theorem norm_fderiv_halfStripReflection (z : ℝ × ℝ) :
    ‖fderiv ℝ halfStripReflection z‖ = 1 := by
  rw [(halfStripReflection_hasFDerivAt z).fderiv, norm_neg, ContinuousLinearMap.norm_id]

theorem measurePreserving_halfStripReflection :
    MeasurePreserving halfStripReflection volume volume := measurePreserving_reverseStrip

theorem measurableEmbedding_halfStripReflection : MeasurableEmbedding halfStripReflection :=
  measurableEmbedding_reverseStrip

theorem measurePreserving_halfStripReflection_negative (a : ℝ) :
    MeasurePreserving halfStripReflection (volume.restrict (Ici a ×ˢ T))
      (volume.restrict (Iic (-a) ×ˢ T)) := by
  rw [← halfStripReflection_preimage_negative a]
  exact measurePreserving_halfStripReflection.restrict_preimage_emb
    measurableEmbedding_halfStripReflection _

theorem tendsto_halfStripReflection_atTop :
    Tendsto halfStripReflection (atTop ×ˢ 𝓟 T) (atBot ×ˢ 𝓟 T) := by
  have ht : Tendsto (fun t : ℝ ↦ 1 - t) (𝓟 T) (𝓟 T) :=
    tendsto_principal_principal.mpr fun _ ht ↦ halfStripReflection_time_mem ht
  exact (tendsto_neg_atTop_atBot.prodMap ht).congr (fun ⟨s, t⟩ ↦
    (halfStripReflection_apply s t).symm)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Smoothness of the original closed half-strip transfers to the reflected tail. -/
theorem contMDiffOn_comp_halfStripReflection {k : ℕ∞ω} {u : ℝ × ℝ → M} {a : ℝ}
    (hu : ContMDiffOn P I k u (Iic (-a) ×ˢ T)) :
    ContMDiffOn P I k (u ∘ halfStripReflection) (Ici a ×ˢ T) :=
  hu.comp halfStripReflection_contDiff.contMDiff.contMDiffOn (halfStripReflection_mapsTo_negative a)

theorem tendsto_comp_halfStripReflection {u : ℝ × ℝ → M} {x : M}
    (hu : Tendsto u (atBot ×ˢ 𝓟 T) (𝓝 x)) :
    Tendsto (u ∘ halfStripReflection) (atTop ×ˢ 𝓟 T) (𝓝 x) :=
  hu.comp tendsto_halfStripReflection_atTop

/-- The actual within-strip derivative pulls back by minus the identity. The
half-turn is involutive, so the derivative fallback also transforms exactly. -/
theorem mfderivWithin_comp_halfStripReflection (u : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hz : z ∈ S) :
    (mfderivWithin P I (u ∘ halfStripReflection) S z : (ℝ × ℝ) →L[ℝ] E) =
      -mfderivWithin P I u S (halfStripReflection z) := by
  have hR (w : ℝ × ℝ) : HasMFDerivWithinAt P P halfStripReflection S w
      (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    (hasMFDerivAt_iff_hasFDerivAt.mpr (halfStripReflection_hasFDerivAt w)).hasMFDerivWithinAt
  by_cases hu : MDifferentiableWithinAt P I u S (halfStripReflection z)
  · have huniq := (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one).uniqueMDiffOn z hz
    have hd := (hu.hasMFDerivWithinAt.comp z (hR z) halfStripReflection_mapsTo_strip).mfderivWithin huniq
    rw [hd]
    apply ContinuousLinearMap.ext
    intro w
    let A : (ℝ × ℝ) →L[ℝ] E := mfderivWithin P I u S (halfStripReflection z)
    change A (-w) = -A w
    exact map_neg A w
  · have hv : ¬ MDifferentiableWithinAt P I (u ∘ halfStripReflection) S z := by
      intro hv
      have hv' : MDifferentiableWithinAt P I (u ∘ halfStripReflection) S
          (halfStripReflection (halfStripReflection z)) := by
        rw [halfStripReflection_involutive z]
        exact hv
      have hc := hv'.comp (halfStripReflection z) (hR _).mdifferentiableWithinAt
        halfStripReflection_mapsTo_strip
      have heq : (u ∘ halfStripReflection) ∘ halfStripReflection = u :=
        funext fun w ↦ congrArg u (halfStripReflection_involutive w)
      rw [heq] at hc
      exact hu hc
    rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt hv,
      mfderivWithin_zero_of_not_mdifferentiableWithinAt hu, neg_zero]

/-- At both interior and boundary times the coordinate first jet has exactly
the original operator norm. -/
theorem norm_fderivWithin_comp_halfStripReflection {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : ℝ × ℝ → V) {z : ℝ × ℝ} (hz : z ∈ S) :
    ‖fderivWithin ℝ (f ∘ halfStripReflection) S z‖ =
      ‖fderivWithin ℝ f S (halfStripReflection z)‖ := by
  have hd := mfderivWithin_comp_halfStripReflection (I := 𝓘(ℝ, V)) f hz
  rw [mfderivWithin_eq_fderivWithin, mfderivWithin_eq_fderivWithin] at hd
  have hd' : fderivWithin ℝ (f ∘ halfStripReflection) S z =
      -fderivWithin ℝ f S (halfStripReflection z) := by
    apply ContinuousLinearMap.ext
    intro w
    exact DFunLike.congr_fun hd w
  rw [hd', norm_neg]

variable [IsManifold I ∞ M]

/-- Both axes reverse, so the oriented area density is preserved pointwise
on the closed width. -/
theorem stripAreaDensity_comp_halfStripReflection (form : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) {z : ℝ × ℝ} (hz : z ∈ S) :
    stripSymplecticAreaDensity form (u ∘ halfStripReflection) z =
      stripSymplecticAreaDensity form u (halfStripReflection z) := by
  let p := u (halfStripReflection z)
  let A : (ℝ × ℝ) →L[ℝ] TangentSpace I p := mfderivWithin P I (u ∘ halfStripReflection) S z
  let B : (ℝ × ℝ) →L[ℝ] TangentSpace I p := mfderivWithin P I u S (halfStripReflection z)
  have hD : A = -B := mfderivWithin_comp_halfStripReflection (I := I) u hz
  change form.val p ![A (1, 0), A (0, 1)] = form.val p ![B (1, 0), B (0, 1)]
  rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, hD]
  change form.eval₂ p (-(B (1, 0))) (-(B (0, 1))) = form.eval₂ p (B (1, 0)) (B (0, 1))
  rw [SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right, neg_neg]

/-- Finite area is inherited from the original negative half-strip. -/
theorem integrableOn_stripAreaDensity_comp_halfStripReflection (form : SmoothTwoForm I M)
    {u : ℝ × ℝ → M} {a : ℝ}
    (he : IntegrableOn (stripSymplecticAreaDensity form u) (Iic (-a) ×ˢ T)) :
    IntegrableOn (stripSymplecticAreaDensity form (u ∘ halfStripReflection)) (Ici a ×ˢ T) := by
  have hi : IntegrableOn (stripSymplecticAreaDensity form u ∘ halfStripReflection) (Ici a ×ˢ T) :=
    ((measurePreserving_halfStripReflection_negative a).integrable_comp_emb
      measurableEmbedding_halfStripReflection).2 he
  exact hi.congr_fun (fun z hz ↦
    (stripAreaDensity_comp_halfStripReflection form u (z := z) ⟨mem_univ _, hz.2⟩).symm)
    (measurableSet_Ici.prod measurableSet_Icc)

/-- The reflected and original closed half-strips have the same oriented area. -/
theorem integral_stripAreaDensity_comp_halfStripReflection (form : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) (a : ℝ) :
    (∫ z in Ici a ×ˢ T, stripSymplecticAreaDensity form (u ∘ halfStripReflection) z) =
      ∫ z in Iic (-a) ×ˢ T, stripSymplecticAreaDensity form u z := by
  calc
    _ = ∫ z in Ici a ×ˢ T, (stripSymplecticAreaDensity form u ∘ halfStripReflection) z :=
      setIntegral_congr_fun (measurableSet_Ici.prod measurableSet_Icc) fun z hz ↦
        stripAreaDensity_comp_halfStripReflection form u ⟨mem_univ _, hz.2⟩
    _ = _ := (measurePreserving_halfStripReflection_negative a).integral_comp
      measurableEmbedding_halfStripReflection (stripSymplecticAreaDensity form u)

end JainFirst.Floer.V4
