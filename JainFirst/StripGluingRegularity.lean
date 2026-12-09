module

public import JainFirst.StripGluingWeakEquation
public import JainFirst.StripComplexRealization
public import JainFirst.BoundaryBootstrap
public import JainFirst.CompactnessG3bBootstrap
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.Prod
import Mathlib.LinearAlgebra.Complex.Determinant
import all JainFirst.StripGluingWeakEquation
import all JainFirst.StripComplexRealization
import all TauCeti.Analysis.Complex.CauchyRiemann.Weak.Invariance

/-!
# Elliptic regularity for completed strip corrections

The weak equation of a completed correction is transported through UREG3's actual
real/complex strip coordinates. The existing nonlinear elliptic bootstrap then applies,
including the lower Lagrangian edge when the coefficient is adapted to its reflection.
Neither a classical correction jet nor smoothness of weak zeros is an input.

Smooth coordinate coefficients, a smooth base extension, ellipticity, and boundary
adaptation are explicit assumptions. Constructing these charts on geometric strips is
separate from this regularity theorem.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace
open TauCeti.StripSobolev
open scoped ENNReal Topology ContDiff

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The closed unit strip in complex source coordinates. -/
def closedComplexStrip : Set ℂ := {z | z.im ∈ Icc 0 1}

private theorem interior_closedComplexStrip :
    interior closedComplexStrip = (UREG.openComplexStrip : Set ℂ) := by
  have hs : closedComplexStrip = Complex.equivRealProdCLM ⁻¹'
      (univ ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    simp only [closedComplexStrip, mem_ofPred_eq, mem_preimage, mem_prod,
      equivRealProdCLM_apply, mem_univ, true_and]
  have hint : equivRealProdCLM ⁻¹' interior (univ ×ˢ Icc (0 : ℝ) 1) =
      interior (equivRealProdCLM ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1)) := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using
      equivRealProdCLM.toHomeomorph.preimage_interior (univ ×ˢ Icc (0 : ℝ) 1)
  rw [hs, ← hint, interior_prod_eq, interior_univ, interior_Icc]
  ext z
  simp only [mem_preimage, mem_prod, equivRealProdCLM_apply, mem_univ, true_and,
    UREG.openComplexStrip, Opens.coe_mk, mem_ofPred_eq]

private theorem measurePreserving_closedStripCoordinates :
    MeasurePreserving Complex.equivRealProdCLM
      (volume.restrict closedComplexStrip) stripMeasure := by
  have h := Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (MeasurableSet.univ.prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
  have he : (Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) = equivRealProdCLM := by
    funext z
    simp only [measurableEquivRealProd_apply, equivRealProdCLM_apply]
  rw [he] at h
  have hs : equivRealProdCLM ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) = closedComplexStrip := by
    ext z
    simp only [closedComplexStrip, mem_ofPred_eq, mem_preimage, mem_prod,
      equivRealProdCLM_apply, mem_univ, true_and]
  rwa [hs] at h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {F₀ F₁ : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A completed correction satisfying the real weak equation is a continuous weak
Cauchy--Riemann solution on the closed complex strip, with local derivative control
reaching both boundary lines. -/
theorem isWeakCauchyRiemannOn_stripCorrection
    (hp : 2 < p) (hpt : p ≠ ⊤) {A : ℝ × ℝ → V → V →L[ℝ] V}
    {G : ℝ × ℝ → V → V} {w : ℝ × ℝ → V} (hw : ContDiff ℝ 1 w)
    (x : Sobolev.W1p F₀ F₁ p)
    (heq : ∀ᵐ z ∂stripMeasure, stripWeakDerivative w x z (1, 0) +
      A z (w z + planeRepresentativeL F₀ F₁ p x z) (stripWeakDerivative w x z (0, 1)) +
      G z (w z + planeRepresentativeL F₀ F₁ p x z) = 0) :
    IsWeakCauchyRiemannOn p closedComplexStrip (fun z ↦ A (equivRealProdCLM z))
      (fun z y ↦ -G (equivRealProdCLM z) y)
      (fun z ↦ w (equivRealProdCLM z) +
        planeRepresentativeL F₀ F₁ p x (equivRealProdCLM z)) := by
  let e := Complex.equivRealProdCLM
  let u := fun q ↦ w q + planeRepresentativeL F₀ F₁ p x q
  let D := fun z : ℂ ↦ (stripWeakDerivative w x (e z)).comp e.toContinuousLinearMap
  have hu : Continuous u := hw.continuous.add (planeRepresentativeL F₀ F₁ p x).continuous
  have hweak := (hasWeakFDerivOn_stripCorrection hp hpt hw.contDiffOn x).comp_continuousLinearEquiv
    (U := Opens.interior closedComplexStrip) e
      (show MeasurePreserving e volume volume from Complex.volume_preserving_equiv_real_prod)
      (fun z hz ↦ by
        change e z ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1
        rw [Opens.coe_interior, interior_closedComplexStrip] at hz
        exact ⟨mem_univ _, by simpa only [e, equivRealProdCLM_apply,
          UREG.openComplexStrip, Opens.coe_mk, mem_ofPred_eq] using hz⟩)
  have hd : Continuous (fun z : ℂ ↦ (fderiv ℝ w (e z)).comp e.toContinuousLinearMap) :=
    ((hw.continuous_fderiv (by norm_num)).comp e.continuous).clm_comp continuous_const
  have hjet : MemLp (fun z : ℂ ↦ x.1 (e z)) p (volume.restrict closedComplexStrip) :=
    (Lp.memLp x.1).comp_measurePreserving measurePreserving_closedStripCoordinates
  have hgrad : MemLp
      (fun z : ℂ ↦ (Sobolev.jetDerivativeL (x.1 (e z))).comp e.toContinuousLinearMap)
      p (volume.restrict closedComplexStrip) :=
    (hjet.continuousLinearMap_comp Sobolev.jetDerivativeL).continuousLinearMap_comp
      ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) V).flip e.toContinuousLinearMap)
  have hDp : MemLpLoc p closedComplexStrip D := by
    convert hd.continuousOn.memLpLoc.add hgrad.memLpLoc using 1
    funext z
    simp only [D, stripWeakDerivative, ContinuousLinearMap.add_comp, Pi.add_apply]
  refine isWeakCauchyRiemannOn_iff.2
    ⟨(hu.comp e.continuous).continuousOn, (hu.comp e.continuous).continuousOn.memLpLoc,
      D, hweak, hDp, ?_⟩
  have heq' := measurePreserving_closedStripCoordinates.quasiMeasurePreserving.ae_eq_comp heq
  have heq'' := ae_restrict_of_ae_restrict_of_subset interior_subset heq'
  filter_upwards [heq''] with z hz
  change (stripWeakDerivative w x (e z)).comp e.toContinuousLinearMap 1 +
    A (e z) (u (e z)) ((stripWeakDerivative w x (e z)).comp e.toContinuousLinearMap I) = _
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e, equivRealProdCLM_apply, one_re, one_im, I_re, I_im]
  exact eq_neg_iff_add_eq_zero.mpr hz

/-- A completed correction is smooth in the interior for smooth elliptic coefficients.
The weak equation, rather than a classical representative, is the only equation input. -/
theorem contDiffOn_openStrip_of_weakEquation
    (hp : 2 < p) (hpt : p ≠ ⊤) {A : ℝ × ℝ → V → V →L[ℝ] V}
    {G : ℝ × ℝ → V → V} {w : ℝ × ℝ → V} (hw : ContDiff ℝ ∞ w)
    (hA : ContDiff ℝ ∞ (uncurry A)) (hG : ContDiff ℝ ∞ (uncurry G))
    (x : Sobolev.W1p F₀ F₁ p)
    (hA2 : ∀ z ∈ closedComplexStrip,
      let q := equivRealProdCLM z
      let y := w q + planeRepresentativeL F₀ F₁ p x q
      A q y * A q y = -1)
    (heq : ∀ᵐ z ∂stripMeasure, stripWeakDerivative w x z (1, 0) +
      A z (w z + planeRepresentativeL F₀ F₁ p x z) (stripWeakDerivative w x z (0, 1)) +
      G z (w z + planeRepresentativeL F₀ F₁ p x z) = 0) :
    ContDiffOn ℝ ∞ (fun z ↦ w (equivRealProdCLM z) +
      planeRepresentativeL F₀ F₁ p x (equivRealProdCLM z)) UREG.openComplexStrip := by
  have hweak := isWeakCauchyRiemannOn_stripCorrection hp hpt (hw.of_le (by simp)) x heq
  have hsub : (UREG.openComplexStrip : Set ℂ) ⊆ closedComplexStrip :=
    fun _ hz ↦ Ioo_subset_Icc_self (by
      simpa only [UREG.openComplexStrip, Opens.coe_mk, mem_ofPred_eq] using hz)
  refine contDiffOn_of_isWeakCauchyRiemannOn (Ω := UREG.openComplexStrip)
    (W := univ) hp isOpen_univ ?_ ?_ (fun _ _ ↦ mem_univ _) ?_ (hweak.mono hsub)
  · exact (hA.comp ((equivRealProdCLM.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)).contDiffOn
  · exact (hG.comp ((equivRealProdCLM.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)).neg.contDiffOn
  · exact ae_restrict_of_forall_mem UREG.openComplexStrip.isOpen.measurableSet
      fun z hz ↦ hA2 z (hsub hz)

/-- Smoothness up to the lower Lagrangian side in an adapted coordinate chart. The
reflection conditions are pointwise geometric adaptation conditions; weak-zero
smoothness itself is a conclusion obtained from the existing boundary bootstrap. -/
theorem contDiffOn_lowerStrip_of_weakEquation
    (hp : 2 < p) (hpt : p ≠ ⊤) {A : ℝ × ℝ → V → V →L[ℝ] V}
    {G : ℝ × ℝ → V → V} {w : ℝ × ℝ → V} (hw : ContDiff ℝ ∞ w)
    (hA : ContDiff ℝ ∞ (uncurry A)) (hG : ContDiff ℝ ∞ (uncurry G))
    (x : Sobolev.W1p F₀ F₁ p) (R : V ≃ₗᵢ[ℝ] V) (hR : Involutive R)
    (hA2 : ∀ z ∈ closedComplexStrip,
      let q := equivRealProdCLM z
      let y := w q + planeRepresentativeL F₀ F₁ p x q
      A q y * A q y = -1)
    (htrace : ∀ s : ℝ,
      R (w (s, 0) + planeRepresentativeL F₀ F₁ p x (s, 0)) =
        w (s, 0) + planeRepresentativeL F₀ F₁ p x (s, 0))
    (hadapted : ∀ (s : ℝ) (v : V),
      let y := w (s, 0) + planeRepresentativeL F₀ F₁ p x (s, 0)
      R (A (s, 0) y v) = -A (s, 0) y (R v))
    (heq : ∀ᵐ z ∂stripMeasure, stripWeakDerivative w x z (1, 0) +
      A z (w z + planeRepresentativeL F₀ F₁ p x z) (stripWeakDerivative w x z (0, 1)) +
      G z (w z + planeRepresentativeL F₀ F₁ p x z) = 0) :
    ContDiffOn ℝ ∞ (fun z ↦ w (equivRealProdCLM z) +
      planeRepresentativeL F₀ F₁ p x (equivRealProdCLM z)) {z | z.im ∈ Ico 0 1} := by
  let Ω : Opens ℂ := ⟨{z | z.im < 1}, isOpen_lt continuous_im continuous_const⟩
  have hsub : (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im} ⊆ closedComplexStrip :=
    fun _ hz ↦ ⟨hz.2, hz.1.le⟩
  have hweak := (isWeakCauchyRiemannOn_stripCorrection hp hpt
    (hw.of_le (by simp)) x heq).mono hsub
  have hreg := contDiffOn_of_isWeakCauchyRiemannOn_halfPlane (Ω := Ω) (W := univ) hp
    isOpen_univ
    (hA.comp ((equivRealProdCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
    (hG.comp ((equivRealProdCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)).neg.contDiffOn
    (fun _ _ ↦ mem_univ _)
    (ae_restrict_of_forall_mem (Ω.isOpen.measurableSet.inter
      (isClosed_le continuous_const continuous_im).measurableSet)
      fun z hz ↦ hA2 z (hsub hz)) hR
    (fun s _ ↦ by simpa only [equivRealProdCLM_apply, ofReal_re, ofReal_im] using htrace s)
    (fun s _ v ↦ by
      simpa only [equivRealProdCLM_apply, ofReal_re, ofReal_im] using hadapted s v) hweak
  convert hreg using 1
  ext z
  exact and_comm

private def stripFlip (z : ℂ) : ℂ := conjCLE z + I

private theorem stripFlip_re (z : ℂ) : (stripFlip z).re = z.re := by
  simp [stripFlip]

private theorem stripFlip_im (z : ℂ) : (stripFlip z).im = 1 - z.im := by
  simp [stripFlip, sub_eq_add_neg, add_comm]

private theorem stripFlip_involutive (z : ℂ) : stripFlip (stripFlip z) = z := by
  apply Complex.ext
  · simp only [stripFlip_re]
  · simp only [stripFlip_im]
    ring

private theorem fderiv_stripFlip (z : ℂ) :
    fderiv ℝ stripFlip z = conjCLE.toContinuousLinearMap :=
  (conjCLE.hasFDerivAt.add_const I).fderiv

omit [FiniteDimensional ℝ V] [Fact (1 ≤ p)] in
private theorem weak_comp_stripFlip {J : ℂ → V → V →L[ℝ] V}
    {η : ℂ → V → V} {u : ℂ → V} {S T : Set ℂ}
    (h : IsWeakCauchyRiemannOn p S J η u) (hm : MapsTo stripFlip T S) :
    IsWeakCauchyRiemannOn p T (fun z y ↦ -J (stripFlip z) y)
      (fun z ↦ η (stripFlip z)) (fun z ↦ u (stripFlip z)) := by
  have hc : ContDiff ℝ 1 stripFlip := conjCLE.contDiff.add contDiff_const
  have hinj : InjOn stripFlip T := by
    intro z _ w _ hzw
    exact conjCLE.injective (add_right_cancel hzw)
  have hdet : ∀ z ∈ T, (fderiv ℝ stripFlip z).det ≠ 0 := by
    intro z _
    rw [fderiv_stripFlip]
    simp [ContinuousLinearMap.det]
  obtain ⟨hcu, hpu, D, hD, hDp, heq⟩ := h.exists_comp isOpen_univ hc.contDiffOn
    (subset_univ T) hinj hdet hm
  refine isWeakCauchyRiemannOn_iff.2 ⟨hcu, hpu, _, hD, hDp, ?_⟩
  filter_upwards [heq] with z hz
  simp only [fderiv_stripFlip, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_neg, neg_apply, map_one,
    conj_I, neg_neg]
  exact hz

/-- Smoothness of weak completed corrections on the entire closed strip, from
smooth elliptic coordinate coefficients adapted to the two boundary reflections.
The upper edge follows by reversing strip time and changing the sign of the complex
coefficient. Both edge arguments reuse the existing nonlinear boundary bootstrap. -/
theorem contDiffOn_closedStrip_of_weakEquation
    (hp : 2 < p) (hpt : p ≠ ⊤) {A : ℝ × ℝ → V → V →L[ℝ] V}
    {G : ℝ × ℝ → V → V} {w : ℝ × ℝ → V} (hw : ContDiff ℝ ∞ w)
    (hA : ContDiff ℝ ∞ (uncurry A)) (hG : ContDiff ℝ ∞ (uncurry G))
    (x : Sobolev.W1p F₀ F₁ p) (R₀ R₁ : V ≃ₗᵢ[ℝ] V)
    (hR₀ : Involutive R₀) (hR₁ : Involutive R₁)
    (hA2 : ∀ z ∈ closedComplexStrip,
      let q := equivRealProdCLM z
      let y := w q + planeRepresentativeL F₀ F₁ p x q
      A q y * A q y = -1)
    (htrace : ∀ s : ℝ,
      (R₀ (w (s, 0) + planeRepresentativeL F₀ F₁ p x (s, 0)) =
        w (s, 0) + planeRepresentativeL F₀ F₁ p x (s, 0)) ∧
      (R₁ (w (s, 1) + planeRepresentativeL F₀ F₁ p x (s, 1)) =
        w (s, 1) + planeRepresentativeL F₀ F₁ p x (s, 1)))
    (hadapted : ∀ (s : ℝ) (v : V),
      (let y := w (s, 0) + planeRepresentativeL F₀ F₁ p x (s, 0);
        R₀ (A (s, 0) y v) = -A (s, 0) y (R₀ v)) ∧
      (let y := w (s, 1) + planeRepresentativeL F₀ F₁ p x (s, 1);
        R₁ (A (s, 1) y v) = -A (s, 1) y (R₁ v)))
    (heq : ∀ᵐ z ∂stripMeasure, stripWeakDerivative w x z (1, 0) +
      A z (w z + planeRepresentativeL F₀ F₁ p x z) (stripWeakDerivative w x z (0, 1)) +
      G z (w z + planeRepresentativeL F₀ F₁ p x z) = 0) :
    ContDiffOn ℝ ∞ (fun z ↦ w (equivRealProdCLM z) +
      planeRepresentativeL F₀ F₁ p x (equivRealProdCLM z)) closedComplexStrip := by
  let u := fun z : ℂ ↦ w (equivRealProdCLM z) +
    planeRepresentativeL F₀ F₁ p x (equivRealProdCLM z)
  have hlower := contDiffOn_lowerStrip_of_weakEquation hp hpt hw hA hG x R₀ hR₀ hA2
    (fun s ↦ (htrace s).1) (fun s v ↦ (hadapted s v).1) heq
  let Ω : Opens ℂ := ⟨{z | z.im < 1}, isOpen_lt continuous_im continuous_const⟩
  have hm : MapsTo stripFlip ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) closedComplexStrip := by
    intro z hz
    change z.im < 1 ∧ 0 ≤ z.im at hz
    change (stripFlip z).im ∈ Icc 0 1
    rw [stripFlip_im]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hweak := weak_comp_stripFlip
    (isWeakCauchyRiemannOn_stripCorrection hp hpt (hw.of_le (by simp)) x heq) hm
  have hc : ContDiff ℝ ∞ stripFlip := conjCLE.contDiff.add contDiff_const
  have hAs : ContDiff ℝ ∞ (fun q : ℂ × V ↦ -A (equivRealProdCLM (stripFlip q.1)) q.2) :=
    (hA.comp (((equivRealProdCLM.contDiff.comp hc).comp contDiff_fst).prodMk
      contDiff_snd)).neg
  have hGs : ContDiff ℝ ∞ (fun q : ℂ × V ↦ -G (equivRealProdCLM (stripFlip q.1)) q.2) :=
    (hG.comp (((equivRealProdCLM.contDiff.comp hc).comp contDiff_fst).prodMk
      contDiff_snd)).neg
  have hreg := contDiffOn_of_isWeakCauchyRiemannOn_halfPlane (Ω := Ω) (W := univ) hp
    isOpen_univ hAs.contDiffOn hGs.contDiffOn (fun _ _ ↦ mem_univ _)
    (ae_restrict_of_forall_mem (Ω.isOpen.measurableSet.inter
      (isClosed_le continuous_const continuous_im).measurableSet)
      (fun z hz ↦ by simpa only [neg_mul_neg] using hA2 (stripFlip z) (hm hz))) hR₁
    (fun s _ ↦ by
      simpa only [equivRealProdCLM_apply, stripFlip_re, stripFlip_im, ofReal_re,
        ofReal_im, sub_zero] using (htrace s).2)
    (fun s _ v ↦ by
      simp only [equivRealProdCLM_apply, stripFlip_re, stripFlip_im, ofReal_re,
        ofReal_im, sub_zero, neg_apply, map_neg, neg_neg]
      rw [(hadapted s v).2, neg_neg]) hweak
  have hupper : ContDiffOn ℝ ∞ u {z : ℂ | z.im ∈ Ioc 0 1} := by
    have hm' : MapsTo stripFlip {z : ℂ | z.im ∈ Ioc 0 1}
        ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) := by
      intro z hz
      change (stripFlip z).im < 1 ∧ 0 ≤ (stripFlip z).im
      rw [stripFlip_im]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact (hreg.comp hc.contDiffOn hm').congr fun z _ ↦ by
      simp only [comp_apply, stripFlip_involutive, u]
  intro z hz
  by_cases hlt : z.im < 1
  · refine (hlower z ⟨hz.1, hlt⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_im continuous_const).mem_nhds hlt)]
      with q hq hltq
    exact ⟨hq.1, hltq⟩
  · have hpos : 0 < z.im := by linarith [hz.2]
    refine (hupper z ⟨hpos, hz.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_im).mem_nhds hpos)]
      with q hq hposq
    exact ⟨hposq, hq.2⟩

end JainFirst.StripGluing
