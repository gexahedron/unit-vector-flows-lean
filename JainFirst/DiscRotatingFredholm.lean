module

public import JainFirst.DiscRotatingLine
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Sobolev solvability for a rotating real line

Extend the right-hand side by zero and apply the Cauchy transform. Its exterior part is
holomorphic. Reflection at the circle, complex conjugation and multiplication by `z ^ k`
correct the trace by a holomorphic term. For `k ≥ -1` the decay of the Cauchy transform removes
the singularity at zero. The annular change of variables under inversion controls the first
derivative in `Lᵖ`. For `k < -1`, subtract the principal part of the reflected transform.
Its coefficients give the cokernel, with the conjugate-reciprocal relations from the
classical Fourier kernel computation.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Module Polynomial Set TauCeti TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false

variable {p : ℝ≥0}

private abbrev exterior : Set ℂ := (closedBall 0 1)ᶜ

private def annulus : Set ℂ := ball 0 1 \ ball 0 (1 / 2)

private def closedAnnulus : Set ℂ := closedBall 0 1 \ ball 0 (1 / 2)

private theorem annulus_measurable : MeasurableSet annulus :=
  measurableSet_ball.diff measurableSet_ball

private theorem annulus_subset_closedAnnulus : annulus ⊆ closedAnnulus :=
  sdiff_subset_sdiff_left ball_subset_closedBall

private theorem compact_closedAnnulus : IsCompact closedAnnulus :=
  (isCompact_closedBall 0 1).inter_right isOpen_ball.isClosed_compl

private theorem half_le_norm_of_mem_closedAnnulus {z : ℂ} (hz : z ∈ closedAnnulus) :
    1 / 2 ≤ ‖z‖ := le_of_not_gt fun h ↦ hz.2 (mem_ball_zero_iff.2 h)

private theorem ne_zero_of_mem_closedAnnulus {z : ℂ} (hz : z ∈ closedAnnulus) : z ≠ 0 := by
  have := half_le_norm_of_mem_closedAnnulus hz
  exact norm_pos_iff.mp (by linarith)

private theorem memLp_of_continuousOn_closedAnnulus {r : ℝ≥0∞} {g : ℂ → ℂ}
    (hg : ContinuousOn g closedAnnulus) : MemLp g r (volume.restrict annulus) :=
  hg.memLp_restrict_of_subset_isCompact compact_closedAnnulus annulus_measurable
    annulus_subset_closedAnnulus r

private theorem continuousOn_zpow_closedAnnulus (k : ℤ) :
    ContinuousOn (fun z : ℂ ↦ z ^ k) closedAnnulus := fun _ hz ↦
  (NormedField.continuousAt_zpow.mpr (Or.inl (ne_zero_of_mem_closedAnnulus hz))).continuousWithinAt

private theorem memLp_deriv_zpow_mul_on_annulus {k : ℤ} {v : ℂ → ℂ}
    (hv : ContinuousOn v closedAnnulus) (hD : MemLp (deriv v) p (volume.restrict annulus))
    (hV : ∀ z ∈ annulus, DifferentiableAt ℂ v z) :
    MemLp (deriv (fun z ↦ z ^ k * v z)) p (volume.restrict annulus) := by
  have h₁ : MemLp (fun z : ℂ ↦ (k : ℂ) * z ^ (k - 1)) ∞ (volume.restrict annulus) :=
    memLp_of_continuousOn_closedAnnulus ((continuousOn_zpow_closedAnnulus (k - 1)).const_mul _)
  have h₂ : MemLp (fun z : ℂ ↦ z ^ k) ∞ (volume.restrict annulus) :=
    memLp_of_continuousOn_closedAnnulus (continuousOn_zpow_closedAnnulus k)
  have h₃ : MemLp v p (volume.restrict annulus) := memLp_of_continuousOn_closedAnnulus hv
  refine ((h₁.fun_mul h₃).add (h₂.fun_mul hD)).ae_eq ?_
  filter_upwards [ae_restrict_mem annulus_measurable] with z hz
  have hn := ne_zero_of_mem_closedAnnulus (annulus_subset_closedAnnulus hz)
  have hd := ((hasDerivAt_zpow k z (Or.inl hn)).mul (hV z hz).hasDerivAt).deriv
  change deriv (fun w ↦ w ^ k * v w) z = _ at hd
  rw [hd]
  simp only [Pi.add_apply, add_comm]

private theorem inv_mem_exterior {z : ℂ} (h : z ∈ ball (0 : ℂ) 1) (hz : z ≠ 0) :
    z⁻¹ ∈ exterior := by
  rw [mem_compl_iff, mem_closedBall_zero_iff, norm_inv, not_le, one_lt_inv₀ (norm_pos_iff.2 hz)]
  exact mem_ball_zero_iff.1 h

private theorem map_inv_restrict_annulus_le :
    (volume.restrict annulus).map (fun z : ℂ ↦ z⁻¹) ≤ volume.restrict exterior := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply measurable_inv hs,
    Measure.restrict_apply (measurable_inv hs), Measure.restrict_apply hs]
  let U := (fun z : ℂ ↦ z⁻¹) ⁻¹' s ∩ annulus
  have hU : MeasurableSet U := (measurable_inv hs).inter annulus_measurable
  have hn (z : ℂ) (hz : z ∈ U) : z ≠ 0 :=
    ne_zero_of_mem_closedAnnulus (annulus_subset_closedAnnulus hz.2)
  have hsub : (fun z : ℂ ↦ z⁻¹) '' U ⊆ s ∩ exterior := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz.1, inv_mem_exterior hz.2.1 (hn z hz)⟩
  calc
    volume U = ∫⁻ _ in U, (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ z in U, ‖deriv (fun z : ℂ ↦ z⁻¹) z‖ₑ ^ 2 := by
      refine lintegral_mono_ae ((ae_restrict_mem hU).mono fun z hz ↦ ?_)
      have hnorm : 1 ≤ ‖(z ^ 2)⁻¹‖ := by
        rw [norm_inv, one_le_inv₀ (norm_pos_iff.2 (pow_ne_zero _ (hn z hz))), norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz.2.1).le
      rw [deriv_inv, eNorm_neg]
      have he : (1 : ℝ≥0∞) ≤ ‖(z ^ 2)⁻¹‖ₑ := by
        simpa only [ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hnorm
      simpa only [one_pow] using pow_le_pow_left' he 2
    _ = volume ((fun z : ℂ ↦ z⁻¹) '' U) :=
      (volume_image_eq_lintegral_enorm_deriv_sq
        (fun z hz ↦ differentiableAt_inv_iff.2 (hn z hz)) hU.nullMeasurableSet
        inv_injective.injOn).symm
    _ ≤ volume (s ∩ exterior) := measure_mono hsub

private theorem memLp_comp_inv_annulus {g : ℂ → ℂ}
    (hg : MemLp g p (volume.restrict exterior)) :
    MemLp (fun z ↦ g z⁻¹) p (volume.restrict annulus) := by
  have h := hg.mono_measure map_inv_restrict_annulus_le
  exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_inv.aemeasurable).mp h

private theorem memLp_deriv_reflect {v : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v exterior)
    (hD : MemLp (fderiv ℝ v) p (volume.restrict exterior)) :
    MemLp (deriv (fun z ↦ conj (v (conj z)))) p (volume.restrict exterior) := by
  have he : IsOpen exterior := isClosed_closedBall.isOpen_compl
  have hpre : (conj : ℂ → ℂ) ⁻¹' exterior = exterior := by
    ext z
    simp [exterior]
  have hpres := Complex.conjLIE.measurePreserving
  have hD' := (hpres.memLp_comp_restrict_preimage_iff
    Complex.conjLIE.toHomeomorph.measurableEmbedding).2 hD
  change MemLp (fun z ↦ fderiv ℝ v (conj z)) p
    (volume.restrict ((conj : ℂ → ℂ) ⁻¹' exterior)) at hD'
  rw [hpre] at hD'
  refine hD'.of_le (measurable_deriv _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem he.measurableSet] with z hz
  have hz' : conj z ∈ exterior := by
    change z ∈ (conj : ℂ → ℂ) ⁻¹' exterior
    rwa [hpre]
  have hv' := hv.differentiableAt (he.mem_nhds hz')
  have hder : deriv (fun x ↦ conj (v (conj x))) z = conj (deriv v (conj z)) := by
    simpa only [Function.comp_apply, Function.comp_def, starRingEnd_self_apply] using
      hv'.hasDerivAt.conj_conj.deriv
  rw [hder, norm_conj, hv'.norm_fderiv_restrictScalars_eq_norm_deriv ℝ]

variable [Fact (1 ≤ (p : ℝ≥0∞))]

private theorem exists_cauchy_primitive (hp : 2 < p) (f : DiscLp ℂ p) :
    ∃ (u : DiscW1p ℂ p) (v : ℂ → ℂ),
      dbarL u = f ∧ valueL u =ᵐ[discMeasure] v ∧ Continuous v ∧
      DifferentiableOn ℂ v exterior ∧
      MemLp (fderiv ℝ v) p (volume.restrict exterior) ∧
      ∃ C : ℝ, ∀ w : ℂ, 2 ≤ ‖w‖ → ‖w‖ * ‖v w‖ ≤ C := by
  let F : ℂ → ℂ := (disc : Set ℂ).indicator f
  have hm := disc.isOpen.measurableSet
  have hF : MemLp F p volume := (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 (Lp.memLp f)
  have hs : Function.support F ⊆ closedBall 0 1 := fun z hz ↦
    ball_subset_closedBall (by by_contra hn; exact hz (indicator_of_notMem hn _))
  have ht : tsupport F ⊆ closedBall 0 1 := closure_minimal hs isClosed_closedBall
  have hFa : F =ᵐ[discMeasure] f := (ae_restrict_mem hm).mono fun _ hz ↦ indicator_of_mem hz _
  have h1 : (1 : ℝ≥0∞) < p := by exact_mod_cast (one_lt_two.trans hp)
  have h1n : 1 < p := one_lt_two.trans hp
  have hsmall : (p : ℝ≥0∞).conjExponent < 2 := by
    rw [← ENNReal.coe_conjExponent h1n, ← ENNReal.coe_ofNat, ENNReal.coe_lt_coe,
      NNReal.conjExponent, div_lt_iff₀ (tsub_pos_of_lt h1n)]
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_sub h1n.le]
    have hp' : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    push_cast
    linarith
  let _ : IsFiniteMeasure discMeasure := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hFi : Integrable F := (integrable_indicator_iff hm).2
    ((Lp.memLp f).integrable h1.le)
  let v := cauchyTransform F
  have hv : Continuous v := continuous_cauchyTransform_of_memLp hsmall hF hs
  have he : IsOpen exterior := isClosed_closedBall.isOpen_compl
  have hvh : DifferentiableOn ℂ v exterior :=
    (differentiableOn_cauchyTransform_compl_tsupport hFi).mono (compl_subset_compl.2 ht)
  have hvd := (hvh.contDiffOn (n := 1) he).restrict_scalars ℝ
  let D z := wirtingerPartsCLM
    (beurlingLp p h1 ENNReal.coe_ne_top (hF.toLp F) z) (F z)
  have hD : MemLp D p volume := MemLp.wirtingerPartsCLM (Lp.memLp _) hF
  have hwd (Ω : Opens ℂ) : HasWeakFDerivOn volume Ω v D :=
    hasWeakFDerivOn_cauchyTransform_of_memLp h1 ENNReal.coe_ne_top hF hs Ω
  obtain ⟨u, hu, _⟩ := exists_of_hasWeakFDerivOn (E := ℂ) (p := p) (f := v) (df := D)
    (hv.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
      hm ball_subset_closedBall _) (hD.restrict _) (hwd disc)
  refine ⟨u, v, Lp.ext ?_, hu, hv, hvh, ?_, 2 * π⁻¹ * ∫ z, ‖F z‖, fun w hw ↦ ?_⟩
  · exact (hasWeakConjWirtingerDerivOn u).ae_eq <|
      ((hasWeakConjWirtingerDerivOn_cauchyTransform hFi disc).congr_ae hu.symm).congr_ae_deriv hFa
  · exact (hD.restrict exterior).ae_eq <|
      (hwd ⟨exterior, he⟩).ae_eq_fderiv
        ((hvd.continuousOn_fderiv_of_isOpen he le_rfl).locallyIntegrableOn he.measurableSet)
        fun z hz ↦ (hvh.differentiableAt (he.mem_nhds hz)).restrictScalars ℝ
  · exact norm_mul_norm_cauchyTransform_le hs hFi (by rwa [mul_one])

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
private theorem memLp_fderiv_of_annulus {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h disc)
    (hD : MemLp (deriv h) p (volume.restrict annulus)) :
    MemLp (fderiv ℝ h) p discMeasure := by
  have hi : ball (0 : ℂ) (1 / 2) ⊆ disc := ball_subset_ball (by norm_num)
  have hK : closedBall (0 : ℂ) (1 / 2) ⊆ disc := closedBall_subset_ball (by norm_num)
  have hc : ContinuousOn (fderiv ℝ h) (closedBall 0 (1 / 2)) :=
    (((hh.contDiffOn (n := 1) disc.isOpen).restrict_scalars ℝ).continuousOn_fderiv_of_isOpen
      isOpen_ball le_rfl).mono hK
  have hsmall := hc.memLp_restrict_of_subset_isCompact (μ := volume)
    (isCompact_closedBall 0 (1 / 2)) measurableSet_ball ball_subset_closedBall (p : ℝ≥0∞)
  have houter := hD.of_le (measurable_fderiv _ _).aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem annulus_measurable] with z hz
    have hz' := hh.differentiableAt (disc.isOpen.mem_nhds hz.1)
    exact (hz'.norm_fderiv_restrictScalars_eq_norm_deriv ℝ).le)
  rw [discMeasure, show (disc : Set ℂ) = ball 0 (1 / 2) ∪ annulus by
    exact (union_sdiff_cancel hi).symm, Measure.restrict_union
      (t := annulus) (disjoint_sdiff_right : Disjoint (ball (0 : ℂ) (1 / 2)) annulus)
      annulus_measurable]
  exact memLp_add_measure.mpr ⟨hsmall, houter⟩

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
private theorem exists_holomorphic_correction {k : ℤ} (hk : -1 ≤ k) {v : ℂ → ℂ}
    (hv : Continuous v) (hvh : DifferentiableOn ℂ v exterior)
    (hD : MemLp (fderiv ℝ v) p (volume.restrict exterior))
    (hdec : ∃ C : ℝ, ∀ w : ℂ, 2 ≤ ‖w‖ → ‖w‖ * ‖v w‖ ≤ C) :
    ∃ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) ∧ DifferentiableOn ℂ h disc ∧
      MemLp (fderiv ℝ h) p discMeasure ∧
      ∀ w : Circle, h w = (w : ℂ) ^ k * conj (v w) := by
  classical
  let a (z : ℂ) := conj (v (conj z))
  let H (z : ℂ) := z ^ k * a z⁻¹
  let h := Function.update H 0 (limUnder (𝓝[≠] 0) H)
  have ha : Continuous a := Complex.continuous_conj.comp (hv.comp Complex.continuous_conj)
  have had (z : ℂ) (hz : z ∈ exterior) : DifferentiableAt ℂ a z := by
    have := hvh.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds (x := conj z)
      (by simpa [exterior, mem_closedBall_zero_iff] using hz))
    simpa only [a, Function.comp_def, starRingEnd_self_apply] using this.conj_conj
  have hH (z : ℂ) (hz : z ∈ disc) (hz0 : z ≠ 0) : DifferentiableAt ℂ H z :=
    (differentiableAt_zpow.2 (Or.inl hz0)).mul
      ((had _ (inv_mem_exterior hz hz0)).comp z (differentiableAt_inv_iff.2 hz0))
  obtain ⟨C, hC⟩ := hdec
  have hbounded : BddAbove (norm ∘ H '' (ball (0 : ℂ) (1 / 2) \ {0})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := hz.2
    have hn := mem_ball_zero_iff.1 hz.1
    have hn' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hi : 2 ≤ ‖conj z⁻¹‖ := by
      rw [norm_conj, norm_inv, le_inv_comm₀ (by norm_num) hn']
      simpa only [one_div] using hn.le
    calc
      ‖H z‖ = ‖z‖ ^ k * ‖v (conj z⁻¹)‖ := by simp [H, a]
      _ ≤ ‖conj z⁻¹‖ * ‖v (conj z⁻¹)‖ := by
        rw [norm_conj, norm_inv]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [zpow_neg_one] using zpow_le_zpow_right_of_le_one₀ hn' (by linarith) hk)
          (norm_nonneg _)
      _ ≤ C := hC _ hi
  have hb0 := ball_mem_nhds (0 : ℂ) (show 0 < 1 / 2 by norm_num)
  have hh0 : DifferentiableAt ℂ h 0 :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove hb0
      (fun z hz ↦ (hH z (ball_subset_ball (by norm_num) hz.1) hz.2).differentiableWithinAt)
      hbounded).differentiableAt hb0
  have hupdate {z : ℂ} (hz : z ≠ 0) : h =ᶠ[𝓝 z] H :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hz) fun _ hw ↦ Function.update_of_ne hw _ _
  have hh : DifferentiableOn ℂ h disc := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      exact hh0.differentiableWithinAt
    · exact ((hH z hz hz0).congr_of_eventuallyEq (hupdate hz0)).differentiableWithinAt
  have hcont : ContinuousOn h (closedBall 0 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      exact hh0.continuousAt.continuousWithinAt
    · have hHz : ContinuousAt H z := (NormedField.continuousAt_zpow.mpr (Or.inl hz0)).mul
        (ha.continuousAt.comp (continuousAt_inv₀ hz0))
      exact (hHz.congr (hupdate hz0).symm).continuousWithinAt
  refine ⟨h, hcont, hh, memLp_fderiv_of_annulus hh ?_, fun w ↦ ?_⟩
  · have hA (z : ℂ) (hz : z ∈ annulus) :
        HasDerivAt (fun w ↦ a w⁻¹) (deriv a z⁻¹ * -(z ^ 2)⁻¹) z := by
      have hz0 := ne_zero_of_mem_closedAnnulus (annulus_subset_closedAnnulus hz)
      exact (had _ (inv_mem_exterior hz.1 hz0)).hasDerivAt.comp z (hasDerivAt_inv hz0)
    have hm : MemLp (fun z : ℂ ↦ -(z ^ (2 : ℕ))⁻¹) ∞ (volume.restrict annulus) :=
      memLp_of_continuousOn_closedAnnulus ((continuousOn_zpow_closedAnnulus (-2)).neg.congr
        fun z _ ↦ by simp [zpow_neg])
    have hda := memLp_comp_inv_annulus (memLp_deriv_reflect hvh hD)
    have hd : MemLp (deriv (fun z ↦ a z⁻¹)) p (volume.restrict annulus) := by
      apply (hda.fun_mul hm).ae_eq
      filter_upwards [ae_restrict_mem annulus_measurable] with z hz
      exact (hA z hz).deriv.symm
    refine (memLp_deriv_zpow_mul_on_annulus (k := k) ?_ hd
      (fun z hz ↦ (hA z hz).differentiableAt)).ae_eq ?_
    · exact (ha.comp_continuousOn (continuousOn_zpow_closedAnnulus (-1))).congr
        fun z _ ↦ by simp
    · filter_upwards [ae_restrict_mem annulus_measurable] with z hz
      exact (hupdate (ne_zero_of_mem_closedAnnulus (annulus_subset_closedAnnulus hz))).deriv_eq.symm
  · have hw : (w : ℂ) ≠ 0 := w.coe_ne_zero
    have hww : conj ((w : ℂ)⁻¹) = (w : ℂ) := by
      rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, starRingEnd_self_apply]
    change Function.update H 0 _ (w : ℂ) = _
    rw [Function.update_of_ne hw]
    change (w : ℂ) ^ k * conj (v (conj ((w : ℂ)⁻¹))) = _
    rw [hww]

private theorem exists_sobolev_holomorphic {h : ℂ → ℂ} (hh : ContinuousOn h (closedBall 0 1))
    (hhol : DifferentiableOn ℂ h disc) (hhd : MemLp (fderiv ℝ h) p discMeasure) :
    ∃ w : DiscW1p ℂ p, valueL w =ᵐ[discMeasure] h ∧ dbarL w = 0 := by
  obtain ⟨w, hw, _⟩ := exists_of_hasWeakFDerivOn (E := ℂ) (p := p) (f := h)
    (df := fderiv ℝ h)
    (hh.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
      disc.isOpen.measurableSet ball_subset_closedBall _) hhd
    ((hhol.contDiffOn (n := 1) disc.isOpen).restrict_scalars ℝ).hasWeakFDerivOn_fderiv
  refine ⟨w, hw, Lp.ext ?_⟩
  exact (hasWeakConjWirtingerDerivOn w).ae_eq <|
    (hhol.hasWeakConjWirtingerDerivOn_zero.congr_ae hw.symm).congr_ae_deriv
      (Lp.coeFn_zero _ _ _).symm

private theorem add_mem_rotatingW1p (hp : 2 < p) {k : ℤ} {u w : DiscW1p ℂ p}
    {v h : ℂ → ℂ} (hv : ContinuousOn v (closedBall 0 1)) (hh : ContinuousOn h (closedBall 0 1))
    (huv : valueL u =ᵐ[discMeasure] v) (hw : valueL w =ᵐ[discMeasure] h)
    (hb : ∀ z : Circle, h z = (z : ℂ) ^ k * conj (v z)) : u + w ∈ RotatingW1p hp k := by
  apply (mem_boundarySubmodule hp id (rotatingLine k)).2
  intro z
  rw [map_add, ContinuousMap.add_apply, representativeL_eq_of_ae_eq hp u hv huv,
    representativeL_eq_of_ae_eq hp w hh hw, mem_rotatingLine]
  change v z + h z = (z : ℂ) ^ k * conj (v z + h z)
  have hz : (z : ℂ) * conj (z : ℂ) = 1 := by simp [Complex.mul_conj, normSq_eq_norm_sq]
  rw [hb z, map_add, map_mul, map_zpow₀, starRingEnd_self_apply, mul_add,
    ← mul_assoc, ← mul_zpow, hz, one_zpow, one_mul, add_comm]

/-- At every partial index at least `-1`, the rotating-line disc operator is onto `Lᵖ`. -/
theorem rotatingDbarL_surjective (hp : 2 < p) {k : ℤ} (hk : -1 ≤ k) :
    Function.Surjective (rotatingDbarL hp k) := by
  intro f
  obtain ⟨u, v, hDu, huv, hv, hvh, hD, hdec⟩ := exists_cauchy_primitive hp f
  obtain ⟨h, hh, hhol, hhd, hb⟩ := exists_holomorphic_correction hk hv hvh hD hdec
  obtain ⟨w, hw, hDw⟩ := exists_sobolev_holomorphic hh hhol hhd
  have hbw := add_mem_rotatingW1p (k := k) hp hv.continuousOn hh huv hw hb
  refine ⟨⟨u + w, hbw⟩, ?_⟩
  change dbarL (u + w) = f
  rw [map_add, hDu, hDw, add_zero]

set_option synthInstance.maxHeartbeats 100000 in
/-- Fredholmness and real index of the rotating-line Sobolev operator in the onto range. -/
theorem rotatingDbarL_isFredholm_index_of_neg_one_le (hp : 2 < p) {k : ℤ} (hk : -1 ≤ k) :
    (rotatingDbarL hp k).IsFredholm ∧ (rotatingDbarL hp k).index = k + 1 := by
  let _ := finiteDimensional_rotatingDbarKernel hp k
  have h := rotatingDbarL_surjective hp hk
  refine ⟨ContinuousLinearMap.IsFredholm.of_surjective h, ?_⟩
  rw [ContinuousLinearMap.index_of_surjective _ h, finrank_rotatingDbarKernel,
    Int.toNat_of_nonneg (by omega)]

section Negative

set_option synthInstance.maxHeartbeats 100000

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
private theorem exists_tail (m : ℕ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall 0 1)) (hd : DifferentiableOn ℂ g disc)
    (hD : MemLp (fderiv ℝ g) p discMeasure) :
    ∃ P : ℂ[X], P ∈ degreeLT ℂ m ∧ ∃ h : ℂ → ℂ,
      ContinuousOn h (closedBall 0 1) ∧ DifferentiableOn ℂ h disc ∧
      MemLp (fderiv ℝ h) p discMeasure ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, g z = P.eval z + z ^ m * h z := by
  induction m generalizing g with
  | zero => exact ⟨0, (degreeLT ℂ 0).zero_mem, g, hg, hd, hD, fun _ _ ↦ by simp⟩
  | succ m ih =>
    let G := dslope g 0
    have hG : ContinuousOn G (closedBall 0 1) :=
      (continuousOn_dslope (closedBall_mem_nhds 0 one_pos)).2
        ⟨hg, hd.differentiableAt (ball_mem_nhds 0 one_pos)⟩
    have hGd : DifferentiableOn ℂ G disc :=
      ((hd.analyticOnNhd disc.isOpen).dslope 0).differentiableOn
    have hGa : MemLp (fderiv ℝ G) p discMeasure := by
      apply memLp_fderiv_of_annulus hGd
      have hs : annulus ⊆ disc := sdiff_subset
      have hgD : MemLp (deriv (fun z ↦ g z - g 0)) p (volume.restrict annulus) := by
        refine (hD.mono_measure (Measure.restrict_mono_set _ hs)).of_le
          (measurable_deriv _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem annulus_measurable] with z hz
        have hz' := hd.differentiableAt (disc.isOpen.mem_nhds hz.1)
        rw [(hz'.hasDerivAt.sub_const (g 0)).deriv,
          hz'.norm_fderiv_restrictScalars_eq_norm_deriv ℝ]
      have hg' : ContinuousOn (fun z ↦ g z - g 0) closedAnnulus :=
        (hg.mono sdiff_subset).sub continuousOn_const
      refine (memLp_deriv_zpow_mul_on_annulus (k := -1) hg' hgD
        (fun z hz ↦ (hd.differentiableAt (disc.isOpen.mem_nhds hz.1)).sub_const _)).ae_eq ?_
      filter_upwards [ae_restrict_mem annulus_measurable] with z hz
      have hn := ne_zero_of_mem_closedAnnulus (annulus_subset_closedAnnulus hz)
      apply Filter.EventuallyEq.deriv_eq
      have hnear : ∀ᶠ x in 𝓝 z, x ≠ 0 := isOpen_ne.mem_nhds hn
      filter_upwards [hnear] with x hx
      simp [G, dslope_of_ne _ hx, slope_def_field, div_eq_mul_inv, mul_comm]
    obtain ⟨Q, hQ, h, hc, hhd, hhD, hrepr⟩ := ih hG hGd hGa
    refine ⟨C (g 0) + X * Q, mem_degreeLT.2 ?_, h, hc, hhd, hhD, fun z hz ↦ ?_⟩
    · rw [degree_lt_iff_coeff_zero]
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
        simpa [coeff_X_mul] using (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 hQ) i (by omega)
    · have he : z * G z = g z - g 0 := by simpa using sub_smul_dslope g 0 z
      have he' : g z = g 0 + z * G z := by rw [he]; ring
      change g z = (C (g 0) + X * Q).eval z + z ^ (m + 1) * h z
      rw [he', hrepr z hz, eval_add, eval_C, eval_mul, eval_X, pow_succ]
      ring

private theorem polynomial_eq_zero_of_pow_mul {P : ℂ[X]} {m : ℕ}
    (hP : P ∈ degreeLT ℂ m) {v : ℂ → ℂ} (hv : DifferentiableOn ℂ v disc)
    (h : (fun z ↦ P.eval z) =ᶠ[𝓝 0] fun z ↦ z ^ m * v z) : P = 0 := by
  ext j
  rw [coeff_zero]
  by_cases hj : m ≤ j
  · exact (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 hP) j hj
  · have hv' : ContDiffAt ℂ j v 0 :=
      ((hv.analyticAt (ball_mem_nhds _ one_pos)).contDiffAt.of_le le_top)
    have hm : ContDiffAt ℂ j (fun z : ℂ ↦ z ^ m) 0 := contDiffAt_id.pow _
    have hD := h.iteratedDeriv_eq j
    rw [iteratedDeriv_eval_zero, iteratedDeriv_fun_mul hm hv'] at hD
    have hz : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
        iteratedDeriv i (· ^ m) (0 : ℂ) * iteratedDeriv (j - i) v 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      simp only [iteratedDeriv_fun_pow_zero, ite_eq_right (show i ≠ m by omega), Nat.cast_zero,
        mul_zero, zero_mul]
    rw [hz] at hD
    exact (mul_eq_zero.1 hD).resolve_left (Nat.cast_ne_zero.2 j.factorial_ne_zero)

private def polynomialPrimitive (P : ℂ[X]) (z : ℂ) : ℂ := conj (z * P.eval z)

private theorem contDiff_polynomialPrimitive (P : ℂ[X]) :
    ContDiff ℝ 1 (polynomialPrimitive P) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  exact L.contDiff.comp ((contDiff_id.mul P.differentiable.contDiff).restrict_scalars ℝ)

set_option backward.isDefEq.respectTransparency true in
private theorem exists_polynomialPrimitive_sobolev (P : ℂ[X]) :
    ∃ u : DiscW1p ℂ p, valueL u =ᵐ[discMeasure] polynomialPrimitive P :=
  (exists_of_contDiff (E := ℂ) (p := (p : ℝ≥0∞)) (f := polynomialPrimitive P)
    (contDiff_polynomialPrimitive P)).imp (fun _ h ↦ h.1)

private def polynomialLiftFun (P : ℂ[X]) : DiscW1p ℂ p :=
  (exists_polynomialPrimitive_sobolev (p := p) P).choose

private theorem valueL_polynomialLiftFun (P : ℂ[X]) :
    valueL (polynomialLiftFun (p := p) P) =ᵐ[discMeasure] polynomialPrimitive P :=
  (exists_polynomialPrimitive_sobolev (p := p) P).choose_spec

private def polynomialLift : ℂ[X] →ₗ[ℝ] DiscW1p ℂ p where
  toFun := polynomialLiftFun
  map_add' P Q := valueL_injective <| Lp.ext <| by
    rw [map_add]
    filter_upwards [valueL_polynomialLiftFun (p := p) (P + Q),
      valueL_polynomialLiftFun (p := p) P, valueL_polynomialLiftFun (p := p) Q,
      Lp.coeFn_add (valueL (polynomialLiftFun (p := p) P))
        (valueL (polynomialLiftFun (p := p) Q))] with z hz hP hQ hsum
    change valueL (polynomialLiftFun (P + Q)) z =
      (valueL (polynomialLiftFun P) + valueL (polynomialLiftFun Q) : DiscLp ℂ p) z
    rw [hz, hsum, Pi.add_apply, hP, hQ]
    simp [polynomialPrimitive, mul_add]
  map_smul' c P := valueL_injective <| Lp.ext <| by
    rw [map_smul]
    filter_upwards [valueL_polynomialLiftFun (p := p) (c • P),
      valueL_polynomialLiftFun (p := p) P,
      Lp.coeFn_smul c (valueL (polynomialLiftFun (p := p) P))] with z hz hP hsmul
    change valueL (polynomialLiftFun (c • P)) z = (c • valueL (polynomialLiftFun P)) z
    rw [hz, hsmul, Pi.smul_apply, hP]
    simp only [polynomialPrimitive, Polynomial.eval_smul, Complex.real_smul, map_mul, conj_ofReal]
    ring

private theorem conj_circle_zpow (z : Circle) (i : ℤ) :
    conj ((z : ℂ) ^ i) = (z : ℂ) ^ (-i) := by
  rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg]

private theorem circle_inv_mul_poly (z : Circle) (P : ℂ[X]) :
    (z : ℂ) ^ (-1 : ℤ) * conj (polynomialPrimitive P z) = P.eval (z : ℂ) := by
  simp only [polynomialPrimitive, starRingEnd_self_apply, zpow_neg_one]
  rw [← mul_assoc, inv_mul_cancel₀ z.coe_ne_zero, one_mul]

private abbrev polynomialsBelow (m : ℕ) : Submodule ℝ ℂ[X] := (degreeLT ℂ m).restrictScalars ℝ

private instance (m : ℕ) : FiniteDimensional ℝ (polynomialsBelow m) :=
  FiniteDimensional.trans ℝ ℂ (degreeLT ℂ m)

private abbrev negativeIndex (m : ℕ) : ℤ := -(m : ℤ) - 1

set_option maxHeartbeats 650000 in
private theorem polynomial_mem_range_iff (hp : 2 < p) (m : ℕ) (P : polynomialsBelow m) :
    dbarL (polynomialLift P.1 : DiscW1p ℂ p) ∈
      LinearMap.range (rotatingDbarL hp (negativeIndex m)).toLinearMap ↔
      P.1 ∈ conjReciprocalPolynomials ((m : ℤ) - 1) := by
  let u : DiscW1p ℂ p := polynomialLift P.1
  let v := polynomialPrimitive P.1
  have hu : valueL u =ᵐ[discMeasure] v := valueL_polynomialLiftFun P.1
  have hv : ContinuousOn v (closedBall 0 1) :=
    (contDiff_polynomialPrimitive P.1).continuous.continuousOn
  constructor
  · rintro ⟨w, hw⟩
    change dbarL w.1 = dbarL u at hw
    obtain ⟨F, hF, hFa, hFr⟩ := exists_continuousOn_representative hp w.1
    have hFa' : (fun z ↦ valueL w.1 z - valueL u z) =ᵐ[discMeasure] fun z ↦ F z - v z :=
      hFa.sub hu
    have hW := ((hasWeakConjWirtingerDerivOn w.1).sub (hasWeakConjWirtingerDerivOn u)).congr_ae hFa'
    have hW' : HasWeakConjWirtingerDerivOn volume disc (fun z ↦ F z - v z) 0 :=
      hW.congr_ae_deriv <| (Filter.EventuallyEq.rfl.sub (show
        dbarL u =ᵐ[discMeasure] dbarL w.1 from hw.symm ▸ Filter.EventuallyEq.rfl)).trans <|
          Filter.Eventually.of_forall fun z ↦ sub_self (dbarL w.1 z)
    have hWc : ContinuousOn (fun z ↦ F z - v z) (closedBall 0 1) := hF.sub hv
    have hWh := hW'.differentiableOn (hWc.mono ball_subset_closedBall)
    let H (z : ℂ) := z ^ m * (F z - v z) - P.1.eval z
    have hH : DiffContOnCl ℂ H (ball 0 1) := by
      refine ⟨(differentiableOn_id.pow m |>.mul hWh).sub P.1.differentiable.differentiableOn, ?_⟩
      rw [closure_ball 0 one_ne_zero]
      exact (continuousOn_id.pow m |>.mul hWc).sub P.1.differentiable.continuous.continuousOn
    have hB (z : Circle) : H z ∈ rotatingLine ((m : ℤ) - 1) z := by
      have hFz := (mem_boundarySubmodule hp id (rotatingLine (negativeIndex m))).1 w.2 z
      rw [hFr, mem_rotatingLine] at hFz
      change F (z : ℂ) = (z : ℂ) ^ (negativeIndex m) * conj (F (z : ℂ)) at hFz
      have hFz' : (z : ℂ) ^ m * F z ∈ rotatingLine ((m : ℤ) - 1) z := by
        rw [mem_rotatingLine, ← zpow_natCast, map_mul, conj_circle_zpow, ← mul_assoc,
          ← zpow_add₀ z.coe_ne_zero]
        conv_lhs => rw [hFz, ← mul_assoc, ← zpow_add₀ z.coe_ne_zero]
        congr 2
        unfold negativeIndex
        omega
      have hVz : (z : ℂ) ^ m * v z + P.1.eval (z : ℂ) ∈ rotatingLine ((m : ℤ) - 1) z := by
        have he : (z : ℂ) ^ m * v z = (z : ℂ) ^ ((m : ℤ) - 1) * conj (P.1.eval (z : ℂ)) := by
          rw [show v z = conj ((z : ℂ) * P.1.eval (z : ℂ)) from rfl, map_mul,
            ← Circle.coe_inv_eq_conj, Circle.coe_inv, ← zpow_neg_one, ← zpow_natCast,
            ← mul_assoc, ← zpow_add₀ z.coe_ne_zero, sub_eq_add_neg]
        rw [he, mem_rotatingLine, map_add, map_mul, conj_circle_zpow, starRingEnd_self_apply,
          mul_add, ← mul_assoc, ← zpow_add₀ z.coe_ne_zero, add_neg_cancel, zpow_zero, one_mul,
          add_comm]
      convert (rotatingLine _ z).sub_mem hFz' hVz using 1
      unfold H
      ring
    obtain ⟨Q, hQ, hHQ⟩ := hH.exists_mem_conjReciprocalPolynomials_eqOn fun z hz ↦
      (mem_rotatingLine.1 (hB (⟨z, hz⟩ : Circle)))
    have hQlt : Q ∈ degreeLT ℂ m := mem_degreeLT.2 <|
      (degree_lt_iff_coeff_zero _ _).2 fun n hn ↦
        (mem_conjReciprocalPolynomials_iff.mp hQ).1 n (by omega)
    have hPQ := polynomial_eq_zero_of_pow_mul ((degreeLT ℂ m).add_mem P.2 hQlt) hWh (by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
      have hQz : H z = Q.eval z := hHQ hz
      rw [eval_add, ← hQz]
      unfold H
      ring)
    rw [add_eq_zero_iff_eq_neg.mp hPQ]
    exact (conjReciprocalPolynomials _).neg_mem hQ
  · intro hP
    have hb : u ∈ RotatingW1p hp (negativeIndex m) := by
      apply (mem_boundarySubmodule hp id (rotatingLine (negativeIndex m))).2
      intro z
      rw [representativeL_eq_of_ae_eq hp u hv hu, mem_rotatingLine]
      change v z = (z : ℂ) ^ (negativeIndex m) * conj (v z)
      have h := eval_eq_zpow_mul_conj_eval hP z.norm_coe
      calc
        v z = (z : ℂ) ^ (-1 : ℤ) * conj (P.1.eval (z : ℂ)) := by
          simp [v, polynomialPrimitive, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
        _ = (z : ℂ) ^ (negativeIndex m) * conj (v z) := by
          conv_rhs =>
            rw [show negativeIndex m = -(m : ℤ) + -1 by unfold negativeIndex; ring,
              zpow_add₀ z.coe_ne_zero, mul_assoc, circle_inv_mul_poly, h, ← mul_assoc,
              ← zpow_add₀ z.coe_ne_zero, show -(m : ℤ) + ((m : ℤ) - 1) = -1 by omega]
    exact ⟨⟨u, hb⟩, rfl⟩

private def polynomialCokernelMap (hp : 2 < p) (m : ℕ) : polynomialsBelow m →ₗ[ℝ]
    (DiscLp ℂ p ⧸ LinearMap.range (rotatingDbarL hp (negativeIndex m)).toLinearMap) :=
  (LinearMap.range (rotatingDbarL hp (negativeIndex m)).toLinearMap).mkQ.comp
    (dbarL.toLinearMap.comp (polynomialLift.comp (polynomialsBelow m).subtype))

private theorem tail_boundary (m : ℕ) {g h v : ℂ → ℂ} {P : ℂ[X]}
    (hgb : ∀ z : Circle, g z = (z : ℂ) ^ (-1 : ℤ) * conj (v z))
    (hrepr : ∀ z ∈ closedBall (0 : ℂ) 1, g z = P.eval z + z ^ m * h z)
    (z : Circle) : h z = (z : ℂ) ^ (negativeIndex m) * conj (v z - polynomialPrimitive P z) := by
  have he := hrepr (z : ℂ) (circleInclusion z).2
  rw [hgb z] at he
  apply (mul_left_cancel₀ (pow_ne_zero m z.coe_ne_zero))
  rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ z.coe_ne_zero,
    show (m : ℤ) + negativeIndex m = -1 by unfold negativeIndex; ring,
    map_sub, mul_sub, circle_inv_mul_poly, zpow_natCast]
  linear_combination -he

set_option maxHeartbeats 450000 in
private theorem exists_polynomial_sub_mem_range (hp : 2 < p) (m : ℕ) (f : DiscLp ℂ p) :
    ∃ P ∈ degreeLT ℂ m, f - dbarL (polynomialLift P : DiscW1p ℂ p) ∈
      LinearMap.range (rotatingDbarL hp (negativeIndex m)).toLinearMap := by
  obtain ⟨u, v, hDu, huv, hv, hvh, hDv, hdec⟩ := exists_cauchy_primitive hp f
  obtain ⟨g, hg, hgd, hgD, hgb⟩ := exists_holomorphic_correction (k := -1) le_rfl hv hvh hDv hdec
  obtain ⟨P, hP, h, hh, hhd, hhD, hrepr⟩ := exists_tail m hg hgd hgD
  obtain ⟨w, hw, hDw⟩ := exists_sobolev_holomorphic hh hhd hhD
  have hdif : valueL (u - polynomialLift P) =ᵐ[discMeasure] fun z ↦ v z - polynomialPrimitive P z :=
    by rw [map_sub]; exact (Lp.coeFn_sub _ _).trans (huv.sub (valueL_polynomialLiftFun P))
  have hb := add_mem_rotatingW1p hp (hv.continuousOn.sub
    (contDiff_polynomialPrimitive P).continuous.continuousOn) hh hdif hw
    (tail_boundary m hgb hrepr)
  refine ⟨P, hP, ⟨⟨u - polynomialLift P + w, hb⟩, ?_⟩⟩
  change dbarL (u - polynomialLift P + w) = _
  rw [map_add, map_sub, hDu, hDw, add_zero]

set_option maxHeartbeats 450000 in
private theorem polynomialCokernelMap_surjective (hp : 2 < p) (m : ℕ) :
    Function.Surjective (polynomialCokernelMap hp m) := by
  intro y
  let R : Submodule ℝ (DiscLp ℂ p) :=
    LinearMap.range (rotatingDbarL hp (negativeIndex m)).toLinearMap
  change ∃ P : polynomialsBelow m, polynomialCokernelMap hp m P = (y : DiscLp ℂ p ⧸ R)
  refine Submodule.Quotient.induction_on R y ?_
  intro f
  obtain ⟨P, hP, hR⟩ := exists_polynomial_sub_mem_range hp m f
  refine ⟨⟨P, hP⟩, ?_⟩
  change (Submodule.Quotient.mk (dbarL (polynomialLift P : DiscW1p ℂ p)) : DiscLp ℂ p ⧸ R) =
    Submodule.Quotient.mk f
  exact (Submodule.Quotient.eq R).2 (by simpa only [neg_sub] using R.neg_mem hR)

set_option maxHeartbeats 650000 in
private theorem finrank_rotatingCokernel_negative (hp : 2 < p) (m : ℕ) :
    FiniteDimensional ℝ
      (DiscLp ℂ p ⧸ LinearMap.range (rotatingDbarL hp (negativeIndex m)).toLinearMap) ∧
      finrank ℝ (DiscLp ℂ p ⧸ LinearMap.range (rotatingDbarL hp (negativeIndex m)).toLinearMap) =
        m := by
  let T := polynomialCokernelMap hp m
  have hT := polynomialCokernelMap_surjective hp m
  have hfinite := FiniteDimensional.of_surjective T hT
  have hlo : conjReciprocalPolynomials ((m : ℤ) - 1) ≤ polynomialsBelow m := fun P hP ↦
    mem_degreeLT.2 ((degree_lt_iff_coeff_zero _ _).2 fun n hn ↦
      (mem_conjReciprocalPolynomials_iff.mp hP).1 n (by omega))
  have hker : LinearMap.ker T = (conjReciprocalPolynomials ((m : ℤ) - 1)).comap
      (polynomialsBelow m).subtype := by
    apply SetLike.ext
    intro P
    change (Submodule.Quotient.mk (dbarL (polynomialLift P.1 : DiscW1p ℂ p)) :
      DiscLp ℂ p ⧸ LinearMap.range (rotatingDbarL hp (negativeIndex m)).toLinearMap) = 0 ↔
        P.1 ∈ conjReciprocalPolynomials ((m : ℤ) - 1)
    exact (Submodule.Quotient.mk_eq_zero _).trans (polynomial_mem_range_iff hp m P)
  have hdim : finrank ℝ (polynomialsBelow m) = 2 * m := by
    change finrank ℝ (degreeLT ℂ m) = _
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
      Module.finrank_eq_card_basis (degreeLT.basis ℂ m), Fintype.card_fin]
  have hdimker : finrank ℝ (LinearMap.ker T) = m := by
    rw [hker, (Submodule.comapSubtypeEquivOfLe hlo).finrank_eq, finrank_conjReciprocalPolynomials]
    omega
  have h := (LinearMap.ker T).finrank_quotient_add_finrank
  rw [(T.quotKerEquivOfSurjective hT).finrank_eq, hdimker, hdim] at h
  exact ⟨hfinite, by omega⟩

set_option maxHeartbeats 650000 in
/-- At every winding, the real Sobolev cokernel has dimension `max (-k - 1) 0`. -/
theorem rotatingDbarL_isFredholm (hp : 2 < p) (k : ℤ) :
    (rotatingDbarL hp k).IsFredholm ∧
      finrank ℝ (DiscLp ℂ p ⧸ LinearMap.range (rotatingDbarL hp k).toLinearMap) =
        (-k - 1).toNat := by
  by_cases hk : -1 ≤ k
  · refine ⟨(rotatingDbarL_isFredholm_index_of_neg_one_le hp hk).1, ?_⟩
    rw [LinearMap.range_eq_top.mpr (rotatingDbarL_surjective hp hk)]
    rw [Int.toNat_of_nonpos (show -k - 1 ≤ 0 by omega)]
    exact Module.finrank_eq_zero_of_subsingleton ℝ _
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = negativeIndex m := ⟨(-k - 1).toNat, by
      unfold negativeIndex
      omega⟩
    subst k
    have ⟨hf, hd⟩ := finrank_rotatingCokernel_negative hp m
    rw [show (-negativeIndex m - 1).toNat = m by unfold negativeIndex; omega]
    exact ⟨ContinuousLinearMap.IsFredholm.of_finite_ker_coker (rotatingDbarL hp (negativeIndex m))
      (finiteDimensional_rotatingDbarKernel hp (negativeIndex m)) hf, hd⟩

/-- The real index of a rotating-line disc is its Maslov index plus one. -/
theorem index_rotatingDbarL (hp : 2 < p) (k : ℤ) : (rotatingDbarL hp k).index = 1 + k := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, finrank_rotatingDbarKernel,
    (rotatingDbarL_isFredholm hp k).2]
  omega

/-- The rotating-line Sobolev operator is Fredholm with index one plus its Maslov index. -/
theorem rotatingDbarL_isFredholm_index (hp : 2 < p) (k : ℤ) :
    (rotatingDbarL hp k).IsFredholm ∧
      (rotatingDbarL hp k).index = 1 + (rotatingLoop k).maslovIndex := by
  rw [maslovIndex_rotatingLoop]
  exact ⟨(rotatingDbarL_isFredholm hp k).1, index_rotatingDbarL hp k⟩

/-- A rotating line admits solutions for every `Lᵖ` right-hand side exactly when `-1 ≤ k`. -/
theorem rotatingDbarL_surjective_iff (hp : 2 < p) (k : ℤ) :
    Function.Surjective (rotatingDbarL hp k) ↔ -1 ≤ k := by
  refine ⟨fun hf ↦ ?_, rotatingDbarL_surjective hp⟩
  have hc := (rotatingDbarL_isFredholm hp k).2
  rw [LinearMap.range_eq_top.mpr hf, Module.finrank_eq_zero_of_subsingleton] at hc
  omega

/-- Bounded zeroth-order terms preserve the rotating-line Fredholm index. -/
theorem rotatingDbarAddL_isFredholm_index (hp : 2 < p) (k : ℤ)
    (A : DiscLp (ℂ →L[ℝ] ℂ) ∞) :
    (boundaryDbarAddL hp id (rotatingLine k) A).IsFredholm ∧
      (boundaryDbarAddL hp id (rotatingLine k) A).index = 1 + k := by
  obtain ⟨h, hi⟩ := isFredholm_index_boundaryDbarAddL hp id (rotatingLine k) A
    (rotatingDbarL_isFredholm hp k).1
  exact ⟨h, hi.trans (index_rotatingDbarL hp k)⟩

end Negative

end JainFirst.DiscSobolev
