module

public import JainFirst.StripLevelsNeck
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import all JainFirst.StripEndEnergy
import all JainFirst.StripLevelsNeck

/-!
# Exponential energy decay on a finite transverse neck

Both ends of a finite neck move inward simultaneously. Stokes' formula and the
spectral action estimate bound its energy by the sum of the two cut densities.
That sum is the negative derivative of the inner energy. The integrating factor
therefore gives exponential decay, with constants independent of neck length.

The coordinate statement uses derivatives within the actual closed rectangle.
It does not require an extension across either Lagrangian boundary. Confinement
of a native sequence to such a chart, pointwise mean-value bounds and weighted
recovery are separate steps; unweighted energy convergence is not substituted
for any of them.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Topology RealInnerProductSpace

namespace JainFirst.Native.BlockG3

set_option backward.isDefEq.respectTransparency false

/-- The integrating-factor estimate on a finite interval, including both ends. -/
theorem finite_interval_exponential_bound {f f' : ℝ → ℝ} {T rate : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (f' s) s)
    (hineq : ∀ s ∈ Ioo 0 T, f' s + rate * f s ≤ 0) :
    ∀ s ∈ Icc 0 T, f s ≤ f 0 * Real.exp (-rate * s) := by
  let g := fun s ↦ Real.exp (rate * s) * f s
  have hg (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt g (Real.exp (rate * s) * (f' s + rate * f s)) s := by
    convert ((((hasDerivAt_id s).const_mul rate).exp).mul (hd s hs)) using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  have hmono : AntitoneOn g (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (rate * s))).continuousOn).mul hf)
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      change deriv g s ≤ 0
      rw [(hg s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hineq s hs)
  intro s hs
  have h := hmono (left_mem_Icc.mpr hT) hs hs.1
  change Real.exp (rate * s) * f s ≤ Real.exp (rate * 0) * f 0 at h
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)

/-- Inner energy for a finite neck, written with its continuous slice density. -/
def innerNeckEnergy (e : ℝ → ℝ) (a b s : ℝ) : ℝ :=
  (∫ r in a..(b - s), e r) - ∫ r in a..(a + s), e r

/-- The primitive expression equals the integral on the inner interval. -/
theorem innerNeckEnergy_eq_integral {e : ℝ → ℝ} {a b s : ℝ}
    (he : ContinuousOn e (Icc a b)) (hs : s ∈ Icc 0 ((b - a) / 2)) :
    innerNeckEnergy e a b s = ∫ r in (a + s)..(b - s), e r := by
  have hleft : a ≤ a + s := by linarith only [hs.1]
  have hright : a + s ≤ b - s := by linarith only [hs.2]
  have htop : b - s ≤ b := by linarith only [hs.1]
  have hI (x : ℝ) (hx : x ∈ Icc a b) : IntervalIntegrable e volume a x :=
    (he.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  exact intervalIntegral.integral_interval_sub_left (hI _ ⟨hleft.trans hright, htop⟩)
    (hI _ ⟨hleft, hright.trans htop⟩)

/-- The derivative of the inner energy is minus the two actual cut densities. -/
theorem hasDerivAt_innerNeckEnergy {e : ℝ → ℝ} {a b s : ℝ}
    (he : ContinuousOn e (Icc a b)) (hs : s ∈ Ioo 0 ((b - a) / 2)) :
    HasDerivAt (innerNeckEnergy e a b) (-e (a + s) - e (b - s)) s := by
  have hl : a + s ∈ Ioo a b := by constructor <;> linarith only [hs.1, hs.2]
  have hr : b - s ∈ Ioo a b := by constructor <;> linarith only [hs.1, hs.2]
  have hP (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun x ↦ ∫ r in a..x, e r) (e x) x := by
    refine intervalIntegral.integral_hasDerivAt_right
      ((he.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ?_ (he.continuousAt (Icc_mem_nhds hx.1 hx.2))
    exact (he.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  convert ((hP _ hr).comp s ((hasDerivAt_const s b).sub (hasDerivAt_id s))).sub
    ((hP _ hl).comp s ((hasDerivAt_id s).const_add a)) using 1
  · rfl
  · simp only [zero_sub, mul_neg_one, mul_one]
    ring

/-- A bound by both cut densities gives exponential decay uniformly in the neck
length. For a transverse holomorphic neck this bound follows from Stokes and
the spectral estimate for the radial slice action. -/
theorem innerNeckEnergy_le_exp {e : ℝ → ℝ} {a b rate : ℝ} (hab : a ≤ b)
    (he : ContinuousOn e (Icc a b))
    (hcut : ∀ s ∈ Ioo 0 ((b - a) / 2),
      rate * innerNeckEnergy e a b s ≤ e (a + s) + e (b - s)) :
    ∀ s ∈ Icc 0 ((b - a) / 2), innerNeckEnergy e a b s ≤
      (∫ r in a..b, e r) * Real.exp (-rate * s) := by
  have hT : 0 ≤ (b - a) / 2 := by linarith only [hab]
  have hPc : ContinuousOn (fun x ↦ ∫ r in a..x, e r) (Icc a b) := by
    have hi : IntegrableOn e (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact he.integrableOn_Icc
    simpa only [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval hi
  have hfc : ContinuousOn (innerNeckEnergy e a b) (Icc 0 ((b - a) / 2)) := by
    apply ContinuousOn.sub
    · exact hPc.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs ↦ ⟨by linarith only [hs.1, hs.2], by linarith only [hs.1]⟩)
    · exact hPc.comp (continuous_const.add continuous_id).continuousOn
        (fun s hs ↦ ⟨by linarith only [hs.1], by linarith only [hs.1, hs.2]⟩)
  have hdecay := finite_interval_exponential_bound hT hfc
    (fun s hs ↦ hasDerivAt_innerNeckEnergy he hs) (fun s hs ↦ by
      linarith only [hcut s hs])
  simpa only [innerNeckEnergy, sub_zero, add_zero, intervalIntegral.integral_same,
    sub_zero] using hdecay

section Transverse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1

omit [FiniteDimensional ℝ V] in
private theorem neck_slice_deriv {u : ℝ × ℝ → V} {a b s t : ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b ×ˢ T)) (hs : s ∈ Icc a b)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r ↦ u (s, r)) t =
      fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1) := by
  have hline : HasDerivAt (fun r : ℝ ↦ (s, r)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hd := (hu.differentiableOn one_ne_zero (s, t)
    ⟨hs, Ioo_subset_Icc_self ht⟩).hasFDerivWithinAt
  exact ((hd.comp_hasDerivWithinAt t hline.hasDerivWithinAt
    (fun _ hr ↦ ⟨hs, hr⟩)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv

private theorem continuousOn_neckAreaWithin {σ : SymplecticForm V}
    {u : ℝ × ℝ → V} {a b : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ T)) :
    ContinuousOn (StripCompactness.neckAreaWithin σ u a b) (Icc a b ×ˢ T) := by
  have hD := (hu.fderivWithin
    ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_Icc_zero_one) (m := 1) (by norm_num)).continuousOn
  change ContinuousOn (fun z ↦ σ.toBilinForm.toContinuousBilinearMap
    (fderivWithin ℝ u (Icc a b ×ˢ T) z (1, 0))
    (fderivWithin ℝ u (Icc a b ×ˢ T) z (0, 1))) _
  exact ((continuousOn_const (c := σ.toBilinForm.toContinuousBilinearMap)).clm_apply
    (hD.clm_apply continuousOn_const)).clm_apply (hD.clm_apply continuousOn_const)

private theorem continuousOn_neckSliceDensity {σ : SymplecticForm V}
    {u : ℝ × ℝ → V} {a b : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ T)) :
    ContinuousOn (fun s ↦ ∫ t in T, StripCompactness.neckAreaWithin σ u a b (s, t))
      (Icc a b) := by
  have hc : ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..1,
      StripCompactness.neckAreaWithin σ u a b (s, t)) (Icc a b) :=
    TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn
      (by
        rw [uIcc_of_le zero_le_one]
        apply (continuousOn_neckAreaWithin (σ := σ) hab hu).congr
        rintro ⟨s, t⟩ _
        rfl)
  exact hc.congr fun s _ ↦ by
    change (∫ t in T, StripCompactness.neckAreaWithin σ u a b (s, t)) =
      ∫ t in (0 : ℝ)..1, StripCompactness.neckAreaWithin σ u a b (s, t)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

omit [FiniteDimensional ℝ V] in
private theorem neckAreaWithin_restrict {σ : SymplecticForm V} {u : ℝ × ℝ → V}
    {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hu : ContDiffOn ℝ 1 u (Icc a b ×ˢ T)) :
    EqOn (StripCompactness.neckAreaWithin σ u c d)
      (StripCompactness.neckAreaWithin σ u a b) (Icc c d ×ˢ T) := by
  have hsub : Icc c d ×ˢ T ⊆ Icc a b ×ˢ T :=
    prod_mono (Icc_subset_Icc hac hdb) subset_rfl
  intro z hz
  have hd := fderivWithin_subset hsub
    (((uniqueDiffOn_Icc hcd).prod uniqueDiffOn_Icc_zero_one) z hz)
    (hu.differentiableOn one_ne_zero z (hsub hz))
  simp only [StripCompactness.neckAreaWithin, hd]

private theorem neckSliceAction_le_density {σ : SymplecticForm V} {J₀ : V →L[ℝ] V}
    {L₀ L₁ : Submodule ℝ V} {u : ℝ × ℝ → V} {a b c γ s : ℝ}
    (hab : a < b) (hc : 0 < c)
    (hJ₀ : ∀ w, ‖J₀ w‖ = ‖w‖) (hσ : ∀ v w, σ v w = -⟪v, J₀ w⟫)
    (hgap : IsStripSpectralGap J₀ L₀ L₁ γ)
    (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ T)) (hs : s ∈ Icc a b)
    (hu₀ : u (s, 0) ∈ L₀) (hu₁ : u (s, 1) ∈ L₁)
    (hcoercive : ∀ z ∈ Icc a b ×ˢ T,
      c * ‖fderivWithin ℝ u (Icc a b ×ˢ T) z (0, 1)‖ ^ 2 ≤
        StripCompactness.neckAreaWithin σ u a b z) :
    2 * (c * γ) * |stripSliceAction σ (fun t ↦ u (s, t))| ≤
      ∫ t in T, StripCompactness.neckAreaWithin σ u a b (s, t) := by
  have hv : ContDiffOn ℝ 1 (fun t ↦ u (s, t)) T :=
    (hu.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ ht ↦ ⟨hs, ht⟩)
  have hact := abs_stripSliceAction_le_of_spectralGap hJ₀ hσ hgap hv hu₀ hu₁
  have heq : (fun t ↦ ‖deriv (fun r ↦ u (s, r)) t‖ ^ 2) =ᵐ[volume.restrict T]
      (fun t ↦ ‖fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1)‖ ^ 2) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    rw [neck_slice_deriv (hu.of_le (by norm_num)) hs ht]
  rw [integral_congr_ae heq] at hact
  have hD := (hu.fderivWithin
    ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_Icc_zero_one) (m := 1) (by norm_num)).continuousOn
  have hd : ContinuousOn (fun t ↦
      ‖fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1)‖ ^ 2) T :=
    ((hD.clm_apply continuousOn_const).norm.pow 2).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hs, ht⟩)
  have he : ContinuousOn (fun t ↦ StripCompactness.neckAreaWithin σ u a b (s, t)) T :=
    (continuousOn_neckAreaWithin hab hu).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hs, ht⟩)
  have hI := setIntegral_mono_on (μ := (volume : Measure ℝ))
    (hd.integrableOn_Icc.const_mul c) he.integrableOn_Icc
    measurableSet_Icc (fun t ht ↦ hcoercive (s, t) ⟨hs, ht⟩)
  rw [integral_const_mul] at hI
  have hact' := (le_inv_mul_iff₀ (mul_pos two_pos hgap.1)).mp hact
  calc
    _ = c * (2 * γ * |stripSliceAction σ (fun t ↦ u (s, t))|) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hact' hc.le).trans hI

/-- The actual within-rectangle symplectic energy decays exponentially as both
cuts move inward. The constant is independent of the length of the rectangle.
The coercivity premise is the pointwise geometric inequality supplied by a
compatible CR equation in a sufficiently small corner chart. -/
theorem neckAreaWithin_le_exp_of_spectralGap
    {σ : SymplecticForm V} {J₀ : V →L[ℝ] V} {L₀ L₁ : Submodule ℝ V}
    {u : ℝ × ℝ → V} {a b c γ : ℝ} (hab : a < b) (hc : 0 < c)
    (hJ₀ : ∀ w, ‖J₀ w‖ = ‖w‖) (hσ : ∀ v w, σ v w = -⟪v, J₀ w⟫)
    (hgap : IsStripSpectralGap J₀ L₀ L₁ γ)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ T))
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀)
    (hu₁ : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁)
    (hcoercive : ∀ z ∈ Icc a b ×ˢ T,
      c * ‖fderivWithin ℝ u (Icc a b ×ˢ T) z (0, 1)‖ ^ 2 ≤
        StripCompactness.neckAreaWithin σ u a b z) :
    ∀ s ∈ Icc 0 ((b - a) / 2),
      (∫ z in Icc (a + s) (b - s) ×ˢ T, StripCompactness.neckAreaWithin σ u a b z) ≤
        (∫ z in Icc a b ×ˢ T, StripCompactness.neckAreaWithin σ u a b z) *
          Real.exp (-(2 * (c * γ)) * s) := by
  let e := StripCompactness.neckAreaWithin σ u a b
  let q := fun s ↦ ∫ t in T, e (s, t)
  have hec : ContinuousOn e (Icc a b ×ˢ T) := continuousOn_neckAreaWithin hab hu
  have hqc : ContinuousOn q (Icc a b) := continuousOn_neckSliceDensity hab hu
  have hFubini {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) (hlr : l ≤ r) :
      (∫ z in Icc l r ×ˢ T, e z) = ∫ s in l..r, q s := by
    have hi : IntegrableOn e (Icc l r ×ˢ T) volume :=
      (hec.mono (prod_mono (Icc_subset_Icc hl hr) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    change Integrable e (volume.restrict (Icc l r ×ˢ T)) at hi
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi ⊢
    rw [integral_prod _ hi, intervalIntegral.integral_of_le hlr,
      integral_Icc_eq_integral_Ioc]
  have henergy {s : ℝ} (hs : s ∈ Ioo 0 ((b - a) / 2)) :
      innerNeckEnergy q a b s =
        stripSliceAction σ (fun t ↦ u (b - s, t)) -
          stripSliceAction σ (fun t ↦ u (a + s, t)) := by
    have hl : a ≤ a + s := by linarith only [hs.1]
    have hr : b - s ≤ b := by linarith only [hs.1]
    have hmid : a + s < b - s := by linarith only [hs.2]
    rw [innerNeckEnergy_eq_integral hqc (Ioo_subset_Icc_self hs),
      ← hFubini hl hr hmid.le]
    have hsub := prod_mono (Icc_subset_Icc hl hr) (Subset.rfl : T ⊆ T)
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      (fun z hz ↦ (neckAreaWithin_restrict hl hmid hr
        (hu.of_le (by norm_num)) hz).symm)]
    exact StripCompactness.integral_neckAreaWithin_eq_sliceAction_sub hmid (hu.mono hsub)
      hL₀ hL₁ (fun r hmem ↦ hu₀ r ⟨hl.trans hmem.1, hmem.2.trans hr⟩)
      (fun r hmem ↦ hu₁ r ⟨hl.trans hmem.1, hmem.2.trans hr⟩)
  have hcut (s : ℝ) (hs : s ∈ Ioo 0 ((b - a) / 2)) :
      2 * (c * γ) * innerNeckEnergy q a b s ≤ q (a + s) + q (b - s) := by
    have hl : a + s ∈ Icc a b := by constructor <;> linarith only [hs.1, hs.2]
    have hr : b - s ∈ Icc a b := by constructor <;> linarith only [hs.1, hs.2]
    have hleft := neckSliceAction_le_density hab hc hJ₀ hσ hgap hu hl
      (hu₀ _ hl) (hu₁ _ hl) hcoercive
    have hright := neckSliceAction_le_density hab hc hJ₀ hσ hgap hu hr
      (hu₀ _ hr) (hu₁ _ hr) hcoercive
    rw [henergy hs]
    have hrate : 0 ≤ 2 * (c * γ) := by positivity [hgap.1]
    have hbound := mul_le_mul_of_nonneg_left
      ((le_abs_self (_ - _)).trans (abs_sub
        (stripSliceAction σ (fun t ↦ u (b - s, t)))
        (stripSliceAction σ (fun t ↦ u (a + s, t))))) hrate
    change _ ≤ q (a + s) at hleft
    change _ ≤ q (b - s) at hright
    linarith only [hbound, hleft, hright]
  intro s hs
  have hl : a ≤ a + s := by linarith only [hs.1]
  have hr : b - s ≤ b := by linarith only [hs.1]
  have hmid : a + s ≤ b - s := by linarith only [hs.2]
  rw [hFubini hl hr hmid, hFubini le_rfl le_rfl hab.le,
    ← innerNeckEnergy_eq_integral hqc hs]
  exact innerNeckEnergy_le_exp hab.le hqc hcut s hs

/-- In a sufficiently small corner chart the CR equation supplies coercivity,
so every rate below the spectral gap gives a length-independent finite-neck
energy estimate. No extra coercivity or energy-decay hypothesis is required.
The square identity is the algebraic almost-complex identity at actual values. -/
theorem exists_corner_neckAreaWithin_le_exp
    {σ : SymplecticForm V} {J : V → V →L[ℝ] V} {L₀ L₁ : Submodule ℝ V}
    {rate γ : ℝ} (hrate : 0 < rate) (hgaprate : rate < γ)
    (hJ : ContinuousAt J 0) (hJ₀ : ∀ w, ‖J 0 w‖ = ‖w‖)
    (hJsq₀ : ∀ w, J 0 (J 0 w) = -w)
    (hσ : ∀ v w, σ v w = -⟪v, J 0 w⟫)
    (hgap : IsStripSpectralGap (J 0) L₀ L₁ γ)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁) :
    ∃ ε > 0, ∀ (a b : ℝ) (u : ℝ × ℝ → V), a < b →
      ContDiffOn ℝ 2 u (Icc a b ×ˢ T) →
      MapsTo u (Icc a b ×ˢ T) (ball 0 ε) →
      (∀ s ∈ Icc a b, u (s, 0) ∈ L₀) →
      (∀ s ∈ Icc a b, u (s, 1) ∈ L₁) →
      (∀ z ∈ Icc a b ×ˢ T,
        fderivWithin ℝ u (Icc a b ×ˢ T) z (0, 1) =
          J (u z) (fderivWithin ℝ u (Icc a b ×ˢ T) z (1, 0))) →
      (∀ z ∈ Icc a b ×ˢ T, ∀ w, J (u z) (J (u z) w) = -w) →
      ∀ s ∈ Icc 0 ((b - a) / 2),
        (∫ z in Icc (a + s) (b - s) ×ˢ T,
          StripCompactness.neckAreaWithin σ u a b z) ≤
        (∫ z in Icc a b ×ˢ T, StripCompactness.neckAreaWithin σ u a b z) *
          Real.exp (-(2 * rate) * s) := by
  let c := rate / γ
  have hc : 0 < c := div_pos hrate hgap.1
  have hc' : c < 1 := (div_lt_one hgap.1).mpr hgaprate
  obtain ⟨ε, hε, hJε⟩ := Metric.continuousAt_iff.mp hJ (1 - c) (sub_pos.mpr hc')
  refine ⟨ε, hε, fun a b u hab hu hmap hu₀ hu₁ hcr hJsq ↦ ?_⟩
  have hcoercive (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ T) :
      c * ‖fderivWithin ℝ u (Icc a b ×ˢ T) z (0, 1)‖ ^ 2 ≤
        StripCompactness.neckAreaWithin σ u a b z := by
    let v := fderivWithin ℝ u (Icc a b ×ˢ T) z (1, 0)
    let w := fderivWithin ℝ u (Icc a b ×ˢ T) z (0, 1)
    have hw : w = J (u z) v := hcr z hz
    have hJw : J (u z) w = -v := by rw [hw, hJsq z hz]
    have harea : StripCompactness.neckAreaWithin σ u a b z = σ w (J (u z) w) := by
      change σ v w = _
      rw [hJw]
      calc
        σ v w = -σ w v := by rw [← σ.neg_eq v w, neg_neg]
        _ = σ w (-v) := by
          change _ = σ.toBilinForm w (-v)
          rw [map_neg]
    have hnear : ‖J (u z) - J 0‖ ≤ 1 - c := by
      rw [← dist_eq_norm]
      exact (hJε (mem_ball.mp (hmap hz))).le
    have hΔ : σ w (J (u z) w) = ‖w‖ ^ 2 + σ w ((J (u z) - J 0) w) := by
      simp only [hσ, sub_apply, map_sub, inner_sub_right,
        hJsq₀, inner_neg_right, real_inner_self_eq_norm_sq]
      ring
    have habs : |σ w ((J (u z) - J 0) w)| ≤ (1 - c) * ‖w‖ ^ 2 := by
      rw [hσ, abs_neg, ← Real.norm_eq_abs]
      calc
        _ ≤ ‖w‖ * ‖J 0 ((J (u z) - J 0) w)‖ := norm_inner_le_norm _ _
        _ = ‖w‖ * ‖(J (u z) - J 0) w‖ := by rw [hJ₀]
        _ ≤ ‖w‖ * ((1 - c) * ‖w‖) := mul_le_mul_of_nonneg_left
          (((J (u z) - J 0).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right hnear (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
    rw [harea, hΔ]
    change c * ‖w‖ ^ 2 ≤ _
    linarith only [(abs_le.mp habs).1]
  have hdecay := neckAreaWithin_le_exp_of_spectralGap hab hc hJ₀ hσ hgap hL₀ hL₁
    hu hu₀ hu₁ hcoercive
  have hr : c * γ = rate := div_mul_cancel₀ _ hgap.1.ne'
  simpa only [hr] using hdecay

end Transverse

end JainFirst.Native.BlockG3
