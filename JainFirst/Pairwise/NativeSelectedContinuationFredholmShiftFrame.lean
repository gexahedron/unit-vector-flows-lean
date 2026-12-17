module

public import JainFirst.GluingSpliceSpectral
import all JainFirst.GluingSpliceSpectral
public import JainFirst.NativeInterface.V2.Sobolev
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.Geometry.Symplectic.Transport

/-! Spectral weights for the actual time-dependent endpoint: the transverse
time propagator absorbs a signed scalar shift. Its new upper plane is
transverse by the already retained gap, not by a newly chosen small weight. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open NativeInterface.V2 StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Width" => Icc (0 : ℝ) 1

/-- Generator of the transverse gauge for the signed operator
`∂s + J(t)∂t - a`. This is not a longitudinal reweighting. -/
def shiftGenerator (J : ℝ → AlmostComplexStructure V) (a : ℝ) (t : ℝ) : V →L[ℝ] V :=
  (-a) • (J t).toLinearMap.toContinuousLinearMap

theorem shiftGenerator_apply (J : ℝ → AlmostComplexStructure V) (a t : ℝ) (v : V) :
    shiftGenerator J a t v = (-a) • J t v := rfl

variable (J : ℝ → AlmostComplexStructure V) (a : ℝ)

def shiftForward (t : ℝ) : V →L[ℝ] V := dysonSeriesLeft (shiftGenerator J a) t

def shiftInverse (t : ℝ) : V →L[ℝ] V := dysonSeries (-(shiftGenerator J a)) t

theorem shiftInverse_forward (hc : Continuous (shiftGenerator J a)) (t : ℝ) (x : V) :
    shiftInverse J a t (shiftForward J a t x) = x := by
  change (dysonSeries (-(shiftGenerator J a)) t * dysonSeriesLeft (shiftGenerator J a) t) x = x
  rw [dysonSeries_neg_mul_dysonSeriesLeft hc]
  rfl

theorem shiftForward_inverse (hc : Continuous (shiftGenerator J a)) (t : ℝ) (x : V) :
    shiftForward J a t (shiftInverse J a t x) = x := by
  change (dysonSeriesLeft (shiftGenerator J a) t * dysonSeries (-(shiftGenerator J a)) t) x = x
  rw [dysonSeriesLeft_mul_dysonSeries_neg hc]
  rfl

def shiftEquiv (hc : Continuous (shiftGenerator J a)) (t : ℝ) : V ≃L[ℝ] V where
  toLinearEquiv :=
    { (shiftForward J a t).toLinearMap with
      invFun := shiftInverse J a t
      left_inv := shiftInverse_forward J a hc t
      right_inv := shiftForward_inverse J a hc t }
  continuous_toFun := (shiftForward J a t).continuous
  continuous_invFun := (shiftInverse J a t).continuous

/-- The recorded gap gives transversality at the exact signed shift after
a constant, not necessarily isometric, change of end coordinates. The
numeric gap is used only in its original coordinates; no renorming or
smaller spectral weight is inferred. -/
theorem transverse_shiftChordPlanes_of_retainedGap_via_linearEquiv
    (hc : Continuous (shiftGenerator J a)) {L₀ L₁ L₀ref L₁ref : Submodule ℝ V} {gap : ℝ}
    (Jref : ℝ → AlmostComplexStructure V) (E : V ≃L[ℝ] V)
    (hJ : ∀ t ∈ Width, ∀ v, E (J t v) = Jref t (E v))
    (h₀ : MapsTo E L₀ L₀ref) (h₁ : MapsTo E L₁ L₁ref)
    (hgap : SpectralGapRealization (TauCeti.Floer.asymptoticOperator Jref (fun _ ↦ 0)) L₀ref L₁ref gap)
    (ha : |a| < gap) :
    TransverseChordPlanes (shiftGenerator J a) L₀ L₁ := by
  rw [TransverseChordPlanes, Submodule.disjoint_def]
  intro x hx₀ hx₁
  by_contra hx
  let w (t : ℝ) : V := shiftForward J a t x
  let v (t : ℝ) : V := E (w t)
  have hd₀ (t : ℝ) : HasDerivAt w ((-a) • J t (w t)) t := by
    simpa only [w, shiftForward, shiftGenerator_apply] using
      hasDerivAt_dysonSeriesLeft_apply hc x t
  have hd (t : ℝ) (ht : t ∈ Width) : HasDerivAt v ((-a) • Jref t (v t)) t := by
    have H := E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd₀ t)
    simpa only [v, Function.comp_def, ContinuousLinearEquiv.coe_coe, map_smul, hJ t ht] using H
  have hw : ContDiff ℝ 1 w :=
    (contDiff_dysonSeriesLeft (n := 0) (contDiff_zero.mpr hc)).clm_apply contDiff_const
  have hv : ContDiff ℝ 1 v := E.toContinuousLinearMap.contDiff.comp hw
  have hv₀ : v 0 ∈ L₀ref := by
    apply h₀
    simpa [w, shiftForward] using hx₀
  have hv₁ : v 1 ∈ L₁ref := h₁ hx₁
  have hEigen (t : ℝ) (ht : t ∈ Width) :
      TauCeti.Floer.asymptoticOperator Jref (fun _ ↦ 0) v t = a • v t := by
    rw [TauCeti.Floer.asymptoticOperator_def, (hd t ht).deriv, zero_apply,
      sub_zero, map_smul, (Jref t).apply_apply, smul_neg, neg_smul, neg_neg]
  have hNever (t : ℝ) : v t ≠ 0 := by
    intro ht
    apply hx
    have ht' : w t = 0 := E.injective (ht.trans E.map_zero.symm)
    rw [← shiftInverse_forward J a hc t x, ← show w t = shiftForward J a t x from rfl, ht', map_zero]
  let f (t : ℝ) : ℝ := ‖v t‖ ^ 2
  have hf : Continuous f := hv.continuous.norm.pow 2
  have hpos : 0 < ∫ t in Width, f t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg ‖v t‖) hf.continuousOn.integrableOn_Icc).2
    have hs : support f = univ := eq_univ_of_forall fun t ↦
      mem_support.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (hNever t)))
    rw [hs, univ_inter, Real.volume_Icc]
    norm_num
  have hInt : (∫ t in Width, ‖TauCeti.Floer.asymptoticOperator Jref (fun _ ↦ 0) v t‖ ^ 2) =
      a ^ 2 * ∫ t in Width, f t := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change ‖TauCeti.Floer.asymptoticOperator Jref (fun _ ↦ 0) v t‖ ^ 2 = a ^ 2 * ‖v t‖ ^ 2
    rw [hEigen t ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hvGap := hgap.2 v hv.contDiffOn hv₀ hv₁
  rw [hInt] at hvGap
  have hsq : a ^ 2 < gap ^ 2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ ha (abs_nonneg a) (by norm_num : (2 : ℕ) ≠ 0)
  exact (not_lt_of_ge hvGap) (mul_lt_mul_of_pos_right hsq hpos)

/-- The two original endpoint planes still define a transverse pair after
undoing the signed weight gauge. The proof consumes the already retained
coercive gap for this exact end operator, at either sign. -/
theorem transverse_shiftChordPlanes_of_retainedGap
    (hc : Continuous (shiftGenerator J a)) {L₀ L₁ : Submodule ℝ V} {gap : ℝ}
    (hgap : SpectralGapRealization (TauCeti.Floer.asymptoticOperator J (fun _ ↦ 0)) L₀ L₁ gap)
    (ha : |a| < gap) :
    TransverseChordPlanes (shiftGenerator J a) L₀ L₁ :=
  transverse_shiftChordPlanes_of_retainedGap_via_linearEquiv J a hc J
    (ContinuousLinearEquiv.refl ℝ V) (fun _ _ _ ↦ rfl)
    (fun _ hx ↦ hx) (fun _ hx ↦ hx) hgap ha

/-- The signed transverse gauge is symplectic throughout the literal end
width. This uses the original end compatibility and the propagator equation. -/
theorem shiftForward_preserves_form (σ : SymplecticForm V)
    (hJ : ∀ t ∈ Width, σ.Compatible (J t))
    (hc : Continuous (shiftGenerator J a)) (t : ℝ) (ht : t ∈ Width) (v w : V) :
    σ (shiftForward J a t v) (shiftForward J a t w) = σ v w := by
  let f (r : ℝ) : ℝ := σ (shiftForward J a r v) (shiftForward J a r w)
  have hd (r : ℝ) (hr : r ∈ Width) : HasDerivAt f 0 r := by
    have hv := hasDerivAt_dysonSeriesLeft_apply hc v r
    have hw := hasDerivAt_dysonSeriesLeft_apply hc w r
    apply (σ.hasDerivAt_apply_comp hv hw).congr_deriv
    change σ ((shiftGenerator J a r) (shiftForward J a r v)) (shiftForward J a r w) +
      σ (shiftForward J a r v) ((shiftGenerator J a r) (shiftForward J a r w)) = 0
    rw [shiftGenerator_apply, shiftGenerator_apply]
    let x := shiftForward J a r v
    let y := shiftForward J a r w
    change σ.toBilinForm ((-a) • J r x) y + σ.toBilinForm x ((-a) • J r y) = 0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_add]
    change (-a) * (σ (J r x) y + σ x (J r y)) = 0
    rw [(hJ r hr).invariant.apply_add_apply_eq_zero, mul_zero]
  have h := constant_of_has_deriv_right_zero
    (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hd r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) t ht
  simpa [f, shiftForward] using h

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
