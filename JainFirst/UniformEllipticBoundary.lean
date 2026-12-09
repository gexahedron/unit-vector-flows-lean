/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import JainFirst.UniformEllipticInterior
public import JainFirst.BoundaryBootstrapCoefficients
import JainFirst.BoundaryBootstrapTwisted
import TauCeti.Analysis.Sobolev.Local.Reflection
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# A uniform boundary estimate for weak Cauchy–Riemann solutions

Reflection gives a quantitative first-order estimate up to the real axis, with one
constant for all coefficients in a bounded Sobolev set. The norms of reflected
coefficients are bounded by twice the half-plane norms. This backports selected
proofs from the newer Tau Ceti half-plane reflection and estimate modules.

Uniform bounds for the nonlinear frozen coefficients, and higher-order estimates,
remain separate requirements.
-/

public noncomputable section

open MeasureTheory TopologicalSpace Complex Set
open scoped ENNReal NNReal ComplexConjugate

namespace TauCeti

section ReflectionNorm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}

/-- **The `Lᵖ` bound for twisted reflections.** On a conjugation-invariant set `U`, the twisted
reflection by a map `L` with `‖L v‖ ≤ ‖v‖` at most doubles the `Lᵖ` norm up to the real axis, for
`1 ≤ p`. -/
theorem eLpNorm_twistedReflection_le {U : Set ℂ} (hU : MapsTo (starRingEnd ℂ) U U)
    {L : F →L[ℝ] F} (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (hp : 1 ≤ p) (f : ℂ → F) :
    eLpNorm (TauCeti.twistedReflection L f) p (volume.restrict U) ≤
      2 * eLpNorm f p (volume.restrict (U ∩ {z | 0 ≤ z.im})) := by
  -- The order-one reflection weight is `1` and its node is `-1`, so the bound is `1 + 1`.
  have hb : higherReflectionBound 1 p = 2 := by
    norm_num [higherReflectionBound_eq, higherReflectionCoeff_one, higherReflectionNode_eq]
  by_cases hf : AEStronglyMeasurable f (volume.restrict (U ∩ {z | 0 ≤ z.im}))
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  have h := eLpNorm_planarReflection_le hp
    (fun z hz _ j => by rw [imDilation_higherReflectionNode_fin_one]; exact hU hz)
    (higherReflectionCoeff 1) f
  rw [planarReflectionBound_higherReflectionCoeff, hb] at h
  -- Off the null axis the twisted reflection is pointwise dominated by the order-one reflection.
  refine (eLpNorm_mono_ae (hf.twistedReflection (fun z hz => hU hz) L) ?_).trans h
  filter_upwards [ae_restrict_of_ae Complex.ae_im_ne_zero] with z hz
  rcases lt_or_gt_of_ne hz with hz | hz
  · simpa [hz, imDilation_higherReflectionNode_fin_one, higherReflectionCoeff_one] using
      hL (f (conj z))
  · simp [hz, hz.le]

end ReflectionNorm

section NormBounds

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {R : W ≃ₗᵢ[ℝ] W}
  {U : Set ℂ} {p : ℝ≥0∞}

private theorem norm_conj_le (M : W →L[ℝ] W) :
    ‖R.toContinuousLinearEquiv.conjContinuousAlgEquiv M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v => ?_
  change ‖R (M (R.symm v))‖ ≤ ‖M‖ * ‖v‖
  simpa using M.le_opNorm (R.symm v)

/-- **The `Lᵖ` bound for the reflected zeroth-order coefficient.** On a conjugation-invariant set
`U`, for `1 ≤ p` and an isometry `R`, the reflection of `S` has at most twice the `Lᵖ` norm of `S`
up to the real axis. -/
theorem eLpNorm_crReflectionZeroth_le (hU : MapsTo (starRingEnd ℂ) U U) (hp : 1 ≤ p)
    (S : ℂ → W →L[ℝ] W) :
    eLpNorm (crReflectionZeroth R.toContinuousLinearEquiv S) p (volume.restrict U) ≤
      2 * eLpNorm S p (volume.restrict (U ∩ {z | 0 ≤ z.im})) := by
  rw [crReflectionZeroth_def]
  refine eLpNorm_twistedReflection_le hU (fun M => ?_) hp S
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v => ?_
  change ‖R (M (R.symm v))‖ ≤ ‖M‖ * ‖v‖
  simpa using M.le_opNorm (R.symm v)

/-- **The `Lᵖ` bound for the reflected leading coefficient.** On a conjugation-invariant set `U`,
for `1 ≤ p` and an isometry `R`, the reflection of `J` has at most twice the `Lᵖ` norm of `J` up
to the real axis. -/
theorem eLpNorm_crReflectionCoeff_le (hU : MapsTo (starRingEnd ℂ) U U) (hp : 1 ≤ p)
    (J : ℂ → W →L[ℝ] W) :
    eLpNorm (crReflectionCoeff R.toContinuousLinearEquiv J) p (volume.restrict U) ≤
      2 * eLpNorm J p (volume.restrict (U ∩ {z | 0 ≤ z.im})) := by
  rw [crReflectionCoeff_def]
  refine eLpNorm_twistedReflection_le hU (fun M => ?_) hp J
  change ‖-(R.toContinuousLinearEquiv.conjContinuousAlgEquiv M)‖ ≤ ‖M‖
  rw [norm_neg]
  exact norm_conj_le M

/-- **The `Lᵖ` bound for the reflected derivative.** On a conjugation-invariant set `U`, for
`1 ≤ p` and an isometry `R`, the reflection of `DJ` has at most twice the `Lᵖ` norm of `DJ` up to
the real axis. -/
theorem eLpNorm_crReflectionDeriv_le (hU : MapsTo (starRingEnd ℂ) U U) (hp : 1 ≤ p)
    (DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W) :
    eLpNorm (crReflectionDeriv R.toContinuousLinearEquiv DJ) p (volume.restrict U) ≤
      2 * eLpNorm DJ p (volume.restrict (U ∩ {z | 0 ≤ z.im})) := by
  rw [crReflectionDeriv_def]
  refine eLpNorm_twistedReflection_le hU (fun D => ?_) hp DJ
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun h => ?_
  change ‖-(R.toContinuousLinearEquiv.conjContinuousAlgEquiv (D (conj h)))‖ ≤ ‖D‖ * ‖h‖
  rw [norm_neg]
  exact (norm_conj_le _).trans (by simpa using D.le_opNorm (conj h))

end NormBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {Λ : Submodule ℝ V} {p q r : ℝ≥0∞} {R : V ≃ₗᵢ[ℝ] V} {U : Set ℂ}

omit [CompleteSpace V] in
/-- **The `W^{1,p}` bound for the reflected leading coefficient.** Let `Ω` be invariant under
conjugation, `1 ≤ p`, and `R` an isometry. Let `J` be continuous on `Ω ∩ {0 ≤ t}` with weak
derivative `DJ` on the open upper part, locally integrable up to the axis, and let `J(s)`
anticommute with `R` for `s ∈ Ω ∩ ℝ`. Then the reflection of `J` has at most twice the
`W^{1,p}` norm of `J` on `Ω ∩ {0 ≤ t}`. -/
theorem eLpNormWkp_crReflectionCoeff_le {J : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hp : 1 ≤ p)
    (hJW : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) J DJ)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hDJ : MemLpLoc 1 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ) :
    eLpNormWkp p Ω 1 (crReflectionCoeff R.toContinuousLinearEquiv J) ≤
      2 * eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 J := by
  have hc := isSobolevCRCoefficients_crReflection (R := R.toContinuousLinearEquiv) (S := 0) hΩ
    le_rfl hJW hJc hJR hDJ memLpLoc_zero
  rw [eLpNormWkp_succ_eq_of_hasWeakFDerivOn hc.hasWeakFDerivOn,
    eLpNormWkp_succ_eq_of_hasWeakFDerivOn_interior (inter_setOf_im_nonneg_ae_eq_interior Ω) hJW,
    eLpNormWkp_zero, eLpNormWkp_zero, mul_add]
  exact add_le_add (eLpNorm_crReflectionCoeff_le hΩ hp J) (eLpNorm_crReflectionDeriv_le hΩ hp DJ)

omit [CompleteSpace V] in
/-- **The reflected coefficients are Sobolev coefficients with norms at most `2 M`.** Under the
hypotheses of `TauCeti.isSobolevCRCoefficients_crReflection` for an isometry `R`, if
`‖J‖_{W^{1,p}(Ω ∩ {0 ≤ t})} ≤ M` and `‖S‖_{Lᵖ(Ω ∩ {0 ≤ t})} ≤ M`, then the reflected coefficients
are Sobolev coefficients on `Ω` whose norms `‖crReflectionCoeff R J‖_{W^{1,p}(Ω)}` and
`‖crReflectionZeroth R S‖_{Lᵖ(Ω)}` are at most `2 M`. -/
theorem isSobolevCRCoefficients_crReflection_of_le {J S : ℂ → V →L[ℝ] V}
    {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {M : ℝ≥0} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hp : 1 ≤ p)
    (hJW : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) J DJ)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hDJ : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hS : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S)
    (hJM : eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 J ≤ M)
    (hSM : eLpNorm S p (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) ≤ M) :
    IsSobolevCRCoefficients p Ω (crReflectionCoeff R.toContinuousLinearEquiv J)
        (crReflectionDeriv R.toContinuousLinearEquiv DJ)
        (crReflectionZeroth R.toContinuousLinearEquiv S) ∧
      eLpNormWkp p Ω 1 (crReflectionCoeff R.toContinuousLinearEquiv J) ≤ ↑(2 * M) ∧
      eLpNorm (crReflectionZeroth R.toContinuousLinearEquiv S) p (volume.restrict Ω) ≤
        ↑(2 * M) :=
  ⟨isSobolevCRCoefficients_crReflection hΩ hp hJW hJc hJR hDJ hS,
    (eLpNormWkp_crReflectionCoeff_le hΩ hp hJW hJc hJR (hDJ.mono_exponent hp)).trans
      (by push_cast; gcongr),
    (eLpNorm_crReflectionZeroth_le hΩ hp S).trans (by push_cast; gcongr)⟩

omit [CompleteSpace V] in
/-- **From the doubled domain to the half-plane.** Let `Ω` be invariant under conjugation and `R`
an isometry, and write `ξ'`, `η'` for the twisted reflections of `ξ`, `η` by `R`. An estimate
`‖ξ'‖_{W^{1,r}(U)} ≤ C (‖η'‖_{Lʳ(Ω)} + ‖ξ'‖_{L^q(Ω)})` gives
`‖ξ‖_{W^{1,r}(U ∩ {0 ≤ t})} ≤ 2 C (‖η‖_{Lʳ(Ω ∩ {0 ≤ t})} + ‖ξ‖_{L^q(Ω ∩ {0 ≤ t})})`: on
`U ∩ {0 ≤ t}` the reflection is `ξ` off the null axis, and the reflection at most doubles the
norms on the right side. -/
theorem eLpNormWkp_inter_le_of_twistedReflection (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hq : 1 ≤ q) (hr : 1 ≤ r) {C : ℝ≥0} {ξ η : ℂ → V}
    (h : eLpNormWkp r U 1 (twistedReflection (R : V →L[ℝ] V) ξ) ≤
      C * (eLpNorm (twistedReflection (R : V →L[ℝ] V) η) r (volume.restrict Ω) +
        eLpNorm (twistedReflection (R : V →L[ℝ] V) ξ) q (volume.restrict Ω))) :
    eLpNormWkp r (U ∩ {z | 0 ≤ z.im}) 1 ξ ≤
      ↑(2 * C) * (eLpNorm η r (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) +
        eLpNorm ξ q (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))) := by
  have hR (v : V) : ‖(R : V →L[ℝ] V) v‖ ≤ ‖v‖ := (R.norm_map v).le
  have hae : ξ =ᵐ[volume.restrict (U ∩ {z | 0 ≤ z.im})] twistedReflection (R : V →L[ℝ] V) ξ :=
    Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (twistedReflection_ae_eq_restrict _ ξ))
  rw [eLpNormWkp_congr_ae hae]
  refine (eLpNormWkp_mono_set inter_subset_left).trans (h.trans ?_)
  calc _ ≤ ↑C * (2 * eLpNorm η r (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) +
        2 * eLpNorm ξ q (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))) := by
        gcongr
        · exact eLpNorm_twistedReflection_le hΩ hR hr η
        · exact eLpNorm_twistedReflection_le hΩ hR hq ξ
    _ = _ := by push_cast; ring

variable [FiniteDimensional ℝ V] (hR : Function.Involutive R)
include hR

omit [FiniteDimensional ℝ V] in
/-- An interior estimate on `Ω`, applied to the reflected solution and coefficients, gives the
estimate up to the real axis with the constant doubled. -/
private theorem eLpNormWkp_inter_le_of_interior (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ) (hpq : p⁻¹ + q⁻¹ ≤ 1) (hr : 1 ≤ r) {C M : ℝ≥0}
    (hC : ∀ (J S : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (ξ η : ℂ → V),
      IsWeakCRSolution q Ω J DJ S ξ η → IsSobolevCRCoefficients p Ω J DJ S →
      (∀ᵐ z ∂volume.restrict Ω, J z * J z = -1) → eLpNormWkp p Ω 1 J ≤ M →
      eLpNorm S p (volume.restrict Ω) ≤ M → MemLpLoc r Ω η →
      eLpNormWkp r U 1 ξ ≤ C * (eLpNorm η r (volume.restrict Ω) +
        eLpNorm ξ q (volume.restrict Ω)))
    {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}
    (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η)
    (hc : IsSobolevCRCoefficients p Ω (crReflectionCoeff R.toContinuousLinearEquiv J)
      (crReflectionDeriv R.toContinuousLinearEquiv DJ)
      (crReflectionZeroth R.toContinuousLinearEquiv S))
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1)
    (hJM : eLpNormWkp p Ω 1 (crReflectionCoeff R.toContinuousLinearEquiv J) ≤ M)
    (hSM : eLpNorm (crReflectionZeroth R.toContinuousLinearEquiv S) p (volume.restrict Ω) ≤ M)
    (hη : MemLpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η) :
    eLpNormWkp r (U ∩ {z | 0 ≤ z.im}) 1 ξ ≤
      ↑(2 * C) * (eLpNorm η r (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) +
        eLpNorm ξ q (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))) := by
  refine eLpNormWkp_inter_le_of_twistedReflection (R := R) hΩ
    (ENNReal.inv_le_one.1 (le_add_self.trans hpq)) hr (hC _ _ _ _ _ ?_ hc
      (ae_crReflectionCoeff_mul_self hΩ hJ2) hJM hSM (hη.twistedReflection hΩ _))
  exact h.isWeakCRSolution_crReflection hR hΩ hΛ
    ((memLpLoc_crReflectionCoeff_iff hΩ).1 hc.memLpLoc_coeff)
    ((memLpLoc_crReflectionDeriv_iff hΩ).1 hc.memLpLoc_deriv)
    ((memLpLoc_crReflectionZeroth_iff hΩ).1 hc.memLpLoc_zeroth) hpq

/-- **The order-zero estimate up to the real axis** (McDuff–Salamon, Lemma B.4.6 with a totally
real boundary condition). Let `Ω` be invariant under conjugation, `R` an isometric involution of
the finite-dimensional space `V` whose fixed vectors lie in `Λ`, `p > 2`, `1 < r < ∞` and
`1/p + 1/q ≤ 1/r`, let `U` have compact closure in `Ω`, and let `M ≥ 0`. There is a constant `C`
such that for all coefficients `J`, `S` with `J² = -1` almost everywhere on `Ω ∩ {0 ≤ t}` whose
reflections are Sobolev coefficients on `Ω` with `‖crReflectionCoeff R J‖_{W^{1,p}(Ω)} ≤ M` and
`‖crReflectionZeroth R S‖_{Lᵖ(Ω)} ≤ M`, every weak solution `ξ ∈ L^q_loc` up to the real axis of
`∂_s ξ + J ∂_t ξ + S ξ = η` with boundary subspace `Λ` and `η ∈ Lʳ_loc` up to the axis satisfies
`‖ξ‖_{W^{1,r}(U ∩ {0 ≤ t})} ≤ C (‖η‖_{Lʳ(Ω ∩ {0 ≤ t})} + ‖ξ‖_{L^q(Ω ∩ {0 ≤ t})})`. -/
theorem exists_eLpNormWkp_one_le_of_isWeakCRSolutionHalf (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ) (hp : 2 < p) (hpqr : p⁻¹ + q⁻¹ ≤ r⁻¹) (hr : 1 < r)
    (hr_top : r ≠ ⊤) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (J S : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (ξ η : ℂ → V),
      IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η →
      IsSobolevCRCoefficients p Ω (crReflectionCoeff R.toContinuousLinearEquiv J)
        (crReflectionDeriv R.toContinuousLinearEquiv DJ)
        (crReflectionZeroth R.toContinuousLinearEquiv S) →
      (∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1) →
      eLpNormWkp p Ω 1 (crReflectionCoeff R.toContinuousLinearEquiv J) ≤ M →
      eLpNorm (crReflectionZeroth R.toContinuousLinearEquiv S) p (volume.restrict Ω) ≤ M →
      MemLpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η →
      eLpNormWkp r (U ∩ {z | 0 ≤ z.im}) 1 ξ ≤
        C * (eLpNorm η r (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) +
          eLpNorm ξ q (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))) := by
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_one_le_of_isWeakCRSolution (V := V) hp hpqr hr hr_top hUc
    hUΩ M
  exact ⟨2 * C, fun J S DJ ξ η => eLpNormWkp_inter_le_of_interior hR hΩ hΛ
    (hpqr.trans (ENNReal.inv_le_one.2 hr.le)) hr.le hC⟩

/-- **The order-zero estimate up to the real axis for Sobolev coefficients** (McDuff–Salamon,
Lemma B.4.6 with a totally real boundary condition). Under the hypotheses of
`TauCeti.exists_eLpNormWkp_one_le_of_isWeakCRSolutionHalf`, the constant `C` applies to all
coefficients `J`, `S` such that `J` is continuous on `Ω ∩ {0 ≤ t}` with weak derivative `DJ` on
the open upper part and anticommutes with `R` on `Ω ∩ ℝ`, `DJ`, `S` are locally `Lᵖ` up to the
axis, `‖J‖_{W^{1,p}(Ω ∩ {0 ≤ t})} ≤ M` and `‖S‖_{Lᵖ(Ω ∩ {0 ≤ t})} ≤ M`. Then the reflected
coefficients are Sobolev coefficients on `Ω` (`TauCeti.isSobolevCRCoefficients_crReflection`) with
norms at most `2 M` (`TauCeti.eLpNormWkp_crReflectionCoeff_le`,
`TauCeti.eLpNorm_crReflectionZeroth_le`). -/
theorem exists_eLpNormWkp_one_le_of_isWeakCRSolutionHalf_of_hasWeakFDerivOn
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hΛ : ∀ v, R v = v → v ∈ Λ) (hp : 2 < p)
    (hpqr : p⁻¹ + q⁻¹ ≤ r⁻¹) (hr : 1 < r) (hr_top : r ≠ ⊤) (hUc : IsCompact (closure U))
    (hUΩ : closure U ⊆ Ω) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (J S : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (ξ η : ℂ → V),
      IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η →
      HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) J DJ →
      ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) →
      (∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v)) →
      MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ →
      MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S →
      (∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1) →
      eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 J ≤ M →
      eLpNorm S p (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) ≤ M →
      MemLpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η →
      eLpNormWkp r (U ∩ {z | 0 ≤ z.im}) 1 ξ ≤
        C * (eLpNorm η r (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) +
          eLpNorm ξ q (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))) := by
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_one_le_of_isWeakCRSolutionHalf hR hΩ hΛ hp hpqr hr hr_top
    hUc hUΩ (2 * M)
  refine ⟨C, fun J S DJ ξ η h hJW hJc hJR hDJ hS hJ2 hJM hSM => ?_⟩
  obtain ⟨hc, hJM', hSM'⟩ := isSobolevCRCoefficients_crReflection_of_le hΩ
    (one_le_two.trans hp.le) hJW hJc hJR hDJ hS hJM hSM
  exact hC J S DJ ξ η h hc hJ2 hJM' hSM'

end TauCeti
