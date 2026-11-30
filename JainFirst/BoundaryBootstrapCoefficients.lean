/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import JainFirst.BoundaryBootstrapHalfBasic
public import JainFirst.BoundaryBootstrapReflectionBasic
import JainFirst.BoundaryBootstrapTwisted
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import JainFirst.BoundaryBootstrapOdd
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Sobolev.Local.Reflection

/-!
# Reflection of weak half-plane Cauchy–Riemann equations

An isometric involution reflects both the coefficients and the solution. The
anticommutation condition along the real edge makes the reflected principal
coefficient a first-order Sobolev coefficient on the doubled domain. Testing with
the sum of a field and its reflection proves the doubled weak equation.

Selected from Tau Ceti's rough-coefficient half-plane reflection theorem.
-/

public noncomputable section

/-- An involutive isometry is self-adjoint for the real inner product. -/
private theorem LinearIsometryEquiv.inner_map_left_eq_of_involutive
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : V ≃ₗᵢ[ℝ] V} (hR : Function.Involutive R) (v w : V) :
    inner ℝ (R v) w = inner ℝ v (R w) := by
  rw [R.inner_map_eq_flip, R.symm_apply_eq.2 (hR w).symm]

open MeasureTheory TopologicalSpace Complex Set Filter
open scoped InnerProductSpace ContDiff Distributions ENNReal ComplexConjugate

namespace TestFunction

open Complex MeasureTheory TopologicalSpace Set
open scoped Distributions ComplexConjugate

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens ℂ}

private theorem mapsTo_conjLIE (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) :
    MapsTo (conjLIE.toContinuousLinearEquiv : ℂ → ℂ) Ω Ω := fun z hz ↦ by
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, conjLIE_apply]
  exact hΩ hz

/-- Compose a test function with conjugation using the pinned linear transport. -/
private def compConj (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) : 𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F) :=
  conjLIE.toContinuousLinearEquiv.transportTestFunction (mapsTo_conjLIE hΩ)

@[simp]
private theorem compConj_apply (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (φ : 𝓓(Ω, F)) (z : ℂ) :
    compConj hΩ φ z = φ (conj z) := by
  rw [compConj, ContinuousLinearEquiv.transportTestFunction_apply,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm, conjLIE_symm,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, conjLIE_apply]

private theorem fderiv_compConj_apply (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (φ : 𝓓(Ω, F)) (z v : ℂ) :
    fderiv ℝ (compConj hΩ φ : ℂ → F) z v = fderiv ℝ (φ : ℂ → F) (conj z) (conj v) := by
  simp only [compConj, ContinuousLinearEquiv.fderiv_transportTestFunction,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, conjLIE_symm, conjLIE_apply]

end TestFunction

namespace TauCeti

/-! ### Reflected coefficients -/

section Coefficients

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {R : W ≃L[ℝ] W}
  {J S : ℂ → W →L[ℝ] W} {DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W}

/-- The **reflection of the leading coefficient** across the real axis by `R`: the twisted
reflection (`TauCeti.twistedReflection`) of `J` by `M ↦ -R M R⁻¹`, so `J` above the axis and
`-R J(conj z) R⁻¹` below it. Then `∂_s + J' ∂_t`, for this reflected coefficient `J'`, maps
fields reflected by `R` to fields reflected by `R`. -/
def crReflectionCoeff (R : W ≃L[ℝ] W) (J : ℂ → W →L[ℝ] W) : ℂ → W →L[ℝ] W :=
  twistedReflection (-(R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
    (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W)) J

/-- The **reflection of the derivative of the leading coefficient**: the twisted reflection of
`DJ` by `D ↦ (h ↦ -R D(conj h) R⁻¹)`, the derivative of `TauCeti.crReflectionCoeff R J` below the
axis when `DJ` is that of `J`. -/
def crReflectionDeriv (R : W ≃L[ℝ] W) (DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W) :
    ℂ → ℂ →L[ℝ] W →L[ℝ] W :=
  twistedReflection (-((ContinuousLinearMap.compL ℝ ℂ (W →L[ℝ] W) (W →L[ℝ] W)
    (R.conjContinuousAlgEquiv.toContinuousLinearEquiv : (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W)).comp
      ((ContinuousLinearMap.compL ℝ ℂ ℂ (W →L[ℝ] W)).flip (conjCLE : ℂ →L[ℝ] ℂ)))) DJ

/-- The **reflection of the zeroth-order coefficient**: the twisted reflection of `S` by
`M ↦ R M R⁻¹`. -/
def crReflectionZeroth (R : W ≃L[ℝ] W) (S : ℂ → W →L[ℝ] W) : ℂ → W →L[ℝ] W :=
  twistedReflection (R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
    (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W) S

/-- `TauCeti.crReflectionCoeff` as a twisted reflection. -/
theorem crReflectionCoeff_def (R : W ≃L[ℝ] W) (J : ℂ → W →L[ℝ] W) :
    crReflectionCoeff R J = twistedReflection (-(R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
      (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W)) J :=
  (rfl)

/-- `TauCeti.crReflectionDeriv` as a twisted reflection. -/
theorem crReflectionDeriv_def (R : W ≃L[ℝ] W) (DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W) :
    crReflectionDeriv R DJ = twistedReflection (-((ContinuousLinearMap.compL ℝ ℂ (W →L[ℝ] W)
      (W →L[ℝ] W) (R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
        (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W)).comp
        ((ContinuousLinearMap.compL ℝ ℂ ℂ (W →L[ℝ] W)).flip (conjCLE : ℂ →L[ℝ] ℂ)))) DJ :=
  (rfl)

/-- `TauCeti.crReflectionZeroth` as a twisted reflection. -/
theorem crReflectionZeroth_def (R : W ≃L[ℝ] W) (S : ℂ → W →L[ℝ] W) :
    crReflectionZeroth R S = twistedReflection (R.conjContinuousAlgEquiv.toContinuousLinearEquiv :
      (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W) S :=
  (rfl)

variable {z : ℂ}

/-- The reflected principal coefficient vanishes on the real axis. -/
@[simp]
theorem crReflectionCoeff_of_im_eq_zero (hz : z.im = 0) : crReflectionCoeff R J z = 0 := by
  rw [crReflectionCoeff_def, twistedReflection_of_im_eq_zero hz]

/-- The reflected derivative field vanishes on the real axis. -/
@[simp]
theorem crReflectionDeriv_of_im_eq_zero (hz : z.im = 0) : crReflectionDeriv R DJ z = 0 := by
  rw [crReflectionDeriv_def, twistedReflection_of_im_eq_zero hz]

/-- The reflected zeroth-order field vanishes on the real axis. -/
@[simp]
theorem crReflectionZeroth_of_im_eq_zero (hz : z.im = 0) : crReflectionZeroth R S z = 0 := by
  rw [crReflectionZeroth_def, twistedReflection_of_im_eq_zero hz]

/-- The reflected principal coefficient agrees with the original above the edge. -/
@[simp]
theorem crReflectionCoeff_of_im_pos (hz : 0 < z.im) : crReflectionCoeff R J z = J z :=
  twistedReflection_of_im_pos hz

/-- Below the edge, the principal coefficient is the negative conjugate by `R`. -/
@[simp]
theorem crReflectionCoeff_apply_of_im_neg (hz : z.im < 0) (v : W) :
    crReflectionCoeff R J z v = -R (J (conj z) (R.symm v)) := by
  simp [crReflectionCoeff, twistedReflection_of_im_neg hz]

/-- The reflected derivative agrees with the original above the edge. -/
@[simp]
theorem crReflectionDeriv_of_im_pos (hz : 0 < z.im) : crReflectionDeriv R DJ z = DJ z :=
  twistedReflection_of_im_pos hz

/-- Below the edge, reflection conjugates both the source direction and target operator. -/
@[simp]
theorem crReflectionDeriv_apply_of_im_neg (hz : z.im < 0) (h : ℂ) (v : W) :
    crReflectionDeriv R DJ z h v = -R (DJ (conj z) (conj h) (R.symm v)) := by
  simp [crReflectionDeriv, twistedReflection_of_im_neg hz]

/-- The reflected zeroth-order field agrees with the original above the edge. -/
@[simp]
theorem crReflectionZeroth_of_im_pos (hz : 0 < z.im) : crReflectionZeroth R S z = S z :=
  twistedReflection_of_im_pos hz

/-- Below the edge, the zeroth-order field is conjugated by `R`. -/
@[simp]
theorem crReflectionZeroth_apply_of_im_neg (hz : z.im < 0) (v : W) :
    crReflectionZeroth R S z v = R (S (conj z) (R.symm v)) := by
  simp [crReflectionZeroth, twistedReflection_of_im_neg hz]

/-- Below the axis the reflected coefficient squares to `-1` where `J` does at the conjugate
point: `(R J R⁻¹)² = R J² R⁻¹`. -/
theorem crReflectionCoeff_mul_self_of_im_neg (hz : z.im < 0)
    (hJ : J (conj z) * J (conj z) = -1) :
    crReflectionCoeff R J z * crReflectionCoeff R J z = -1 := by
  ext v
  have h := congrArg (fun M : W →L[ℝ] W => M (R.symm v)) hJ
  simp only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] at h
  simp [crReflectionCoeff_apply_of_im_neg hz, h]

/-- The reflection of the zero derivative field is zero. -/
@[simp]
theorem crReflectionDeriv_zero : crReflectionDeriv R (0 : ℂ → ℂ →L[ℝ] W →L[ℝ] W) = 0 :=
  twistedReflection_zero_right _

/-- The reflection of the zero zeroth-order coefficient is zero. -/
@[simp]
theorem crReflectionZeroth_zero : crReflectionZeroth R (0 : ℂ → W →L[ℝ] W) = 0 :=
  twistedReflection_zero_right _

/-- The reflection of a sum of zeroth-order coefficients is the sum of their reflections. -/
theorem crReflectionZeroth_add (R : W ≃L[ℝ] W) (S M : ℂ → W →L[ℝ] W) :
    crReflectionZeroth R (S + M) = crReflectionZeroth R S + crReflectionZeroth R M := by
  simp only [crReflectionZeroth_def]
  exact twistedReflection_add _ S M

end Coefficients

/-! ### Local `Lᵖ` bounds on the doubled domain -/

section Integrability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {f : ℂ → F}

/-- A map whose twisted reflection is locally `Lᵖ` on `U` is locally `Lᵖ` up to the real axis on
`U`: the two agree off the null real axis. -/
theorem MemLpLoc.of_twistedReflection {U : Set ℂ} {L : F →L[ℝ] F}
    (hf : MemLpLoc p U (TauCeti.twistedReflection L f)) :
    MemLpLoc p (U ∩ {z | 0 ≤ z.im}) f :=
  (hf.mono_set inter_subset_left).congr_ae
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right (twistedReflection_ae_eq_restrict L f))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {R : W ≃L[ℝ] W}
  {J S : ℂ → W →L[ℝ] W} {DJ : ℂ → ℂ →L[ℝ] W →L[ℝ] W} {U : Set ℂ}

/-- Local `Lᵖ` bounds pass between `J` up to the axis and its reflection on the doubled domain. -/
theorem memLpLoc_crReflectionCoeff_iff (hU : MapsTo (starRingEnd ℂ) U U) :
    MemLpLoc p U (crReflectionCoeff R J) ↔ MemLpLoc p (U ∩ {z | 0 ≤ z.im}) J := by
  rw [crReflectionCoeff_def]
  exact ⟨MemLpLoc.of_twistedReflection, fun h => h.twistedReflection hU _⟩

/-- Local `Lᵖ` bounds pass between `DJ` up to the axis and its reflection on the doubled
domain. -/
theorem memLpLoc_crReflectionDeriv_iff (hU : MapsTo (starRingEnd ℂ) U U) :
    MemLpLoc p U (crReflectionDeriv R DJ) ↔ MemLpLoc p (U ∩ {z | 0 ≤ z.im}) DJ := by
  rw [crReflectionDeriv_def]
  exact ⟨MemLpLoc.of_twistedReflection, fun h => h.twistedReflection hU _⟩

/-- Local `Lᵖ` bounds pass between `S` up to the axis and its reflection on the doubled domain. -/
theorem memLpLoc_crReflectionZeroth_iff (hU : MapsTo (starRingEnd ℂ) U U) :
    MemLpLoc p U (crReflectionZeroth R S) ↔ MemLpLoc p (U ∩ {z | 0 ≤ z.im}) S := by
  rw [crReflectionZeroth_def]
  exact ⟨MemLpLoc.of_twistedReflection, fun h => h.twistedReflection hU _⟩

end Integrability

/-! ### Sobolev coefficients on the doubled domain -/

section SobolevCoefficients

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Opens ℂ} {p : ℝ≥0∞}
  {R : V ≃L[ℝ] V} {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}

/-- **The reflected coefficients are Sobolev coefficients.** Let `Ω` be invariant under
conjugation and `1 ≤ p`. Let `J` be continuous on `Ω ∩ {0 ≤ t}` with weak derivative `DJ` on the
open upper part, and suppose `J(s)` anticommutes with `R` for `s ∈ Ω ∩ ℝ` (for `R = conj` on `ℂⁿ`,
this holds for `J(s) = i`). If `DJ` and `S` are locally `Lᵖ` up to the real axis, then the
reflected coefficients are Sobolev coefficients on all of `Ω`.

The boundary condition says that `J` agrees on the axis with its image `-R J R⁻¹` under the
reflection, which is what makes the reflected `J` weakly differentiable across the axis
(`TauCeti.HasWeakFDerivOn.twistedReflection`). -/
theorem isSobolevCRCoefficients_crReflection (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hp : 1 ≤ p)
    (hJW : HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) J DJ)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hDJ : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hS : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S) :
    IsSobolevCRCoefficients p Ω (crReflectionCoeff R J) (crReflectionDeriv R DJ)
      (crReflectionZeroth R S) := by
  have h := hJW.twistedReflection (fun z hz _ => hΩ hz)
    (-(R.conjContinuousAlgEquiv.toContinuousLinearEquiv : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V)) hJc
    (fun x hx => by ext v; simp [hJR x hx]) (hDJ.mono_exponent hp)
  refine ⟨?_, (memLpLoc_crReflectionCoeff_iff hΩ).2 hJc.memLpLoc,
    (memLpLoc_crReflectionDeriv_iff hΩ).2 hDJ, (memLpLoc_crReflectionZeroth_iff hΩ).2 hS⟩
  rw [crReflectionCoeff_def, crReflectionDeriv_def]
  rwa [map_neg, ContinuousLinearMap.neg_comp] at h

end SobolevCoefficients



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Ω : Opens ℂ} {Λ : Submodule ℝ V} {p q r : ℝ≥0∞} {R : V ≃ₗᵢ[ℝ] V}
  {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}

variable [CompleteSpace V]

/-- **The reflected coefficient squares to `-1`.** If `J² = -1` almost everywhere on
`Ω ∩ {0 ≤ t}` for a conjugation-invariant `Ω`, then the reflected coefficient squares to `-1`
almost everywhere on `Ω`: below the axis it squares to `R J² R⁻¹ = -1`. -/
theorem ae_crReflectionCoeff_mul_self {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R : W ≃L[ℝ] W} {J : ℂ → W →L[ℝ] W} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hJ2 : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1) :
    ∀ᵐ z ∂volume.restrict Ω, crReflectionCoeff R J z * crReflectionCoeff R J z = -1 := by
  have hJ2' : ∀ᵐ z ∂volume, z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} → J z * J z = -1 :=
    (ae_restrict_iff' (Ω.isOpen.measurableSet.inter
      (measurableSet_le measurable_const measurable_im))).1 hJ2
  have hJ2c := conjLIE.measurePreserving.quasiMeasurePreserving.ae hJ2'
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
  filter_upwards [hJ2', hJ2c, Complex.ae_im_ne_zero]
    with z hz hzc hz0 hzΩ
  rcases lt_or_gt_of_ne hz0 with h0 | h0
  · have hJz := hzc ⟨hΩ hzΩ, by simpa using h0.le⟩
    simp only [conjLIE_apply] at hJz
    exact crReflectionCoeff_mul_self_of_im_neg h0 hJz
  · rw [crReflectionCoeff_of_im_pos h0]
    exact hz ⟨hzΩ, h0.le⟩

/-! ### The reflection theorem -/

private theorem integrable_inner_crFormalAdjoint_of_memLpLoc
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {Ω : Opens ℂ} {p q : ENNReal} {J S : ℂ → V →L[ℝ] V}
    {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ : ℂ → V}
    (hJ : MemLpLoc p Ω J) (hDJ : MemLpLoc p Ω DJ) (hS : MemLpLoc p Ω S)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hξ : MemLpLoc q Ω ξ) (φ : 𝓓(Ω, V)) :
    Integrable (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) := by
  have hloc := Ω.isOpen.isLocallyClosed
  have h₁ := φ.integrable_inner_fderiv
    (hξ.locallyIntegrableOn (ENNReal.inv_le_one.1 (le_add_self.trans hpq)) hloc) 1
  have h₂ := φ.integrable_inner_fderiv (hJ.locallyIntegrableOn_clm_apply hξ hpq hloc) I
  have h₃ := φ.integrable_inner
    ((hDJ.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) I)).locallyIntegrableOn_clm_apply
      hξ hpq hloc)
  have h₄ := φ.integrable_inner (hS.locallyIntegrableOn_clm_apply hξ hpq hloc)
  simp only [inner_crFormalAdjoint]
  exact ((h₁.neg.sub h₂).sub h₃).add h₄

section Reflection

variable (hR : Function.Involutive R)
include hR

/-- The test function `z ↦ R φ(conj z)` on a conjugation-invariant open set. -/
private def reflectTest (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (φ : 𝓓(Ω, V)) : 𝓓(Ω, V) :=
  TestFunction.postcompCLM (R.toContinuousLinearEquiv : V →L[ℝ] V) (TestFunction.compConj hΩ φ)

omit [CompleteSpace V] hR in
private theorem reflectTest_apply (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (φ : 𝓓(Ω, V)) (z : ℂ) :
    (reflectTest (R := R) hΩ φ : ℂ → V) z = R ((φ : ℂ → V) (conj z)) := by
  simp [reflectTest]

omit [CompleteSpace V] hR in
private theorem fderiv_reflectTest (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (φ : 𝓓(Ω, V)) (z v : ℂ) :
    fderiv ℝ (reflectTest (R := R) hΩ φ : ℂ → V) z v =
      R (fderiv ℝ (φ : ℂ → V) (conj z) (conj v)) := by
  have hφ := (TestFunction.compConj hΩ φ).contDiff.differentiable (by simp) z
  have h : (reflectTest (R := R) hΩ φ : ℂ → V) =
      (R.toContinuousLinearEquiv : V →L[ℝ] V) ∘ (TestFunction.compConj hΩ φ : ℂ → V) := by
    simp [reflectTest]
  rw [h, fderiv_comp z (ContinuousLinearMap.differentiableAt _) hφ, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, TestFunction.fderiv_compConj_apply]
  simp

/-- **The pointwise reflection identity.** At a point `z` of the open upper half-plane, the
doubled pairing at `z` and at `conj z` adds up to the pairing of the formal adjoint of
`φ + R φ(conj ·)` with `ξ` at `z`. -/
private theorem inner_crFormalAdjoint_crReflection_add (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (φ : 𝓓(Ω, V)) {z : ℂ} (hz : 0 < z.im) :
    ⟪crFormalAdjoint (crReflectionCoeff R.toContinuousLinearEquiv J)
        (crReflectionDeriv R.toContinuousLinearEquiv DJ)
        (crReflectionZeroth R.toContinuousLinearEquiv S) φ z,
        twistedReflection (R : V →L[ℝ] V) ξ z⟫_ℝ +
      ⟪crFormalAdjoint (crReflectionCoeff R.toContinuousLinearEquiv J)
        (crReflectionDeriv R.toContinuousLinearEquiv DJ)
        (crReflectionZeroth R.toContinuousLinearEquiv S) φ (conj z),
        twistedReflection (R : V →L[ℝ] V) ξ (conj z)⟫_ℝ =
      ⟪crFormalAdjoint J DJ S (φ + reflectTest (R := R) hΩ φ : 𝓓(Ω, V)) z, ξ z⟫_ℝ := by
  have hz' : (conj z).im < 0 := by simpa using hz
  have hd (v : ℂ) : fderiv ℝ ((φ + reflectTest (R := R) hΩ φ : 𝓓(Ω, V)) : ℂ → V) z v =
      fderiv ℝ (φ : ℂ → V) z v + R (fderiv ℝ (φ : ℂ → V) (conj z) (conj v)) := by
    rw [FunLike.coe_add, fderiv_add (φ.contDiff.differentiable (by simp) z)
      ((reflectTest hΩ φ).contDiff.differentiable (by simp) z),
      add_apply, fderiv_reflectTest]
  rw [inner_crFormalAdjoint, inner_crFormalAdjoint, inner_crFormalAdjoint, hd, hd]
  -- Evaluate every reflection: the goal becomes a linear identity between inner products of
  -- `φ`, its derivatives at `z` and `conj z`, their images under `R`, and `ξ z`, `J z (ξ z)`,
  -- `DJ z I (ξ z)`, `S z (ξ z)`, in which `R` sits on either side of `⟪·, ·⟫`.
  simp only [twistedReflection_of_im_pos hz, crReflectionCoeff_of_im_pos hz,
    crReflectionDeriv_of_im_pos hz, crReflectionZeroth_of_im_pos hz,
    twistedReflection_of_im_neg hz', RingHomCompTriple.comp_apply, RingHom.id_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    crReflectionCoeff_apply_of_im_neg hz', LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    R.symm_apply_eq.2 (hR _).symm, inner_neg_right, sub_neg_eq_add,
    crReflectionDeriv_apply_of_im_neg hz', conj_I, map_neg, neg_apply, neg_neg,
    crReflectionZeroth_apply_of_im_neg hz', map_one, inner_add_left, neg_add_rev, inner_neg_left,
    add_apply, reflectTest_apply]
  -- Move every `R` to the left slot (`R` is self-adjoint); then both sides agree term by term.
  simp only [← LinearIsometryEquiv.inner_map_left_eq_of_involutive hR, hR _]
  ring

/-- **Order-zero reflection for rough Cauchy–Riemann equations.** Let `Ω`
be invariant under conjugation, `R` an isometric involution of `V` whose fixed vectors lie in
the boundary subspace `Λ`, and `J`, `DJ`, `S` locally `Lᵖ` up to the real axis with
`1/p + 1/q ≤ 1`. If `ξ` is a weak solution up to the real axis of `∂_s ξ + J ∂_t ξ + S ξ = η`
with boundary subspace `Λ`, then its twisted reflection `TauCeti.twistedReflection R ξ` is a weak
solution on
all of `Ω` of the equation with reflected coefficients and right-hand side. -/
theorem IsWeakCRSolutionHalf.isWeakCRSolution_crReflection
    (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ) (hJ : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J)
    (hDJ : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) DJ)
    (hS : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) S) (hpq : p⁻¹ + q⁻¹ ≤ 1) :
    IsWeakCRSolution q Ω (crReflectionCoeff R.toContinuousLinearEquiv J)
      (crReflectionDeriv R.toContinuousLinearEquiv DJ)
      (crReflectionZeroth R.toContinuousLinearEquiv S)
      (twistedReflection (R : V →L[ℝ] V) ξ) (twistedReflection (R : V →L[ℝ] V) η) := by
  have hH : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const measurable_im
  have hξ := h.memLpLoc.twistedReflection hΩ (R : V →L[ℝ] V)
  have hη := locallyIntegrableOn_twistedReflection (fun _ hz => hΩ hz) (R : V →L[ℝ] V)
    h.locallyIntegrableOn
  have hint (φ : 𝓓(Ω, V)) := integrable_inner_crFormalAdjoint_of_memLpLoc
    ((memLpLoc_crReflectionCoeff_iff (R := R.toContinuousLinearEquiv) hΩ).2 hJ)
    ((memLpLoc_crReflectionDeriv_iff (R := R.toContinuousLinearEquiv) hΩ).2 hDJ)
    ((memLpLoc_crReflectionZeroth_iff (R := R.toContinuousLinearEquiv) hΩ).2 hS) hpq hξ φ
  refine isWeakCRSolution_iff.2 ⟨hξ, hη, fun φ => ⟨hint φ, ?_⟩⟩
  -- `φ + R φ(conj ·)` takes values in the fixed space of `R` on the real axis.
  have hψΛ (s : ℝ) : ((φ + reflectTest (R := R) hΩ φ : 𝓓(Ω, V)) : ℂ → V) s ∈ Λ := by
    refine hΛ _ ?_
    simp only [FunLike.coe_add, Pi.add_apply, reflectTest_apply, conj_ofReal, map_add, hR _]
    exact add_comm _ _
  rw [Complex.integral_eq_setIntegral_add_comp_conj (hint φ),
    Complex.integral_eq_setIntegral_add_comp_conj (φ.integrable_inner hη),
    setIntegral_congr_fun hH fun z hz => inner_crFormalAdjoint_crReflection_add hR hΩ φ hz,
    h.setIntegral_inner_crFormalAdjoint _ hψΛ]
  refine setIntegral_congr_fun hH fun z hz => ?_
  have hz0 : 0 < z.im := hz.out
  have hz' : (conj z).im < 0 := by simpa using hz0
  simp [reflectTest_apply, twistedReflection_of_im_pos hz0, twistedReflection_of_im_neg hz',
    inner_add_left, LinearIsometryEquiv.inner_map_left_eq_of_involutive hR]

/-! ### Regularity up to the boundary -/


end Reflection

end TauCeti
