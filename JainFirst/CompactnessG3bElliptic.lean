/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Weak
public import TauCeti.Analysis.Sobolev.Local.Multiplication.Higher
import JainFirst.CompactnessG3bWeakTestField
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Complex.Wirtinger.DivergenceLaplace
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
import TauCeti.Analysis.Sobolev.Local.Norm
import TauCeti.Analysis.Sobolev.Local.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Interior regularity of linear Cauchy–Riemann equations

A real Cauchy–Riemann equation with a complex structure in `W^{1,p}_loc` for `p > 2` is
converted to a divergence-form Laplace equation. The first-order estimate and planar
Sobolev embedding bring the weak solution up to the desired integrability exponent.
Differentiating the weak equation in the imaginary direction and recovering the real
derivative from the equation give the higher-order estimate.

The proofs are adapted from Tau Ceti's `Analysis.Complex.CauchyRiemann.RoughCoefficients`.
The mathematical reference is McDuff–Salamon, *J-holomorphic Curves and Symplectic
Topology*, second edition, Appendix B.4, Proposition B.4.9.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

private theorem memLp_of_vanishes_off_tsupport {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Zero G] {p : ℝ≥0∞} {Ω : Opens ℂ}
    {f : ℂ → F} {g : ℂ → G} (hf : TauCeti.MemLpLoc p Ω f)
    (hg : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω)
    (hzero : ∀ z ∉ tsupport g, f z = 0) : MemLp f p volume := by
  have hLp := TauCeti.memLpLoc_iff.1 hf _ hgΩ hg.isCompact
  have hind : (tsupport g).indicator f = f :=
    indicator_eq_self.2 fun z hz => by
      by_contra hnot
      exact hz (hzero z hnot)
  rw [← hind]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport _).measurableSet.nullMeasurableSet).2 hLp

private theorem TauCeti.MemLpLoc.clm_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {U : Set ℂ} {A : ℂ → V →L[ℝ] V} {f : ℂ → V}
    (hA : TauCeti.MemLpLoc p U A) (hf : TauCeti.MemLpLoc q U f) :
    TauCeti.MemLpLoc r U (fun z ↦ A z (f z)) :=
  TauCeti.memLpLoc_iff.2 fun K hKU hK ↦
    (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).memLp_of_bilin r
      (TauCeti.memLpLoc_iff.1 hA K hKU hK) (TauCeti.memLpLoc_iff.1 hf K hKU hK)

/-! ## Testing the weak equation and gaining one derivative -/

section

open MeasureTheory TopologicalSpace Complex Set Metric Filter
open scoped InnerProductSpace ContDiff Distributions ENNReal Convolution Topology
open Laplacian LineDeriv

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {p q s : ℝ≥0∞}
  {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}

omit [CompleteSpace V] in
private theorem IsSobolevCRCoefficients.memLpLoc_deriv_apply
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (c : ℂ) : MemLpLoc p Ω (fun z => DJ z c) :=
  hc.memLpLoc_deriv.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) c)

private theorem IsSobolevCRCoefficients.integral_inner_crFormalAdjoint_eq_terms
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hξ : MemLpLoc q Ω ξ) (φ : 𝓓(Ω, V)) :
    ∫ z, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ =
      -(∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1, ξ z⟫_ℝ) -
        (∫ z, ⟪fderiv ℝ (φ : ℂ → V) z I, J z (ξ z)⟫_ℝ) -
        (∫ z, ⟪(φ : ℂ → V) z, DJ z I (ξ z)⟫_ℝ) + ∫ z, ⟪(φ : ℂ → V) z, S z (ξ z)⟫_ℝ := by
  have hloc := Ω.isOpen.isLocallyClosed
  have h₁ := φ.integrable_inner_fderiv
    (hξ.locallyIntegrableOn (ENNReal.inv_le_one.1 (le_add_self.trans hpq)) hloc) 1
  have h₂ := φ.integrable_inner_fderiv
    (hc.memLpLoc_coeff.locallyIntegrableOn_clm_apply hξ hpq hloc) I
  have h₃ := φ.integrable_inner
    ((hc.memLpLoc_deriv_apply I).locallyIntegrableOn_clm_apply hξ hpq hloc)
  have h₄ := φ.integrable_inner (hc.memLpLoc_zeroth.locallyIntegrableOn_clm_apply hξ hpq hloc)
  simp only [inner_crFormalAdjoint]
  rw [integral_add _ h₄, integral_sub _ h₃, integral_sub _ h₂, integral_neg]
  exacts [h₁.neg, h₁.neg.sub h₂, (h₁.neg.sub h₂).sub h₃]

/-! ### Mollifying a Sobolev test field -/

section TestField

variable {ψ : ℂ → V} {Dψ : ℂ → ℂ →L[ℝ] V}

omit [CompleteSpace V] in
/-- The weak equation tested against `ψ` localizes: since `Dψ` vanishes almost everywhere on `Ω`
where `ψ` does, an identity between integrals over a set `K' ⊆ Ω` containing the support of `ψ`
is the same identity over `Ω`. -/
private theorem integral_inner_eq_of_setIntegral_eq (hψ : HasWeakFDerivOn volume Ω ψ Dψ)
    {K' : Set ℂ} (hK'Ω : K' ⊆ Ω) (hKK' : tsupport ψ ⊆ K')
    (h1 : IntegrableOn (fun z => ⟪Dψ z 1, ξ z⟫_ℝ) K')
    (h2 : IntegrableOn (fun z => ⟪Dψ z I, J z (ξ z)⟫_ℝ) K')
    (h3 : IntegrableOn (fun z => ⟪ψ z, DJ z I (ξ z)⟫_ℝ) K')
    (h4 : IntegrableOn (fun z => ⟪ψ z, S z (ξ z)⟫_ℝ) K')
    (hkey : -(∫ z in K', ⟪Dψ z 1, ξ z⟫_ℝ) - (∫ z in K', ⟪Dψ z I, J z (ξ z)⟫_ℝ) -
      (∫ z in K', ⟪ψ z, DJ z I (ξ z)⟫_ℝ) + (∫ z in K', ⟪ψ z, S z (ξ z)⟫_ℝ) =
        ∫ z in K', ⟪ψ z, η z⟫_ℝ) :
    IntegrableOn (fun z => -⟪Dψ z 1, ξ z⟫_ℝ - ⟪Dψ z I, J z (ξ z)⟫_ℝ -
        ⟪ψ z, DJ z I (ξ z)⟫_ℝ + ⟪ψ z, S z (ξ z)⟫_ℝ) Ω ∧
      ∫ z in Ω, (-⟪Dψ z 1, ξ z⟫_ℝ - ⟪Dψ z I, J z (ξ z)⟫_ℝ -
        ⟪ψ z, DJ z I (ξ z)⟫_ℝ + ⟪ψ z, S z (ξ z)⟫_ℝ) = ∫ z in Ω, ⟪ψ z, η z⟫_ℝ := by
  have hDψ0 := hψ.ae_apply_eq_zero_of_notMem_tsupport
  have hP0 : ∀ᵐ z ∂volume, z ∈ (Ω : Set ℂ) \ K' → -⟪Dψ z 1, ξ z⟫_ℝ -
      ⟪Dψ z I, J z (ξ z)⟫_ℝ - ⟪ψ z, DJ z I (ξ z)⟫_ℝ + ⟪ψ z, S z (ξ z)⟫_ℝ = 0 := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 ((hDψ0 1).and (hDψ0 I))]
      with z hz hzΩ
    have hzK : z ∉ tsupport ψ := fun h' => hzΩ.2 (hKK' h')
    obtain ⟨h1, hI⟩ := hz hzΩ.1
    simp [h1 hzK, hI hzK, image_eq_zero_of_notMem_tsupport hzK]
  have hψη0 : ∀ᵐ z ∂volume, z ∈ (Ω : Set ℂ) \ K' → ⟪ψ z, η z⟫_ℝ = 0 :=
    .of_forall fun z hz => by simp [image_eq_zero_of_notMem_tsupport fun h' => hz.2 (hKK' h')]
  have hΩm : NullMeasurableSet (Ω : Set ℂ) := Ω.isOpen.measurableSet.nullMeasurableSet
  refine ⟨((((h1.neg).sub h2).sub h3).add h4).of_ae_sdiff_eq_zero hΩm hP0, ?_⟩
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩm hK'Ω hP0,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩm hK'Ω hψη0, ← hkey,
    integral_add _ h4, integral_sub _ h3, integral_sub _ h2, integral_neg]
  exacts [h1.neg, h1.neg.sub h2, (h1.neg.sub h2).sub h3]

end TestField

/-- **The weak equation for Sobolev test fields.** Let `ξ` be a weak solution of
`∂_s ξ + J ∂_t ξ + S ξ = η` on `Ω` with Sobolev coefficients, `1/p + 1/q ≤ 1`, and `J` locally
bounded on `Ω`. Then the weak equation also holds against every bounded compactly supported test
field `ψ` with support in `Ω` and a weak derivative `Dψ ∈ Lˢ(Ω)`, `1/s + 1/q ≤ 1`, in place of
the classical derivative of a smooth test function: the pairing
`⟪D* ψ, ξ⟫ = -⟪∂_s ψ, ξ⟫ - ⟪∂_t ψ, J ξ⟫ - ⟪ψ, (∂_t J) ξ⟫ + ⟪ψ, S ξ⟫` is integrable on `Ω` with
integral `∫_Ω ⟪ψ, η⟫`. -/
private theorem IsWeakCRSolution.integral_inner_eq_of_hasWeakFDerivOn
    (h : IsWeakCRSolution q Ω J DJ S ξ η) (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hJ : MemLpLoc ⊤ Ω J) {ψ : ℂ → V} {Dψ : ℂ → ℂ →L[ℝ] V}
    (hψ : HasWeakFDerivOn volume Ω ψ Dψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψb : MemLp ψ ⊤) (hDψ : MemLp Dψ s (volume.restrict Ω)) (hsq : s⁻¹ + q⁻¹ ≤ 1) :
    IntegrableOn (fun z => -⟪Dψ z 1, ξ z⟫_ℝ - ⟪Dψ z I, J z (ξ z)⟫_ℝ -
        ⟪ψ z, DJ z I (ξ z)⟫_ℝ + ⟪ψ z, S z (ξ z)⟫_ℝ) Ω ∧
      ∫ z in Ω, (-⟪Dψ z 1, ξ z⟫_ℝ - ⟪Dψ z I, J z (ξ z)⟫_ℝ -
        ⟪ψ z, DJ z I (ξ z)⟫_ℝ + ⟪ψ z, S z (ξ z)⟫_ℝ) = ∫ z in Ω, ⟪ψ z, η z⟫_ℝ := by
  have hs1 : 1 ≤ s := ENNReal.inv_le_one.1 (le_self_add.trans hsq)
  have : Fact (1 ≤ s) := ⟨hs1⟩
  -- Mollifications `φ n` of `ψ`, supported in a compact set `K' ⊆ Ω` containing its support.
  obtain ⟨K', hK'c, hK'm, hK'Ω, hψK', ρ, φ, hρ, hφ, hφs, hderiv⟩ :=
    hψ.exists_seq_testFunction_convolution_normed hψc hψΩ hψb le_top hDψ hs1
  have hs'q : s.conjExponent ≤ q := ENNReal.inv_le_inv.1 <|
    (ENNReal.add_le_add_iff_left (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hs1).ne')).1 <|
      hsq.trans (ENNReal.HolderConjugate.inv_add_inv_eq_one s s.conjExponent).ge
  have : IsFiniteMeasure (volume.restrict K') :=
    isFiniteMeasure_restrict.2 hK'c.measure_lt_top.ne
  -- The fields paired with `ψ` and its derivative, on `K'`.
  have hξK : MemLp ξ q (volume.restrict K') := memLpLoc_iff.1 h.memLpLoc K' hK'Ω hK'c
  have hJξK : MemLp (fun z => J z (ξ z)) q (volume.restrict K') :=
    memLpLoc_iff.1 (hJ.clm_apply h.memLpLoc) K' hK'Ω hK'c
  have hint : ∀ {A : ℂ → V →L[ℝ] V}, MemLpLoc p Ω A → IntegrableOn (fun z => A z (ξ z)) K' :=
    fun hA => (hA.locallyIntegrableOn_clm_apply h.memLpLoc hpq
      Ω.isOpen.isLocallyClosed).integrableOn_compact_subset hK'Ω hK'c
  have hDJξ : IntegrableOn (fun z => DJ z I (ξ z)) K' :=
    hint (hc.memLpLoc_deriv.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) I))
  have hSξ := hint hc.memLpLoc_zeroth
  have hintD : ∀ c : ℂ, ∀ {a : ℂ → V}, MemLp a q (volume.restrict K') →
      IntegrableOn (fun z => ⟪Dψ z c, a z⟫_ℝ) K' := fun c a ha =>
    memLp_one_iff_integrable.1 ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).memLp_of_bilin 1
      ((ContinuousLinearMap.apply ℝ V c).comp_memLp'
        (hDψ.mono_measure (Measure.restrict_mono hK'Ω le_rfl))) (ha.mono_exponent hs'q))
  have hint0 : ∀ {a : ℂ → V}, IntegrableOn a K' → IntegrableOn (fun z => ⟪ψ z, a z⟫_ℝ) K' :=
    fun ha => memLp_one_iff_integrable.1 ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).memLp_of_bilin 1
      (hψb.restrict K') (memLp_one_iff_integrable.2 ha))
  -- Test the weak equation against the mollifications of `ψ` and pass to the limit.
  have hlimD : ∀ (c : ℂ) {a : ℂ → V}, MemLp a q (volume.restrict K') →
      Tendsto (fun n => ∫ z, ⟪fderiv ℝ (φ n : ℂ → V) z c, a z⟫_ℝ) atTop
        (𝓝 (∫ z in K', ⟪Dψ z c, a z⟫_ℝ)) := fun c _ ha =>
    tendsto_integral_inner_fderiv_mollify hK'm hK'Ω hρ hφs hderiv hDψ c (ha.mono_exponent hs'q)
  have hlim0 : ∀ {a : ℂ → V}, IntegrableOn a K' →
      Tendsto (fun n => ∫ z, ⟪(φ n : ℂ → V) z, a z⟫_ℝ) atTop
        (𝓝 (∫ z in K', ⟪ψ z, a z⟫_ℝ)) := fun ha =>
    tendsto_integral_inner_mollify hK'm hρ hφ hφs hψb ha
  have hlhs := (((hlimD 1 hξK).neg.sub (hlimD I hJξK)).sub (hlim0 hDJξ)).add (hlim0 hSξ)
  have heq := fun n => (hc.integral_inner_crFormalAdjoint_eq_terms hpq h.memLpLoc (φ n)).symm.trans
    (h.integral_inner_crFormalAdjoint (φ n))
  exact integral_inner_eq_of_setIntegral_eq hψ hK'Ω hψK' (hintD 1 hξK)
    (hintD I hJξK) (hint0 hDJξ) (hint0 hSξ) (tendsto_nhds_unique (hlhs.congr heq)
      (hlim0 (h.locallyIntegrableOn.integrableOn_compact_subset hK'Ω hK'c)))

/-! ### Order-zero regularity -/

omit [CompleteSpace V] in
/-- **Sobolev coefficients are locally bounded.** For `p > 2`, a coefficient `J` of class
`W^{1,p}_loc` agrees almost everywhere with a continuous map, by Morrey's embedding, so it is
locally bounded on `Ω`. -/
private theorem IsSobolevCRCoefficients.memLpLoc_top_coeff [FiniteDimensional ℝ V]
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hp : 2 < p) : MemLpLoc ⊤ Ω J := by
  have hJ : MemWkpLoc p Ω (0 + 1) J := memWkpLoc_succ_iff_of_isOpen.2
    ⟨hc.memLpLoc_coeff, DJ, hc.hasWeakFDerivOn, memWkpLoc_zero_iff.2 hc.memLpLoc_deriv⟩
  obtain ⟨g, hg, hgeq⟩ := hJ.exists_contDiffOn_ae_eq hp
  exact hg.continuousOn.memLpLoc.congr_ae hgeq.symm

/-- `M ↦ Mᵀ v`, as a continuous linear map. -/
private noncomputable def adjointApply (v : V) : (V →L[ℝ] V) →L[ℝ] V :=
  (ContinuousLinearMap.apply ℝ V v).comp (ContinuousLinearMap.adjointRealCLM (𝕜 := ℝ))

private theorem inner_adjointApply (v : V) (M : V →L[ℝ] V) (w : V) :
    ⟪adjointApply v M, w⟫_ℝ = ⟪v, M w⟫_ℝ := by
  simp [adjointApply, ContinuousLinearMap.adjoint_inner_left]

/-- The coefficient `f = η + (∂_t J) ξ - S ξ` of `∂_s` in the divergence-form Laplace equation
`Δξ = ∂_s f + ∂_t g`. -/
private noncomputable def orderZeroS (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (S : ℂ → V →L[ℝ] V)
    (ξ η : ℂ → V) (z : ℂ) : V :=
  η z + DJ z I (ξ z) - S z (ξ z)

/-- The coefficient `g = J S ξ - J η - (∂_s J) ξ - (∂_t J) J ξ - J (∂_t J) ξ` of `∂_t` in the
divergence-form Laplace equation `Δξ = ∂_s f + ∂_t g`. -/
private noncomputable def orderZeroT (J : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V)
    (S : ℂ → V →L[ℝ] V) (ξ η : ℂ → V) (z : ℂ) : V :=
  J z (S z (ξ z)) - J z (η z) - DJ z 1 (ξ z) - DJ z I (J z (ξ z)) - J z (DJ z I (ξ z))

/-- The coefficients `f` and `g` are locally `Lʳ` when `1/p + 1/q ≤ 1/r` and `η` is. -/
private theorem memLpLoc_orderZero (h : IsWeakCRSolution q Ω J DJ S ξ η)
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hJb : MemLpLoc ⊤ Ω J) {r : ℝ≥0∞}
    (hpqr : p⁻¹ + q⁻¹ ≤ r⁻¹) (hη : MemLpLoc r Ω η) :
    MemLpLoc r Ω (orderZeroS DJ S ξ η) ∧ MemLpLoc r Ω (orderZeroT J DJ S ξ η) := by
  have : ENNReal.HolderTriple p q (p⁻¹ + q⁻¹)⁻¹ := ENNReal.HolderTriple.of p q
  have hrr : r ≤ (p⁻¹ + q⁻¹)⁻¹ := by rw [← ENNReal.inv_le_inv, inv_inv]; exact hpqr
  have happly : ∀ {A : ℂ → V →L[ℝ] V} {w : ℂ → V}, MemLpLoc p Ω A → MemLpLoc q Ω w →
      MemLpLoc r Ω (fun z => A z (w z)) := fun hA hw => (hA.clm_apply hw).mono_exponent hrr
  have hDJ : ∀ c : ℂ, MemLpLoc p Ω (fun z => DJ z c) := fun c =>
    hc.memLpLoc_deriv.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) c)
  have hJr : ∀ {w : ℂ → V}, MemLpLoc r Ω w → MemLpLoc r Ω (fun z => J z (w z)) := fun hw =>
    hJb.clm_apply hw
  exact ⟨(hη.add (happly (hDJ I) h.memLpLoc)).sub (happly hc.memLpLoc_zeroth h.memLpLoc),
    ((((hJr (happly hc.memLpLoc_zeroth h.memLpLoc)).sub (hJr hη)).sub
      (happly (hDJ 1) h.memLpLoc)).sub (happly (hDJ I) (hJb.clm_apply h.memLpLoc))).sub
        (hJr (happly (hDJ I) h.memLpLoc))⟩

/-- Off the support of `φ`, a directional derivative of `φ` vanishes together with its
derivative. -/
private theorem lineDerivOp_eq_zero_of_notMem (φ : 𝓓(Ω, ℝ)) (c : ℂ) {z : ℂ}
    (hz : z ∉ tsupport (φ : ℂ → ℝ)) :
    (∂_{c} φ : 𝓓(Ω, ℝ)) z = 0 ∧ fderiv ℝ (∂_{c} φ : 𝓓(Ω, ℝ)) z = 0 :=
  have hz' : z ∉ tsupport (∂_{c} φ : 𝓓(Ω, ℝ)) :=
    fun h' => hz (TestFunction.tsupport_lineDerivOp_subset φ c h')
  ⟨image_eq_zero_of_notMem_tsupport hz', fderiv_of_notMem_tsupport ℝ hz'⟩

/-- The test field `ψ = ∂_s φ • v - ∂_t φ • Jᵀ v`. -/
private noncomputable def crTestField (J : ℂ → V →L[ℝ] V) (φ : 𝓓(Ω, ℝ)) (v : V) (z : ℂ) : V :=
  (∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) z • v - (∂_{I} φ : 𝓓(Ω, ℝ)) z • adjointApply v (J z)

/-- The weak derivative of the test field `TauCeti.crTestField`. -/
private noncomputable def crTestFieldDeriv (J : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V)
    (φ : 𝓓(Ω, ℝ)) (v : V) (z : ℂ) : ℂ →L[ℝ] V :=
  (fderiv ℝ (∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) z).smulRight v -
    ((∂_{I} φ : 𝓓(Ω, ℝ)) z • (adjointApply v).comp (DJ z) +
      (fderiv ℝ (∂_{I} φ : 𝓓(Ω, ℝ)) z).smulRight (adjointApply v (J z)))

private theorem crTestField_eq_zero (φ : 𝓓(Ω, ℝ)) (v : V) {z : ℂ}
    (hz : z ∉ tsupport (φ : ℂ → ℝ)) :
    crTestField J φ v z = 0 ∧ crTestFieldDeriv J DJ φ v z = 0 := by
  obtain ⟨ha, hda⟩ := lineDerivOp_eq_zero_of_notMem φ 1 hz
  obtain ⟨hb, hdb⟩ := lineDerivOp_eq_zero_of_notMem φ I hz
  simp [crTestField, crTestFieldDeriv, ha, hda, hb, hdb]

/-- The test field `TauCeti.crTestField` and its weak derivative satisfy the hypotheses of
`TauCeti.IsWeakCRSolution.integral_inner_eq_of_hasWeakFDerivOn`, with `s = p`. -/
private theorem crTestField_props (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hJb : MemLpLoc ⊤ Ω J) (φ : 𝓓(Ω, ℝ)) (v : V) :
    HasWeakFDerivOn volume Ω (crTestField J φ v) (crTestFieldDeriv J DJ φ v) ∧
      HasCompactSupport (crTestField J φ v) ∧ tsupport (crTestField J φ v) ⊆ Ω ∧
      MemLp (crTestField J φ v) ⊤ ∧ MemLp (crTestFieldDeriv J DJ φ v) p (volume.restrict Ω) := by
  set a : 𝓓(Ω, ℝ) := ∂_{(1 : ℂ)} φ
  set b : 𝓓(Ω, ℝ) := ∂_{I} φ
  set A := adjointApply v
  have hs : Function.support (crTestField J φ v) ⊆ tsupport φ := fun z hz =>
    by_contra fun h' => hz (crTestField_eq_zero (DJ := DJ) φ v h').1
  have hw : HasWeakFDerivOn volume Ω (fun z => a z • v) (fun z => (fderiv ℝ a z).smulRight v) :=
    (((a.contDiff.smul contDiff_const).contDiffOn.of_le (by simp) :
      ContDiffOn ℝ 1 (fun z => a z • v) Ω).hasWeakFDerivOn_fderiv (μ := volume)).congr_ae_deriv
        (.of_forall fun z => fderiv_smul_const (a.contDiff.differentiable (by simp) z) v)
  refine ⟨hw.sub ((hc.hasWeakFDerivOn.clm_comp A).contDiff_smul b.contDiff),
    φ.hasCompactSupport.mono' hs,
    (closure_minimal hs (isClosed_tsupport _)).trans φ.tsupport_subset,
    memLp_of_vanishes_off_tsupport ?_ φ.hasCompactSupport φ.tsupport_subset
      fun z hz => (crTestField_eq_zero (DJ := DJ) φ v hz).1,
    (memLp_of_vanishes_off_tsupport ?_ φ.hasCompactSupport φ.tsupport_subset
      fun z hz => (crTestField_eq_zero φ v hz).2).restrict _⟩
  · exact (a.contDiff.smul contDiff_const).continuous.continuousOn.memLpLoc.sub
      ((hJb.clm_comp A).continuousOn_smul b.contDiff.continuous.continuousOn)
  · have h1 : ContinuousOn (fun z => (fderiv ℝ a z).smulRight v) Ω :=
      (((ContinuousLinearMap.smulRightL ℝ ℂ V).flip v).continuous.comp
        (a.contDiff.continuous_fderiv (by simp))).continuousOn
    have h2 : MemLpLoc p Ω (fun z => b z • A.comp (DJ z)) :=
      (hc.memLpLoc_deriv.clm_comp
        (ContinuousLinearMap.compL ℝ ℂ (V →L[ℝ] V) V A)).continuousOn_smul
          b.contDiff.continuous.continuousOn
    have h3 : MemLpLoc ⊤ Ω (fun z => (fderiv ℝ b z).smulRight (A (J z))) :=
      (hJb.clm_comp ((ContinuousLinearMap.smulRightL ℝ ℂ V).flip.comp A)).clm_apply_continuousOn
        (b.contDiff.continuous_fderiv (by simp)).continuousOn
    exact h1.memLpLoc.sub (h2.add (h3.mono_exponent le_top))

/-- **The pointwise identity behind the order-zero lemma.** Where `J² = -1`, the pairing of the
formal adjoint with the test field `ψ = ∂_s φ • v - ∂_t φ • Jᵀ v`, minus `⟪ψ, η⟫`, is
`-⟪v, Δφ • ξ + ∂_s φ • f + ∂_t φ • g⟫`. -/
private theorem inner_crTestField_eq (φ : 𝓓(Ω, ℝ)) (v : V) (z : ℂ)
    (hJJ : z ∈ tsupport (φ : ℂ → ℝ) → J z (J z (ξ z)) = -ξ z) :
    ⟪v, Δ (φ : ℂ → ℝ) z • ξ z⟫_ℝ + ⟪v, fderiv ℝ (φ : ℂ → ℝ) z 1 • orderZeroS DJ S ξ η z +
      fderiv ℝ (φ : ℂ → ℝ) z I • orderZeroT J DJ S ξ η z⟫_ℝ =
      -((-⟪crTestFieldDeriv J DJ φ v z 1, ξ z⟫_ℝ - ⟪crTestFieldDeriv J DJ φ v z I, J z (ξ z)⟫_ℝ -
        ⟪crTestField J φ v z, DJ z I (ξ z)⟫_ℝ + ⟪crTestField J φ v z, S z (ξ z)⟫_ℝ) -
          ⟪crTestField J φ v z, η z⟫_ℝ) := by
  -- `Δφ = ∂_s (∂_s φ) + ∂_t (∂_t φ)`, and `∂_s (∂_t φ) = ∂_t (∂_s φ)`.
  have hΔ : Δ (φ : ℂ → ℝ) z = fderiv ℝ (∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) z 1 +
      fderiv ℝ (∂_{I} φ : 𝓓(Ω, ℝ)) z I := by
    rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z),
      show ((∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) : ℂ → ℝ) = fun w => fderiv ℝ (φ : ℂ → ℝ) w 1 from
        funext (TestFunction.lineDerivOp_apply_eq_fderiv φ 1),
      show ((∂_{I} φ : 𝓓(Ω, ℝ)) : ℂ → ℝ) = fun w => fderiv ℝ (φ : ℂ → ℝ) w I from
        funext (TestFunction.lineDerivOp_apply_eq_fderiv φ I)]
  have hsymm : fderiv ℝ (∂_{I} φ : 𝓓(Ω, ℝ)) z 1 = fderiv ℝ (∂_{(1 : ℂ)} φ : 𝓓(Ω, ℝ)) z I := by
    simpa only [TestFunction.lineDerivOp_apply_eq_fderiv] using
      congrArg (fun χ : 𝓓(Ω, ℝ) => χ z) (TestFunction.lineDerivOp_comm φ 1 I)
  rw [hΔ, ← TestFunction.lineDerivOp_apply_eq_fderiv φ 1,
    ← TestFunction.lineDerivOp_apply_eq_fderiv φ I]
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · simp only [crTestField, crTestFieldDeriv, orderZeroS, orderZeroT, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, real_inner_smul_left,
      inner_smul_right, inner_adjointApply, hJJ hz, inner_neg_right, hsymm]
    ring
  · obtain ⟨ha, hda⟩ := lineDerivOp_eq_zero_of_notMem φ 1 hz
    obtain ⟨hb, hdb⟩ := lineDerivOp_eq_zero_of_notMem φ I hz
    obtain ⟨hψ, hDψ⟩ := crTestField_eq_zero (J := J) (DJ := DJ) φ v hz
    simp [ha, hda, hb, hdb, hψ, hDψ]

/-- **Order-zero interior regularity for real Cauchy–Riemann equations with Sobolev
coefficients** (McDuff–Salamon, Lemma B.4.6). Let `V` be finite-dimensional, `p > 2`, and let
`J ∈ W^{1,p}_loc(Ω)` with `J² = -1` almost everywhere and `S ∈ Lᵖ_loc(Ω)`, in the sense of
`TauCeti.IsSobolevCRCoefficients`. If `ξ ∈ L^q_loc` is a weak solution of
`∂_s ξ + J ∂_t ξ + S ξ = η` on `Ω`, and `η ∈ Lʳ_loc` with `1 < r < ∞` and `1/p + 1/q ≤ 1/r`,
then `ξ ∈ W^{1,r}_loc(Ω)`. -/
private theorem IsWeakCRSolution.memWkpLoc_one [FiniteDimensional ℝ V]
    (h : IsWeakCRSolution q Ω J DJ S ξ η) (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1) {r : ℝ≥0∞} (hr : 1 < r)
    (hr_top : r ≠ ⊤) (hpqr : p⁻¹ + q⁻¹ ≤ r⁻¹) (hη : MemLpLoc r Ω η) :
    MemWkpLoc r Ω 1 ξ := by
  have hpq : p⁻¹ + q⁻¹ ≤ 1 := hpqr.trans (ENNReal.inv_le_one.2 hr.le)
  have hloc := Ω.isOpen.isLocallyClosed
  have hJb := hc.memLpLoc_top_coeff hp
  obtain ⟨hfr, hgr⟩ := memLpLoc_orderZero h hc hJb hpqr hη
  have hξloc : LocallyIntegrableOn ξ Ω volume :=
    h.memLpLoc.locallyIntegrableOn (ENNReal.inv_le_one.1 (le_add_self.trans hpq)) hloc
  refine memWkpLoc_one_of_forall_integral_laplacian_smul_eq hr hr_top hξloc hfr hgr fun φ => ?_
  have hI1 : Integrable (fun z => Δ (φ : ℂ → ℝ) z • ξ z) := by
    simpa only [TestFunction.laplacianCLM_apply] using
      (laplacianCLM ℝ ℂ 𝓓(Ω, ℝ) φ).integrable_smul hξloc
  have hI2 : Integrable (fun z => fderiv ℝ (φ : ℂ → ℝ) z 1 • orderZeroS DJ S ξ η z +
      fderiv ℝ (φ : ℂ → ℝ) z I • orderZeroT J DJ S ξ η z) :=
    (integrable_fderiv_smul_of_locallyIntegrableOn (hfr.locallyIntegrableOn hr.le hloc) φ 1).add
      (integrable_fderiv_smul_of_locallyIntegrableOn (hgr.locallyIntegrableOn hr.le hloc) φ I)
  refine ext_inner_left ℝ fun v => ?_
  rw [← integral_inner hI1, inner_neg_right, ← integral_inner hI2]
  -- Test the weak equation against `ψ = ∂_s φ • v - ∂_t φ • Jᵀ v`.
  obtain ⟨hψw, hψc, hψΩ, hψb, hDψp⟩ := crTestField_props (DJ := DJ) hc hJb φ v
  obtain ⟨hPΩ, hPeq⟩ :=
    h.integral_inner_eq_of_hasWeakFDerivOn hc hpq hJb hψw hψc hψΩ hψb hDψp hpq
  have hΩT : ∀ z ∉ (Ω : Set ℂ), z ∉ tsupport (φ : ℂ → ℝ) :=
    fun z hz h' => hz (φ.tsupport_subset h')
  have hP0 : ∀ z ∉ (Ω : Set ℂ), -⟪crTestFieldDeriv J DJ φ v z 1, ξ z⟫_ℝ -
      ⟪crTestFieldDeriv J DJ φ v z I, J z (ξ z)⟫_ℝ - ⟪crTestField J φ v z, DJ z I (ξ z)⟫_ℝ +
        ⟪crTestField J φ v z, S z (ξ z)⟫_ℝ = 0 := fun z hz => by
    obtain ⟨hψ, hDψ⟩ := crTestField_eq_zero (J := J) (DJ := DJ) φ v (hΩT z hz)
    simp [hψ, hDψ]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hP0,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [(crTestField_eq_zero (J := J) (DJ := DJ) φ v (hΩT z hz)).1]] at hPeq
  have hψη : Integrable (fun z => ⟪crTestField J φ v z, η z⟫_ℝ) := by
    have h1 := (integrable_fderiv_smul_of_locallyIntegrableOn
      (hη.locallyIntegrableOn hr.le hloc) φ 1).const_inner (𝕜 := ℝ) v
    have h2 := (integrable_fderiv_smul_of_locallyIntegrableOn
      ((hJb.clm_apply hη).locallyIntegrableOn hr.le hloc) φ I).const_inner (𝕜 := ℝ) v
    refine (h1.sub h2).congr (.of_forall fun z => ?_)
    simp only [Pi.sub_apply, crTestField, TestFunction.lineDerivOp_apply_eq_fderiv,
      inner_sub_left, real_inner_smul_left, inner_smul_right, inner_adjointApply]
  -- `J² = -1` almost everywhere on the support of `φ`.
  have hJJ : ∀ᵐ z ∂volume, z ∈ tsupport (φ : ℂ → ℝ) → J z (J z (ξ z)) = -ξ z := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hJ2] with z hz hzT
    simpa using congrArg (fun M : V →L[ℝ] V => M (ξ z)) (hz (φ.tsupport_subset hzT))
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← integral_add (hI1.const_inner (𝕜 := ℝ) v) (hI2.const_inner (𝕜 := ℝ) v),
    integral_congr_ae (hJJ.mono fun z hz => inner_crTestField_eq φ v z hz), integral_neg,
    integral_sub (hPΩ.integrable_of_forall_notMem_eq_zero hP0) hψη, hPeq, sub_self, neg_zero]

end TauCeti

end

/-! ## Improving the integrability exponent -/

section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {p q r : ℝ≥0∞}
  {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}

section Rung

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **One rung of the exponent ladder.** Let `p > 2` and `1 ≤ r'` with `1/r' = 1/p + 1/s`. There
is an exponent `s'` with `1/s' ≤ 1/s - (1/2 - 1/p) / 2` and the local estimate
`‖u‖_{L^{s'}(U)} ≤ C ‖u‖_{W^{1,r'}(W)}` whenever `U` has compact closure in the open set `W`; so
`W^{1,r'}_loc ⊂ L^{s'}_loc` (`TauCeti.MemWkpLoc.memLpLoc_of_forall_exists_eLpNorm_le`). For
`r' > 2` this is Morrey's embedding with `s' = ∞`; otherwise it is the Sobolev embedding with
`1/s' = 1/s - (1/2 - 1/p) / 2`, which stays away from the critical exponent `r' = 2`. -/
private theorem exists_inv_le_inv_sub_and_eLpNorm_le_mul_eLpNormWkp_one (hp : 2 < p)
    {s : ℝ≥0∞} (hr' : 1 ≤ (p⁻¹ + s⁻¹)⁻¹) :
    ∃ s' : ℝ≥0∞, s'⁻¹ ≤ s⁻¹ - (2⁻¹ - p⁻¹) / 2 ∧
      ∀ {U : Set ℂ} {W : Opens ℂ}, IsCompact (closure U) → closure U ⊆ W →
        ∃ C : ℝ≥0, ∀ u : ℂ → F,
          eLpNorm u s' (volume.restrict U) ≤ C * eLpNormWkp (p⁻¹ + s⁻¹)⁻¹ W 1 u := by
  have hp2 : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hp
  set d : ℝ≥0∞ := (2⁻¹ - p⁻¹) / 2 with hd_def
  have hd : 0 < d := ENNReal.div_pos (tsub_pos_of_lt hp2).ne' ENNReal.ofNat_ne_top
  have hd_top : d ≠ ⊤ := ENNReal.div_ne_top (by finiteness) two_ne_zero
  have hpd : p⁻¹ + d + d = 2⁻¹ := by
    rw [add_assoc, hd_def, ENNReal.add_halves, add_tsub_cancel_of_le hp2.le]
  set r' : ℝ≥0∞ := (p⁻¹ + s⁻¹)⁻¹
  have hr'_inv : r'⁻¹ = p⁻¹ + s⁻¹ := inv_inv _
  by_cases h2r' : 2 < r'
  · -- Morrey: `u` is locally bounded.
    exact ⟨⊤, by simp, fun hUc hUW => exists_eLpNorm_top_le_mul_eLpNormWkp_one h2r' hUc hUW⟩
  -- Sobolev: `1/s' = 1/s - d`.
  rw [not_lt] at h2r'
  have hds : d < s⁻¹ := by
    refine (ENNReal.lt_add_right hd_top hd.ne').trans_le ?_
    rw [← ENNReal.add_le_add_iff_left (ENNReal.inv_ne_top.2 (zero_lt_two.trans hp).ne'),
      ← add_assoc, hpd, ← hr'_inv]
    exact ENNReal.inv_le_inv.2 h2r'
  have hs'_inv : (s⁻¹ - d)⁻¹⁻¹ = s⁻¹ - d := inv_inv _
  have hs'_top : (s⁻¹ - d)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hds).ne'
  have hr's : r' ≤ (s⁻¹ - d)⁻¹ := by
    refine ENNReal.inv_le_inv.1 ?_
    rw [hs'_inv, hr'_inv]
    exact tsub_le_self.trans le_add_self
  have hgap : r'⁻¹ - (s⁻¹ - d)⁻¹⁻¹ ≤ 2⁻¹ := by
    rw [tsub_le_iff_right, hs'_inv, hr'_inv]
    calc p⁻¹ + s⁻¹ = p⁻¹ + d + (s⁻¹ - d) := by
          rw [add_assoc, add_comm d, tsub_add_cancel_of_le hds.le]
      _ ≤ p⁻¹ + d + d + (s⁻¹ - d) := by gcongr; exact le_self_add
      _ = 2⁻¹ + (s⁻¹ - d) := by rw [hpd]
  refine ⟨(s⁻¹ - d)⁻¹, hs'_inv.le, fun hUc hUW => ?_⟩
  have hr'_top : r' ≠ ⊤ := (h2r'.trans_lt (by norm_num)).ne
  let r₁ := r'.toNNReal
  let s₁ := ((s⁻¹ - d)⁻¹).toNNReal
  have hr₁ : (r₁ : ℝ≥0∞) = r' := ENNReal.coe_toNNReal hr'_top
  have hs₁ : (s₁ : ℝ≥0∞) = (s⁻¹ - d)⁻¹ := ENNReal.coe_toNNReal hs'_top
  have hr₁_ge : (1 : ℝ≥0∞) ≤ r₁ := hr₁ ▸ hr'
  have hrs₁ : (r₁ : ℝ≥0∞) ≤ s₁ := by rwa [hr₁, hs₁]
  change ∃ C : ℝ≥0, ∀ u : ℂ → F,
    eLpNorm u (s⁻¹ - d)⁻¹ _ ≤ C * eLpNormWkp r' _ 1 u
  rw [← hr₁, ← hs₁]
  refine exists_eLpNorm_le_mul_eLpNormWkp_one (by exact_mod_cast hr₁_ge)
    (by exact_mod_cast hrs₁) ?_ hUc hUW
  have h := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (by norm_num : (2 : ℝ≥0∞) ≠ 0)) hgap
  have hr'inv : (r₁ : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hr₁_ge).ne'
  rw [← hr₁, ← hs₁] at h
  simpa only [ENNReal.toReal_sub_of_le (ENNReal.inv_le_inv.2 hrs₁) hr'inv, ENNReal.toReal_inv,
    ENNReal.coe_toReal, ENNReal.toReal_ofNat] using h

end Rung

namespace IsWeakCRSolution

/-- One rung of the ladder. If a weak solution `ξ` is locally `Lˢ` with `1/s ≤ 1/q` and
`1/p + 1/s > 1/r`, the order-zero lemma followed by the Sobolev or Morrey embedding makes `ξ`
locally `L^{s'}` for some `s'` with `1/s' ≤ 1/s - (1/2 - 1/p) / 2`. -/
private theorem exists_memLpLoc_inv_le_inv_sub [FiniteDimensional ℝ V]
    (h : IsWeakCRSolution q Ω J DJ S ξ η) (hc : IsSobolevCRCoefficients p Ω J DJ S) (hp : 2 < p)
    (hJ2 : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1) (hpq : p⁻¹ + q⁻¹ < 1)
    (hη : MemLpLoc r Ω η) {s : ℝ≥0∞} (hsq : s⁻¹ ≤ q⁻¹) (hs : MemLpLoc s Ω ξ)
    (hsr : r⁻¹ < p⁻¹ + s⁻¹) :
    ∃ s' : ℝ≥0∞, s'⁻¹ ≤ s⁻¹ - (2⁻¹ - p⁻¹) / 2 ∧ MemLpLoc s' Ω ξ := by
  -- The order-zero lemma, with `1/r' = 1/p + 1/s`.
  have hr'_inv : (p⁻¹ + s⁻¹)⁻¹⁻¹ = p⁻¹ + s⁻¹ := inv_inv _
  have hr'1 : 1 < (p⁻¹ + s⁻¹)⁻¹ := ENNReal.one_lt_inv.2 ((add_le_add le_rfl hsq).trans_lt hpq)
  have h' : IsWeakCRSolution s Ω J DJ S ξ η :=
    isWeakCRSolution_iff.2 ⟨hs, (isWeakCRSolution_iff.1 h).2⟩
  have hw : MemWkpLoc (p⁻¹ + s⁻¹)⁻¹ Ω 1 ξ := h'.memWkpLoc_one hc hp hJ2 hr'1
    (ENNReal.inv_ne_top.2 (pos_of_gt hsr).ne') hr'_inv.ge
      (hη.mono_exponent (ENNReal.inv_le_inv.1 (by rw [hr'_inv]; exact hsr.le)))
  obtain ⟨s', hs', hest⟩ :=
    exists_inv_le_inv_sub_and_eLpNorm_le_mul_eLpNormWkp_one (F := V) hp hr'1.le
  refine ⟨s', hs', memLpLoc_iff.2 fun K hKΩ hK => ?_⟩
  obtain ⟨W, _, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  have hKc := hK.isClosed.closure_eq
  obtain ⟨C, hC⟩ := hest (U := K) (W := W) (by rwa [hKc]) (by rwa [hKc])
  exact memLp_iff.2 ((hC ξ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (lt_top_iff_ne_top.2 (hw.eLpNormWkp_ne_top_of_closure_subset hWc hWΩ))))

/-- **Interior `W^{1,r}` regularity.** Let `J ∈ W^{1,p}_loc` with `J² = -1` and `S ∈ Lᵖ_loc`,
`p > 2`, and let `ξ ∈ L^q_loc` be a weak solution of `∂_s ξ + J ∂_t ξ + S ξ = η` with
`1/p + 1/q < 1`. If `η ∈ Lʳ_loc` with `1 < r < ∞` and `r ≤ p`, then `ξ ∈ W^{1,r}_loc`.

Unlike the order-zero lemma `TauCeti.IsWeakCRSolution.memWkpLoc_one`, no relation between `q` and
`r` beyond `1/p + 1/q < 1` is needed; in particular `r = q ≤ p` gives `ξ ∈ W^{1,q}_loc` from
`η ∈ L^q_loc`. -/
private theorem memWkpLoc_one_of_le [FiniteDimensional ℝ V] (h : IsWeakCRSolution q Ω J DJ S ξ η)
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hp : 2 < p)
    (hJ2 : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1) (hpq : p⁻¹ + q⁻¹ < 1) (hr : 1 < r)
    (hr_top : r ≠ ⊤) (hrp : r ≤ p) (hη : MemLpLoc r Ω η) : MemWkpLoc r Ω 1 ξ := by
  -- Each rung lowers the reciprocal exponent of `ξ` by `d`.
  set d : ℝ≥0∞ := (2⁻¹ - p⁻¹) / 2
  have hd : 0 < d :=
    ENNReal.div_pos (tsub_pos_of_lt (ENNReal.inv_lt_inv.2 hp)).ne' ENNReal.ofNat_ne_top
  have hd_top : d ≠ ⊤ := ENNReal.div_ne_top (by finiteness) two_ne_zero
  -- The last step: once `1/p + 1/s ≤ 1/r`, the order-zero lemma gives `W^{1,r}_loc`.
  have hlast (s : ℝ≥0∞) (hs : MemLpLoc s Ω ξ) (hsr : p⁻¹ + s⁻¹ ≤ r⁻¹) :
      MemWkpLoc r Ω 1 ξ := by
    have h' : IsWeakCRSolution s Ω J DJ S ξ η :=
      isWeakCRSolution_iff.2 ⟨hs, (isWeakCRSolution_iff.1 h).2⟩
    exact h'.memWkpLoc_one hc hp hJ2 hr hr_top hsr hη
  -- After `n` more rungs the last step applies.
  suffices H : ∀ n : ℕ, ∀ s : ℝ≥0∞, s⁻¹ ≤ q⁻¹ → MemLpLoc s Ω ξ →
      s⁻¹ ≤ r⁻¹ - p⁻¹ + n * d → MemWkpLoc r Ω 1 ξ by
    have hq_top : q⁻¹ ≠ ⊤ := ((le_add_self.trans_lt hpq).trans ENNReal.one_lt_top).ne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hq_top hd.ne')
    have hqn : q⁻¹ ≤ n * d := (ENNReal.div_le_iff hd.ne' hd_top).1 hn.le
    exact H n q le_rfl h.memLpLoc (hqn.trans le_add_self)
  intro n
  induction n with
  | zero =>
    intro s _ hs hsn
    rw [Nat.cast_zero, zero_mul, add_zero] at hsn
    exact hlast s hs (add_le_of_le_tsub_left_of_le (ENNReal.inv_le_inv.2 hrp) hsn)
  | succ n ih =>
    intro s hsq hs hsn
    by_cases hsr : p⁻¹ + s⁻¹ ≤ r⁻¹
    · exact hlast s hs hsr
    obtain ⟨s', hs's, hs'⟩ := h.exists_memLpLoc_inv_le_inv_sub hc hp hJ2 hpq hη hsq hs
      (not_le.1 hsr)
    refine ih s' (hs's.trans (tsub_le_self.trans hsq)) hs' (hs's.trans ?_)
    rw [tsub_le_iff_right]
    calc s⁻¹ ≤ r⁻¹ - p⁻¹ + ↑(n + 1) * d := hsn
      _ = r⁻¹ - p⁻¹ + ↑n * d + d := by push_cast; ring

end IsWeakCRSolution

end TauCeti

end

/-! ## The differentiated weak equation -/

section

open MeasureTheory TopologicalSpace Complex Set Metric Filter
open scoped InnerProductSpace ContDiff Distributions ENNReal Topology LineDeriv
open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply adjoint_inner_left)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {p q : ℝ≥0∞} {J S S' : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}
  {ξ η η' : ℂ → V} {Dξ : ℂ → ℂ →L[ℝ] V}

/-! ### The field `Jᵀ φ` -/

/-- The weak derivative `D(Jᵀ φ) = (DJ)ᵀ φ + Jᵀ Dφ` of the field `Jᵀ φ`, in the form produced by
the bilinear weak Leibniz rule `TauCeti.HasWeakFDerivOn.bilin_of_memLp` for `(A, w) ↦ Aᵀ w`. -/
private noncomputable def adjointFieldDeriv (J : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V)
    (φ : ℂ → V) (z : ℂ) : ℂ →L[ℝ] V :=
  (adjointRealCLM (𝕜 := ℝ)).precompL ℂ (DJ z) (φ z) +
    (adjointRealCLM (𝕜 := ℝ)).precompR ℂ (J z) (fderiv ℝ φ z)

private theorem inner_adjointFieldDeriv_apply (φ : ℂ → V) (z c : ℂ) (x : V) :
    ⟪adjointFieldDeriv J DJ φ z c, x⟫_ℝ = ⟪φ z, DJ z c x⟫_ℝ + ⟪fderiv ℝ φ z c, J z x⟫_ℝ := by
  simp [adjointFieldDeriv, inner_add_left, adjointRealCLM_apply, adjoint_inner_left]

/-- The field `Jᵀ φ` for a test function `φ` and a coefficient `J ∈ W^{1,p}_loc(Ω)` is a compactly
supported Sobolev field in the sense of `TauCeti.HasWeakFDerivOn.setIntegral_inner_apply_comm`. -/
private theorem adjointField_props (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤) (φ : 𝓓(Ω, V)) :
    HasWeakFDerivOn volume Ω (fun z => adjointRealCLM (J z) ((φ : ℂ → V) z))
        (adjointFieldDeriv J DJ φ) ∧
      HasCompactSupport (fun z => adjointRealCLM (J z) ((φ : ℂ → V) z)) ∧
      tsupport (fun z => adjointRealCLM (J z) ((φ : ℂ → V) z)) ⊆ Ω ∧
      MemLp (adjointFieldDeriv J DJ φ) p (volume.restrict Ω) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.inv_le_one.1 (le_self_add.trans hpq)⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.inv_le_one.1 (le_add_self.trans hpq)⟩
  have hφc : Continuous (φ : ℂ → V) := φ.continuous
  have hφd : Continuous (fderiv ℝ (φ : ℂ → V)) := φ.contDiff.continuous_fderiv (by simp)
  have h0 (z : ℂ) (hz : z ∉ tsupport (φ : ℂ → V)) :
      adjointRealCLM (J z) ((φ : ℂ → V) z) = 0 ∧ adjointFieldDeriv J DJ φ z = 0 := by
    simp [adjointFieldDeriv, image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]
  have hs : Function.support (fun z => adjointRealCLM (J z) ((φ : ℂ → V) z)) ⊆ tsupport φ :=
    fun z hz => by_contra fun h' => hz (h0 z h').1
  have hD1 : MemLpLoc p Ω
      (fun z => (adjointRealCLM (𝕜 := ℝ)).precompL ℂ (DJ z) ((φ : ℂ → V) z)) :=
    (hc.memLpLoc_deriv.clm_comp _).clm_apply_continuousOn hφc.continuousOn
  have hD2 : MemLpLoc p Ω
      (fun z => (adjointRealCLM (𝕜 := ℝ)).precompR ℂ (J z) (fderiv ℝ (φ : ℂ → V) z)) :=
    (hc.memLpLoc_coeff.clm_comp _).clm_apply_continuousOn hφd.continuousOn
  have hDΨ : MemLpLoc p Ω (adjointFieldDeriv J DJ φ) := hD1.add hD2
  -- the weak Leibniz rule for `Jᵀ φ`
  have hφw : HasWeakFDerivOn volume Ω (φ : ℂ → V) (fderiv ℝ (φ : ℂ → V)) :=
    (φ.contDiff.contDiffOn.of_le (by simp) : ContDiffOn ℝ 1 (φ : ℂ → V) Ω).hasWeakFDerivOn_fderiv
  have hw : HasWeakFDerivOn volume Ω (fun z => adjointRealCLM (J z) ((φ : ℂ → V) z))
      (adjointFieldDeriv J DJ φ) :=
    hc.hasWeakFDerivOn.bilin_of_memLp adjointRealCLM hp hp hq hq hpq hpq hpq hφw
      (fun K hK hKΩ => memLpLoc_iff.1 hc.memLpLoc_coeff K hKΩ hK)
      (fun K hK hKΩ => memLpLoc_iff.1 hc.memLpLoc_deriv K hKΩ hK)
      (fun K hK hKΩ => memLpLoc_iff.1 (hφc.continuousOn.memLpLoc (U := Ω)) K hKΩ hK)
      (fun K hK hKΩ => memLpLoc_iff.1 (hφd.continuousOn.memLpLoc (U := Ω)) K hKΩ hK)
  exact ⟨hw, φ.hasCompactSupport.mono' hs,
    (closure_minimal hs (isClosed_tsupport _)).trans φ.tsupport_subset,
    (memLp_of_vanishes_off_tsupport hDΨ φ.hasCompactSupport φ.tsupport_subset
      fun z hz => (h0 z hz).2).restrict _⟩

/-! ### Green's formula for a partial derivative -/

/-- The symmetry `∫ ⟪∂_t (Jᵀ φ), ∂_e ξ⟫ = ∫ ⟪∂_e (Jᵀ φ), ∂_t ξ⟫`, expanded by the Leibniz rule for
`Jᵀ φ`. -/
private theorem integral_inner_coeff_partial_comm (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hξ : HasWeakFDerivOn volume Ω ξ Dξ)
    (hDξq : MemLpLoc q Ω Dξ) (φ : 𝓓(Ω, V)) (e : ℂ) :
    (∫ z, ⟪(φ : ℂ → V) z, DJ z I (Dξ z e)⟫_ℝ) + ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z I, J z (Dξ z e)⟫_ℝ =
      (∫ z, ⟪(φ : ℂ → V) z, DJ z e (Dξ z I)⟫_ℝ) +
        ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z e, J z (Dξ z I)⟫_ℝ := by
  have hloc := Ω.isOpen.isLocallyClosed
  have hD (c : ℂ) : MemLpLoc q Ω (fun z => Dξ z c) :=
    hDξq.clm_comp (ContinuousLinearMap.apply ℝ V c)
  have hJ (c : ℂ) : LocallyIntegrableOn (fun z => J z (Dξ z c)) Ω :=
    hc.memLpLoc_coeff.locallyIntegrableOn_clm_apply (hD c) hpq hloc
  have hDJ (c d : ℂ) : LocallyIntegrableOn (fun z => DJ z c (Dξ z d)) Ω :=
    (hc.memLpLoc_deriv_apply c).locallyIntegrableOn_clm_apply (hD d) hpq hloc
  obtain ⟨hΨ, hΨc, hΨΩ, hDΨ⟩ := adjointField_props hc hpq hp hq φ
  have h := hξ.setIntegral_inner_apply_comm (fun K hK hKΩ => memLpLoc_iff.1 hDξq K hKΩ hK) hΨ
    hΨc hΨΩ hDΨ hpq I e
  -- Off `Ω` the integrands vanish, so the integrals over `Ω` are integrals over the plane.
  have h0 (c d : ℂ) (z : ℂ) (hz : z ∉ (Ω : Set ℂ)) :
      ⟪adjointFieldDeriv J DJ φ z c, Dξ z d⟫_ℝ = 0 := by
    have hz' : z ∉ tsupport (φ : ℂ → V) := fun h' => hz (φ.tsupport_subset h')
    simp [inner_adjointFieldDeriv_apply, image_eq_zero_of_notMem_tsupport hz',
      fderiv_of_notMem_tsupport ℝ hz']
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (h0 I e),
    setIntegral_eq_integral_of_forall_compl_eq_zero (h0 e I)] at h
  simp only [inner_adjointFieldDeriv_apply] at h
  rwa [integral_add (φ.integrable_inner (hDJ I e)) (φ.integrable_inner_fderiv (hJ e) I),
    integral_add (φ.integrable_inner (hDJ e I)) (φ.integrable_inner_fderiv (hJ I) e)] at h

/-- **Green's formula for a partial derivative.** Let `J ∈ W^{1,p}_loc(Ω)` and `S ∈ Lᵖ_loc(Ω)` be
Sobolev coefficients, with `S` weakly differentiable in the direction `e` with derivative
`∂_e S ∈ Lᵖ_loc(Ω)`, and let `ξ ∈ L^q_loc(Ω)` have a weak derivative `Dξ ∈ L^q_loc(Ω)`, for finite
`p` and `q` with `1/p + 1/q ≤ 1`. Then for every test function `φ`,

`∫ ⟪D* φ, ∂_e ξ⟫ = -∫ ⟪∂_e φ, ∂_s ξ + J ∂_t ξ + S ξ⟫ - ∫ ⟪φ, (∂_e J) ∂_t ξ + (∂_e S) ξ⟫`,

the weak form of `D (∂_e ξ) = ∂_e (D ξ) - (∂_e J) ∂_t ξ - (∂_e S) ξ`. No second derivative of `ξ`
or of `J` is assumed to exist. -/
private theorem IsSobolevCRCoefficients.integral_inner_crFormalAdjoint_partial
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hξ : HasWeakFDerivOn volume Ω ξ Dξ) (hξq : MemLpLoc q Ω ξ) (hDξq : MemLpLoc q Ω Dξ)
    {e : ℂ} (hS : HasWeakLineDerivOn volume Ω S S' e) (hS' : MemLpLoc p Ω S') (φ : 𝓓(Ω, V)) :
    ∫ z, ⟪crFormalAdjoint J DJ S φ z, Dξ z e⟫_ℝ =
      -(∫ z, ⟪fderiv ℝ (φ : ℂ → V) z e, Dξ z 1 + J z (Dξ z I) + S z (ξ z)⟫_ℝ) -
        ∫ z, ⟪(φ : ℂ → V) z, DJ z e (Dξ z I) + S' z (ξ z)⟫_ℝ := by
  have hloc := Ω.isOpen.isLocallyClosed
  have hq1 : 1 ≤ q := ENNReal.inv_le_one.1 (le_add_self.trans hpq)
  have : Fact (1 ≤ p) := ⟨ENNReal.inv_le_one.1 (le_self_add.trans hpq)⟩
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have hD (c : ℂ) : MemLpLoc q Ω (fun z => Dξ z c) :=
    hDξq.clm_comp (ContinuousLinearMap.apply ℝ V c)
  -- Local integrability of every field paired with `φ` or its derivatives.
  have hD1 : LocallyIntegrableOn (fun z => Dξ z 1) Ω := (hD 1).locallyIntegrableOn hq1 hloc
  have hJ : LocallyIntegrableOn (fun z => J z (Dξ z I)) Ω :=
    hc.memLpLoc_coeff.locallyIntegrableOn_clm_apply (hD I) hpq hloc
  have hDJ : LocallyIntegrableOn (fun z => DJ z e (Dξ z I)) Ω :=
    (hc.memLpLoc_deriv_apply e).locallyIntegrableOn_clm_apply (hD I) hpq hloc
  have hSξ : LocallyIntegrableOn (fun z => S z (ξ z)) Ω :=
    hc.memLpLoc_zeroth.locallyIntegrableOn_clm_apply hξq hpq hloc
  have hSD : LocallyIntegrableOn (fun z => S z (Dξ z e)) Ω :=
    hc.memLpLoc_zeroth.locallyIntegrableOn_clm_apply (hD e) hpq hloc
  have hS'ξ : LocallyIntegrableOn (fun z => S' z (ξ z)) Ω :=
    hS'.locallyIntegrableOn_clm_apply hξq hpq hloc
  -- `∫ ⟪∂_s φ, ∂_e ξ⟫ = ∫ ⟪∂_e φ, ∂_s ξ⟫`.
  have F1 := (hξ.hasWeakLineDerivOn e).integral_inner_lineDeriv_comm (hξ.hasWeakLineDerivOn 1) φ
  simp only [TestFunction.lineDeriv_eq_fderiv] at F1
  -- `∫ ⟪∂_t (Jᵀ φ), ∂_e ξ⟫ = ∫ ⟪∂_e (Jᵀ φ), ∂_t ξ⟫`.
  have F2 := integral_inner_coeff_partial_comm hc hpq hp hq hξ hDξq φ e
  -- `∫ ⟪∂_e φ, S ξ⟫ = -∫ ⟪φ, (∂_e S) ξ + S ∂_e ξ⟫`, by the weak Leibniz rule for `S ξ`.
  have hSξw : HasWeakLineDerivOn volume Ω (fun z => S z (ξ z))
      (fun z => S' z (ξ z) + S z (Dξ z e)) e := by
    simpa using hS.bilin_of_memLp (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hp hp hq hq hpq hpq hpq
      (hξ.hasWeakLineDerivOn e) (fun K hK hKΩ => memLpLoc_iff.1 hc.memLpLoc_zeroth K hKΩ hK)
      (fun K hK hKΩ => memLpLoc_iff.1 hS' K hKΩ hK) (fun K hK hKΩ => memLpLoc_iff.1 hξq K hKΩ hK)
      (fun K hK hKΩ => memLpLoc_iff.1 (hD e) K hKΩ hK)
  have F3 := hSξw.integral_inner_lineDeriv_eq_neg φ
  simp only [TestFunction.lineDeriv_eq_fderiv, inner_add_right] at F3
  rw [integral_add (φ.integrable_inner hS'ξ) (φ.integrable_inner hSD)] at F3
  -- Expand both sides into integrals of single pairings and compare.
  rw [hc.integral_inner_crFormalAdjoint_eq_terms hpq (hD e) φ]
  simp only [inner_add_right]
  rw [integral_add ?_ (φ.integrable_inner_fderiv hSξ e),
    integral_add (φ.integrable_inner_fderiv hD1 e) (φ.integrable_inner_fderiv hJ e),
    integral_add (φ.integrable_inner hDJ) (φ.integrable_inner hS'ξ)]
  · linarith
  · exact (φ.integrable_inner_fderiv hD1 e).add (φ.integrable_inner_fderiv hJ e)

/-! ### The differentiated equation -/

/-- **Partial derivatives of solutions solve the differentiated equation.** Let `J ∈ W^{1,p}_loc(Ω)`
and `S ∈ Lᵖ_loc(Ω)` be Sobolev coefficients, and let `ξ ∈ L^q_loc(Ω)` have a weak derivative
`Dξ ∈ L^q_loc(Ω)`, for finite `p` and `q` with `1/p + 1/q ≤ 1`. Suppose that
`∂_s ξ + J ∂_t ξ + S ξ = η` almost everywhere on `Ω`, and that `S` and `η` have weak derivatives
`∂_e S ∈ Lᵖ_loc(Ω)` and `∂_e η` in a direction `e`. Then `∂_e ξ` is a weak solution of

`∂_s (∂_e ξ) + J ∂_t (∂_e ξ) + S ∂_e ξ = ∂_e η - (∂_e J) ∂_t ξ - (∂_e S) ξ`

in the sense of `TauCeti.IsWeakCRSolution`. For `e = 1` and `e = i` these are the two components
of the differentiated system for `(∂_s ξ, ∂_t ξ)`, with zeroth-order coefficient
`TauCeti.differentiatedCRCoefficient`. -/
private theorem IsSobolevCRCoefficients.isWeakCRSolution_partial
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hξ : HasWeakFDerivOn volume Ω ξ Dξ) (hξq : MemLpLoc q Ω ξ) (hDξq : MemLpLoc q Ω Dξ)
    (heq : ∀ᵐ z ∂volume.restrict Ω, Dξ z 1 + J z (Dξ z I) + S z (ξ z) = η z)
    {e : ℂ} (hS : HasWeakLineDerivOn volume Ω S S' e) (hS' : MemLpLoc p Ω S')
    (hη : HasWeakLineDerivOn volume Ω η η' e) :
    IsWeakCRSolution q Ω J DJ S (fun z => Dξ z e)
      (fun z => η' z - DJ z e (Dξ z I) - S' z (ξ z)) := by
  have hloc := Ω.isOpen.isLocallyClosed
  have hD (c : ℂ) : MemLpLoc q Ω (fun z => Dξ z c) :=
    hDξq.clm_comp (ContinuousLinearMap.apply ℝ V c)
  have hDJ : LocallyIntegrableOn (fun z => DJ z e (Dξ z I)) Ω :=
    (hc.memLpLoc_deriv_apply e).locallyIntegrableOn_clm_apply (hD I) hpq hloc
  have hS'ξ : LocallyIntegrableOn (fun z => S' z (ξ z)) Ω :=
    hS'.locallyIntegrableOn_clm_apply hξq hpq hloc
  refine isWeakCRSolution_iff.2 ⟨hD e, (hη.locallyIntegrableOn_deriv.sub hDJ).sub hS'ξ,
    fun φ => ⟨hc.integrable_inner_crFormalAdjoint hpq (hD e) φ, ?_⟩⟩
  -- Replace `∂_s ξ + J ∂_t ξ + S ξ` by `η` and move the derivative from `φ` to `η`.
  have hφη : ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z e, Dξ z 1 + J z (Dξ z I) + S z (ξ z)⟫_ℝ =
      ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z e, η z⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict heq] with z hz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz hzΩ]
    · have hz' : z ∉ tsupport (φ : ℂ → V) := fun h' => hzΩ (φ.tsupport_subset h')
      simp [fderiv_of_notMem_tsupport ℝ hz']
  have hηw := hη.integral_inner_lineDeriv_eq_neg φ
  simp only [TestFunction.lineDeriv_eq_fderiv] at hηw
  rw [hc.integral_inner_crFormalAdjoint_partial hpq hp hq hξ hξq hDξq hS hS' φ, hφη, hηw]
  simp only [inner_sub_right, inner_add_right]
  rw [integral_sub ?_ (φ.integrable_inner hS'ξ),
    integral_sub (φ.integrable_inner hη.locallyIntegrableOn_deriv) (φ.integrable_inner hDJ),
    integral_add (φ.integrable_inner hDJ) (φ.integrable_inner hS'ξ)]
  · ring
  · exact (φ.integrable_inner hη.locallyIntegrableOn_deriv).sub (φ.integrable_inner hDJ)

end TauCeti

end

/-! ## The higher-order estimate -/

section

open MeasureTheory TopologicalSpace Complex ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal Distributions LineDeriv

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}

namespace IsWeakCRSolution

private theorem add_zeroth (h : IsWeakCRSolution q Ω J DJ S ξ η)
    {A : ℂ → V →L[ℝ] V} (hA : MemLpLoc p Ω A) (hpq : p⁻¹ + q⁻¹ ≤ 1) :
    IsWeakCRSolution q Ω J DJ (fun z => S z + A z) ξ (fun z => η z + A z (ξ z)) := by
  have hAξ := hA.locallyIntegrableOn_clm_apply h.memLpLoc hpq Ω.isOpen.isLocallyClosed
  have hform (φ : 𝓓(Ω, V)) (z : ℂ) :
      ⟪crFormalAdjoint J DJ (fun w => S w + A w) φ z, ξ z⟫_ℝ =
        ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ + ⟪φ z, A z (ξ z)⟫_ℝ := by
    simp only [inner_crFormalAdjoint, add_apply, inner_add_right]
    ring
  refine isWeakCRSolution_iff.2 ⟨h.memLpLoc, h.locallyIntegrableOn.add hAξ, fun φ => ⟨?_, ?_⟩⟩
  · simp only [hform]
    exact (h.integrable_inner_crFormalAdjoint φ).add (φ.integrable_inner hAξ)
  · simp only [hform, inner_add_right]
    rw [integral_add (h.integrable_inner_crFormalAdjoint φ) (φ.integrable_inner hAξ),
      integral_add (φ.integrable_inner h.locallyIntegrableOn) (φ.integrable_inner hAξ),
      h.integral_inner_crFormalAdjoint φ]

/-- **The equation for `∂_t ξ`.** Let `ξ` be a weak solution of `∂_s ξ + J ∂_t ξ + S ξ = η` on
`Ω` with Sobolev coefficients, `1/p + 1/q ≤ 1` and `p, q` finite. Suppose that `ξ` has a weak
derivative `Dξ ∈ L^q_loc`, that `S` has a weak derivative `DS ∈ Lᵖ_loc`, and that `η` has a weak
derivative `Dη`. Then `∂_t ξ = Dξ · I` is a weak solution of

`∂_s (∂_t ξ) + J ∂_t (∂_t ξ) + (S + ∂_t J) ∂_t ξ = ∂_t η - (∂_t S) ξ`. -/
private theorem apply_I_of_hasWeakFDerivOn [FiniteDimensional ℝ V] {p q : ℝ≥0∞}
    (h : IsWeakCRSolution q Ω J DJ S ξ η) (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp : p ≠ ⊤) (hq : q ≠ ⊤) {DS : ℂ → ℂ →L[ℝ] V →L[ℝ] V}
    (hS : HasWeakFDerivOn volume Ω S DS) (hDS : MemLpLoc p Ω DS) {Dξ Dη : ℂ → ℂ →L[ℝ] V}
    (hξ : HasWeakFDerivOn volume Ω ξ Dξ) (hDξ : MemLpLoc q Ω Dξ)
    (hη : HasWeakFDerivOn volume Ω η Dη) :
    IsWeakCRSolution q Ω J DJ (fun z => S z + DJ z I) (fun z => Dξ z I)
      (fun z => Dη z I - DS z I (ξ z)) := by
  have heq := (hc.isWeakCRSolution_iff_ae hpq hp hq hξ h.memLpLoc hDξ h.locallyIntegrableOn).1 h
  -- The case `e = i` of the differentiated equation, with `(∂_t J) ∂_t ξ` moved into the
  -- zeroth-order coefficient.
  have hT := (hc.isWeakCRSolution_partial hpq hp hq hξ h.memLpLoc hDξ heq
    (hS.hasWeakLineDerivOn I) (hDS.clm_comp (apply ℝ (V →L[ℝ] V) I))
    (hη.hasWeakLineDerivOn I)).add_zeroth (hc.memLpLoc_deriv_apply I) hpq
  exact (isWeakCRSolution_congr_ae .rfl .rfl .rfl .rfl
    (.of_forall fun z => by abel)).1 hT

/-- **Interior `W^{k+1,q}` regularity** (McDuff–Salamon, Proposition B.4.9). Let `p > 2`, let
`J ∈ W^{1,p}_loc` with `J² = -1` and `S ∈ Lᵖ_loc`, and let `ξ ∈ L^q_loc` be a weak solution of
`∂_s ξ + J ∂_t ξ + S ξ = η` with `1/p + 1/q < 1` and `q ≤ p`. If moreover `J, S ∈ W^{k,p}_loc` and
`η ∈ W^{k,q}_loc`, then `ξ ∈ W^{k+1,q}_loc`.

For `k = 0` this is `TauCeti.IsWeakCRSolution.memWkpLoc_one_of_le` with `r = q`. -/
theorem memWkpLoc_succ [FiniteDimensional ℝ V] {p q : ℝ≥0} {k : ℕ}
    (h : IsWeakCRSolution q Ω J DJ S ξ η) (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hp : 2 < p) (hJ2 : ∀ᵐ z ∂volume.restrict Ω, J z * J z = -1)
    (hpq : (p : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1) (hqp : q ≤ p) (hJ : MemWkpLoc p Ω k J)
    (hS : MemWkpLoc p Ω k S) (hη : MemWkpLoc q Ω k η) : MemWkpLoc q Ω (k + 1) ξ := by
  have hq : 1 < q := by
    have : (1 : ℝ≥0∞) < q := ENNReal.inv_lt_one.1 (le_add_self.trans_lt hpq)
    exact_mod_cast this
  induction k generalizing J DJ S ξ η with
  | zero =>
    exact h.memWkpLoc_one_of_le hc (by exact_mod_cast hp) hJ2 hpq (by exact_mod_cast hq)
      ENNReal.coe_ne_top (by exact_mod_cast hqp) (memWkpLoc_zero_iff.1 hη)
  | succ k ih =>
    -- `ξ ∈ W^{k+1,q}_loc` by the induction hypothesis.
    have hξ := ih h hc hJ2 hJ.of_succ hS.of_succ hη.of_succ
    obtain ⟨Dξ, hDξ, hDξk⟩ := hξ.exists_weakFDeriv_of_isOpen
    obtain ⟨DS, hDS, hDSk⟩ := hS.exists_weakFDeriv_of_isOpen
    obtain ⟨Dη, hDη, hDηk⟩ := hη.exists_weakFDeriv_of_isOpen
    have hDJk : MemWkpLoc p Ω k DJ := hJ.memWkpLoc_of_hasWeakFDerivOn hc.hasWeakFDerivOn
    -- `∂_t ξ` solves an equation of the same kind with data one order lower, so
    -- `∂_t ξ ∈ W^{k+1,q}_loc` by the induction hypothesis.
    have hT := h.apply_I_of_hasWeakFDerivOn hc hpq.le ENNReal.coe_ne_top ENNReal.coe_ne_top hDS
      hDSk.memLpLoc hDξ hDξk.memLpLoc hDη
    have hDSξ : MemWkpLoc q Ω k (fun z => DS z I (ξ z)) := by
      have hDSI := hDSk.clm_comp (apply ℝ (V →L[ℝ] V) I)
      cases k with
      | zero =>
        let _ : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq.le⟩
        exact memWkpLoc_zero_iff.2 (hDSI.memLpLoc.bilin_of_memWkpLoc
          (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hp hqp hξ)
      | succ k => exact hDSI.clm_apply_succ hp hq hqp hξ.of_succ
    have hcoeff : IsSobolevCRCoefficients p Ω J DJ (fun z => S z + DJ z I) :=
      ⟨hc.hasWeakFDerivOn, hc.memLpLoc_coeff, hc.memLpLoc_deriv,
        hc.memLpLoc_zeroth.add (hc.memLpLoc_deriv_apply I)⟩
    have hTk : MemWkpLoc q Ω (k + 1) (fun z => Dξ z I) :=
      ih hT hcoeff hJ2 hJ.of_succ
        (hS.of_succ.add (hDJk.clm_comp (apply ℝ (V →L[ℝ] V) I)))
        ((hDηk.clm_comp (apply ℝ V I)).sub hDSξ)
    -- `∂_s ξ = η - J ∂_t ξ - S ξ` almost everywhere, which is in `W^{k+1,q}_loc`.
    have heq := (hc.isWeakCRSolution_iff_ae hpq.le ENNReal.coe_ne_top ENNReal.coe_ne_top hDξ
      hξ.memLpLoc hDξk.memLpLoc h.locallyIntegrableOn).1 h
    have h1 : MemWkpLoc q Ω (k + 1) (fun z => Dξ z 1) :=
      ((hη.sub (hJ.clm_apply_succ hp hq hqp hTk)).sub (hS.clm_apply_succ hp hq hqp hξ)).congr_ae
        (heq.mono fun z hz => by simp only [Pi.sub_apply, ← hz]; abel)
    refine memWkpLoc_succ_iff_of_isOpen.2 ⟨hξ.memLpLoc, Dξ, hDξ, ?_⟩
    rw [fun_eq_smulRightL_reCLM_add_smulRightL_imCLM Dξ]
    exact (h1.clm_comp _).add (hTk.clm_comp _)

end IsWeakCRSolution

end TauCeti

end
