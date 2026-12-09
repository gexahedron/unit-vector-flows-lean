/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Weak
public import JainFirst.UniformEllipticNorm
import JainFirst.UniformEllipticDivergence
import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
import JainFirst.UniformEllipticLaplace
import TauCeti.Analysis.Sobolev.Local.SobolevEmbedding
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Topology.Sets.Opens

/-!
# A uniform interior estimate for weak Cauchy–Riemann solutions

The constant in the W¹,ʳ estimate depends on the coordinate windows, exponents and a
bound for the coefficients in W¹,ᵖ × Lᵖ. It is independent of the solution and of the
particular coefficient fields. This backports the order-zero quantitative estimate
from Tau Ceti's newer `RoughCoefficients/Estimate` module to the pinned toolchain.

The nonlinear iteration and the uniform boundary estimates are separate requirements.
-/

public noncomputable section

open MeasureTheory TopologicalSpace Complex Set
open scoped ENNReal NNReal

namespace TauCeti

private theorem eLpNorm_clm_apply_le {α V W : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure α} {f : α → V →L[ℝ] W} {g : α → V} {a b c : ℝ≥0∞}
    [ENNReal.HolderTriple a b c] (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ f x (g x)) c μ ≤ eLpNorm f a μ * eLpNorm g b μ := by
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := a) (q := b)
    (fun (A : V →L[ℝ] W) (v : V) ↦ A v) 1 isBoundedBilinearMap_apply.continuous hf hg
    (.of_forall fun x ↦ by simpa using (f x).le_opNorm (g x))

private theorem eLpNorm_clm_apply_const_le {α V W : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure α} {f : α → V →L[ℝ] W} {p : ℝ≥0∞} (v : V) :
    eLpNorm (fun x ↦ f x v) p μ ≤ ‖v‖₊ * eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (f := fun x ↦ f x v) (g := f)
      (c := ‖v‖₊) ((ContinuousLinearMap.apply ℝ W v).continuous.comp_aestronglyMeasurable hf)
      (.of_forall fun x ↦ by simpa [mul_comm] using (f x).le_opNNNorm v) p
    simpa [ENNReal.smul_def] using h
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by simpa using hv)]
    exact le_top

private theorem exists_holderTriple_le {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ ≤ r⁻¹) :
    ∃ q', ENNReal.HolderTriple p q' r ∧ q' ≤ q := by
  rcases eq_or_ne p 0 with rfl | hp
  · obtain rfl : r = 0 := ENNReal.inv_eq_top.1 (top_le_iff.1 (by simpa using hpqr))
    exact ⟨0, inferInstance, zero_le⟩
  refine ⟨(r⁻¹ - p⁻¹)⁻¹,
    ENNReal.HolderTriple.of_le (ENNReal.inv_le_inv.1 (le_self_add.trans hpqr)),
    ENNReal.inv_le_inv.1 ?_⟩
  rw [inv_inv]
  exact ENNReal.le_sub_of_add_le_left (ENNReal.inv_ne_top.2 hp) hpqr

private theorem exists_eLpNorm_le_mul_eLpNorm_of_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {p q : ℝ≥0∞}
    (hpq : p ≤ q) : ∃ c : ℝ≥0, ∀ f : α → E, eLpNorm f p μ ≤ c * eLpNorm f q μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine ⟨1, fun f ↦ ?_⟩
    by_cases hf : AEStronglyMeasurable f μ
    · rw [eLpNorm_exponent_zero hf]
      exact zero_le
    · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  rcases eq_zero_or_neZero μ with rfl | _
  · exact ⟨0, fun f ↦ by simp⟩
  refine ⟨(μ Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toNNReal, fun f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_ne_zero (NeZero.ne _)
    (measure_ne_top μ _)), mul_comm]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hpq (pos_iff_ne_zero.2 hp0)

private theorem memLpLoc_top_coeff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {p : ℝ≥0∞} {J S : ℂ → V →L[ℝ] V}
    {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hp : 2 < p) : MemLpLoc ⊤ Ω J := by
  have hJ : MemWkpLoc p Ω (0 + 1) J := memWkpLoc_succ_iff_of_isOpen.2
    ⟨hc.memLpLoc_coeff, DJ, hc.hasWeakFDerivOn, memWkpLoc_zero_iff.2 hc.memLpLoc_deriv⟩
  obtain ⟨g, hg, hgeq⟩ := hJ.exists_contDiffOn_ae_eq hp
  exact hg.continuousOn.memLpLoc.congr_ae hgeq.symm


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {p q r : ℝ≥0∞}

/-- The final bookkeeping of the order-zero estimate:
`C ((1 + k) a + 3 (1 + k) m (c b) + b) ≤ C (2 + k + 3 (1 + k) m c) (a + b)`. -/
private theorem mul_add_le_mul_mul_add (C k m c a b : ℝ≥0∞) :
    C * ((1 + k) * a + 3 * (1 + k) * m * (c * b) + b) ≤
      C * (2 + k + 3 * (1 + k) * m * c) * (a + b) :=
  calc C * ((1 + k) * a + 3 * (1 + k) * m * (c * b) + b)
      ≤ C * ((1 + k) * a + 3 * (1 + k) * m * (c * b) + b +
          ((3 * (1 + k) * m * c + 1) * a + (1 + k) * b)) := mul_le_mul_right le_self_add _
    _ = C * (2 + k + 3 * (1 + k) * m * c) * (a + b) := by ring

section DivergenceData

variable {μ : Measure ℂ} [ENNReal.HolderTriple p q r] {J S : ℂ → V →L[ℝ] V}
  {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}

omit [CompleteSpace V] in
/-- Hölder's inequality for `z ↦ DJ z c (w z)` with `‖c‖ = 1`, `DJ ∈ Lᵖ` and `w ∈ L^q`. -/
private theorem eLpNorm_apply_apply_le {c : ℂ} (hc : ‖c‖ = 1) {w : ℂ → V}
    (hDJ : AEStronglyMeasurable DJ μ) (hw : AEStronglyMeasurable w μ) :
    eLpNorm (fun z => DJ z c (w z)) r μ ≤ eLpNorm DJ p μ * eLpNorm w q μ :=
  (eLpNorm_clm_apply_le (a := p) (b := q)
    ((ContinuousLinearMap.apply ℝ (V →L[ℝ] V) c).continuous.comp_aestronglyMeasurable hDJ)
    hw).trans (mul_le_mul_left ((eLpNorm_clm_apply_const_le (p := p) (f := DJ) c).trans_eq
      (by rw [show ‖c‖₊ = 1 from NNReal.eq (by simpa using hc), ENNReal.coe_one, one_mul])) _)

omit [CompleteSpace V] in
/-- The `Lʳ` bound for the divergence-form data `f = η + (∂_t J) ξ - S ξ` and
`g = -J f - (∂_s J) ξ - (∂_t J) (J ξ)` together, in terms of bounds `k` for `‖J‖_{L^∞}`, `m` for
`‖DJ‖_{Lᵖ}` and `‖S‖_{Lᵖ}`, `a` for `‖η‖_{Lʳ}` and `x` for `‖ξ‖_{L^q}`. -/
private theorem eLpNorm_divergenceForm_add_le (hr : 1 ≤ r) (hJ : AEStronglyMeasurable J μ)
    (hDJ : AEStronglyMeasurable DJ μ) (hS : AEStronglyMeasurable S μ)
    (hξ : AEStronglyMeasurable ξ μ) (hη : AEStronglyMeasurable η μ) {k m a x : ℝ≥0∞}
    (hJk : eLpNorm J ∞ μ ≤ k) (hDJm : eLpNorm DJ p μ ≤ m) (hSm : eLpNorm S p μ ≤ m)
    (hηa : eLpNorm η r μ ≤ a) (hξx : eLpNorm ξ q μ ≤ x) :
    eLpNorm (fun z => η z + DJ z I (ξ z) - S z (ξ z)) r μ +
      eLpNorm (fun z => -J z (η z + DJ z I (ξ z) - S z (ξ z)) - DJ z 1 (ξ z) -
        DJ z I (J z (ξ z))) r μ ≤ (1 + k) * a + 3 * (1 + k) * m * x := by
  have hA : Continuous fun y : (V →L[ℝ] V) × V => y.1 y.2 := isBoundedBilinearMap_apply.continuous
  have hJξm : AEStronglyMeasurable (fun z => J z (ξ z)) μ :=
    hA.comp_aestronglyMeasurable (hJ.prodMk hξ)
  have hDJIm : AEStronglyMeasurable (fun z => DJ z I) μ :=
    (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) I).continuous.comp_aestronglyMeasurable hDJ
  have hFm : AEStronglyMeasurable (fun z => η z + DJ z I (ξ z) - S z (ξ z)) μ :=
    (hη.add (hA.comp_aestronglyMeasurable (hDJIm.prodMk hξ))).sub
      (hA.comp_aestronglyMeasurable (hS.prodMk hξ))
  have hF : eLpNorm (fun z => η z + DJ z I (ξ z) - S z (ξ z)) r μ ≤ a + m * x + m * x :=
    (eLpNorm_sub_le hr).trans (add_le_add ((eLpNorm_add_le hr).trans (add_le_add hηa
      ((eLpNorm_apply_apply_le (q := q) norm_I hDJ hξ).trans (mul_le_mul' hDJm hξx))))
      ((eLpNorm_clm_apply_le (a := p) (b := q) hS hξ).trans (mul_le_mul' hSm hξx)))
  have hJF : eLpNorm (fun z => -J z (η z + DJ z I (ξ z) - S z (ξ z))) r μ ≤
      k * (a + m * x + m * x) := by
    refine (eLpNorm_neg (fun z => J z (η z + DJ z I (ξ z) - S z (ξ z))) r μ).le.trans ?_
    exact (eLpNorm_clm_apply_le (a := ∞) (b := r) hJ hFm).trans (mul_le_mul' hJk hF)
  have hG := (eLpNorm_sub_le hr).trans (add_le_add ((eLpNorm_sub_le hr).trans (add_le_add hJF
    ((eLpNorm_apply_apply_le (q := q) norm_one hDJ hξ).trans (mul_le_mul' hDJm hξx))))
    ((eLpNorm_apply_apply_le (q := q) norm_I hDJ hJξm).trans (mul_le_mul' hDJm
      ((eLpNorm_clm_apply_le (a := ∞) (b := q) hJ hξ).trans (mul_le_mul' hJk hξx)))))
  refine (add_le_add hF hG).trans_eq ?_
  ring

end DivergenceData

/-- **The order-zero interior estimate for real Cauchy–Riemann equations with Sobolev
coefficients** (McDuff–Salamon, Lemma B.4.6). Let `V` be finite-dimensional, `p > 2`,
`1 < r < ∞` and `1/p + 1/q ≤ 1/r`, let `U` have compact closure in `Ω`, and let `M ≥ 0`. There is
a constant `C` such that for all coefficients `J ∈ W^{1,p}(Ω)` with `J² = -1` almost everywhere
and `S ∈ Lᵖ(Ω)`, in the sense of `TauCeti.IsSobolevCRCoefficients`, with
`‖J‖_{W^{1,p}(Ω)} ≤ M` and `‖S‖_{Lᵖ(Ω)} ≤ M`, every weak solution `ξ ∈ L^q_loc` of
`∂_s ξ + J ∂_t ξ + S ξ = η` on `Ω` with `η ∈ Lʳ_loc` satisfies
`‖ξ‖_{W^{1,r}(U)} ≤ C (‖η‖_{Lʳ(Ω)} + ‖ξ‖_{L^q(Ω)})`.

The constant depends only on `p`, `q`, `r`, `U`, `Ω`, `V` and `M`, and not on `(J, S)`: one
constant serves every pair of coefficients in a bounded set. -/
theorem exists_eLpNormWkp_one_le_of_isWeakCRSolution [FiniteDimensional ℝ V] (hp : 2 < p)
    (hpqr : p⁻¹ + q⁻¹ ≤ r⁻¹) (hr : 1 < r) (hr_top : r ≠ ⊤) {U : Set ℂ}
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (J S : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (ξ η : ℂ → V),
      IsWeakCRSolution q Ω J DJ S ξ η → IsSobolevCRCoefficients p Ω J DJ S →
      (∀ᵐ z ∂volume.restrict Ω, J z * J z = -1) → eLpNormWkp p Ω 1 J ≤ M →
      eLpNorm S p (volume.restrict Ω) ≤ M → MemLpLoc r Ω η →
      eLpNormWkp r U 1 ξ ≤ C * (eLpNorm η r (volume.restrict Ω) +
        eLpNorm ξ q (volume.restrict Ω)) := by
  have hr1 : 1 ≤ r := hr.le
  have hpq1 : p⁻¹ + q⁻¹ ≤ 1 := hpqr.trans (ENNReal.inv_le_one.2 hr1)
  have hq1 : 1 ≤ q := ENNReal.inv_le_one.1 (le_add_self.trans hpq1)
  obtain ⟨q', _, hq'q⟩ := exists_holderTriple_le hpqr
  -- An intermediate open set `W` with `closure U ⊆ W` and `closure W` compact in `Ω`.
  obtain ⟨W, hUW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hUc hUΩ
  have hWle : W ≤ Ω := subset_closure.trans hWΩ
  -- The Laplace estimate and Morrey bound on `W`, and `L^{q'}(W)` against `L^q(W)`.
  obtain ⟨CL, hCL⟩ := exists_eLpNormWkp_one_le_of_integral_laplacian_smul_eq (V := V) hr hr_top
    hq1 hUc hUW
  obtain ⟨Cm, hCm⟩ := exists_eLpNorm_top_le_mul_eLpNormWkp_one (F := V →L[ℝ] V) hp hWc hWΩ
  have : IsFiniteMeasure (volume.restrict (W : Set ℂ)) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne
  obtain ⟨c, hc⟩ := exists_eLpNorm_le_mul_eLpNorm_of_le (μ := volume.restrict (W : Set ℂ))
    (E := V) hq'q
  refine ⟨CL * (2 + Cm * M + 3 * (1 + Cm * M) * M * c),
    fun J S DJ ξ η h hco hJ2 hJM hSM hη => ?_⟩
  set μ := volume.restrict (W : Set ℂ)
  have hμ : μ ≤ volume.restrict Ω := Measure.restrict_mono hWle le_rfl
  have hW : IsWeakCRSolution q W J DJ S ξ η := h.mono hWle
  have hcW : IsSobolevCRCoefficients p W J DJ S :=
    ⟨hco.hasWeakFDerivOn.mono hWle, hco.memLpLoc_coeff.mono_set hWle,
      hco.memLpLoc_deriv.mono_set hWle, hco.memLpLoc_zeroth.mono_set hWle⟩
  have hJb := memLpLoc_top_coeff hcW hp
  have : ENNReal.HolderTriple p q (p⁻¹ + q⁻¹)⁻¹ := .of p q
  have hrt : r ≤ (p⁻¹ + q⁻¹)⁻¹ := ENNReal.le_inv_iff_le_inv.2 hpqr
  have hmain := hCL ξ _ _ (hW.memLpLoc.locallyIntegrableOn hq1 W.isOpen.isLocallyClosed)
    (hW.memLpLoc_divergenceForm_fst hcW hrt (hη.mono_set hWle))
    (hW.memLpLoc_divergenceForm_snd hcW hJb hrt (hη.mono_set hWle))
    (hW.integral_laplacian_smul_eq hcW hJb (ae_mono hμ hJ2) hpq1)
  -- Bounds for the factors on `W`.
  have hm {s : ℝ≥0∞} {u : ℂ → V →L[ℝ] V} (hu : MemLpLoc s Ω u) : AEStronglyMeasurable u μ :=
    (hu.memLp_restrict_of_isCompact_closure hWc hWΩ).aestronglyMeasurable
  have hmV {s : ℝ≥0∞} {u : ℂ → V} (hu : MemLpLoc s Ω u) : AEStronglyMeasurable u μ :=
    (hu.memLp_restrict_of_isCompact_closure hWc hWΩ).aestronglyMeasurable
  have hJk : eLpNorm J ∞ μ ≤ (Cm * M : ℝ≥0) := (hCm J).trans (by rw [ENNReal.coe_mul]; gcongr)
  have hDJM : eLpNorm DJ p μ ≤ M := (eLpNorm_mono_measure _ hμ).trans
    ((eLpNormWkp_zero (f := DJ) ▸
      eLpNormWkp_le_eLpNormWkp_succ_of_hasWeakFDerivOn (k := 0) hco.hasWeakFDerivOn).trans hJM)
  have hdata := eLpNorm_divergenceForm_add_le (q := q') hr1 (hm hco.memLpLoc_coeff)
    (hco.memLpLoc_deriv.memLp_restrict_of_isCompact_closure hWc hWΩ).aestronglyMeasurable
    (hm hco.memLpLoc_zeroth) (hmV h.memLpLoc) (hmV hη) hJk hDJM
    ((eLpNorm_mono_measure _ hμ).trans hSM) (eLpNorm_mono_measure _ hμ)
    ((hc ξ).trans (mul_le_mul_right (eLpNorm_mono_measure _ hμ) _))
  -- Collect the terms.
  refine hmain.trans ((mul_le_mul_right (add_le_add hdata (eLpNorm_mono_measure _ hμ)) _).trans ?_)
  convert mul_add_le_mul_mul_add CL _ M c _ _ using 2
  push_cast
  ring


end TauCeti
