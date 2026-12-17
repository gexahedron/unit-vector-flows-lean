/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Sobolev test fields for interior elliptic regularity

Compactly supported Sobolev fields can be mollified by normalized bumps while keeping all
the mollifications in one compact subset of the open set. The pairings of these test functions
and their derivatives pass to the limit by Hölder's inequality and the approximate identity.
This also gives symmetry of mixed derivatives tested against Sobolev fields.

Adapted from Tau Ceti's `Analysis.Sobolev.Mollification.TestField`.
-/

public noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace Metric Filter
open LineDeriv
open scoped InnerProductSpace ContDiff Convolution ENNReal Distributions Topology LineDeriv

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Opens E} {s : ℝ≥0∞}
  {ψ : E → V} {Dψ : E → E →L[ℝ] V}

private theorem conjExponent_le_of_inv_add_inv_le_one {p q : ℝ≥0∞}
    (hpq : p⁻¹ + q⁻¹ ≤ 1) : p.conjExponent ≤ q := by
  have hp : 1 ≤ p := ENNReal.inv_le_one.1 (le_self_add.trans hpq)
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h : p⁻¹ + p.conjExponent⁻¹ = 1 := by
    rw [ENNReal.HolderTriple.inv_add_inv_eq_inv p p.conjExponent 1, inv_one]
  exact ENNReal.inv_le_inv.1 (ENNReal.le_of_add_le_add_left
    (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hp).ne') (h ▸ hpq))

omit [FiniteDimensional ℝ E] [HasContDiffBump E] [μ.IsAddHaarMeasure] in
/-- Pairing two directional weak derivatives with the mixed derivatives of a test function
gives the same integral in either order. -/
theorem HasWeakLineDerivOn.integral_inner_lineDeriv_comm [FiniteDimensional ℝ V]
    {f f₁ f₂ : E → V} {v w : E} (h₁ : HasWeakLineDerivOn μ Ω f f₁ v)
    (h₂ : HasWeakLineDerivOn μ Ω f f₂ w) (φ : 𝓓(Ω, V)) :
    ∫ x, ⟪lineDeriv ℝ (φ : E → V) x w, f₁ x⟫_ℝ ∂μ =
      ∫ x, ⟪lineDeriv ℝ (φ : E → V) x v, f₂ x⟫_ℝ ∂μ := by
  have e₁ := h₁.integral_inner_lineDeriv_eq_neg (∂_{w} φ)
  have e₂ := h₂.integral_inner_lineDeriv_eq_neg (∂_{v} φ)
  simp only [TestFunction.lineDeriv_lineDerivOp_comm φ w v] at e₁
  simpa only [TestFunction.lineDerivOp_apply, neg_inj] using e₁.symm.trans e₂

omit [HasContDiffBump E] [μ.IsAddHaarMeasure] in
/-- A directional evaluation of a weak Fréchet derivative vanishes outside the support. -/
theorem HasWeakFDerivOn.ae_apply_eq_zero_of_notMem_tsupport
    (hψ : HasWeakFDerivOn μ Ω ψ Dψ) (c : E) :
    ∀ᵐ z ∂μ.restrict Ω, z ∉ tsupport ψ → Dψ z c = 0 :=
  (hψ.hasWeakLineDerivOn c).ae_eq_zero_of_isOpen (isClosed_tsupport ψ).isOpen_compl
    (.of_forall fun _ hz => image_eq_zero_of_notMem_tsupport hz)

/-- **Mollifying a compactly supported Sobolev field.** Let `ψ ∈ Lᵖ` be supported in a compact
subset of `Ω`, with a weak derivative `Dψ ∈ Lˢ(Ω)`, `1 ≤ p, s`. Then there are a compact
measurable set `K' ⊆ Ω` containing the support of `ψ`, normalized bumps `ρ n` with radii tending
to zero, and test functions `φ n = ρ n ⋆ ψ` on `Ω`, supported in `K'`, whose derivatives on `K'`
are the mollifications `ρ n ⋆ Dψ` of the zero extension of `Dψ`. -/
theorem HasWeakFDerivOn.exists_seq_testFunction_convolution_normed
    (hψ : HasWeakFDerivOn μ Ω ψ Dψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    {p : ℝ≥0∞} (hψp : MemLp ψ p μ) (hp : 1 ≤ p) (hDψ : MemLp Dψ s (μ.restrict Ω)) (hs : 1 ≤ s) :
    ∃ K' : Set E, IsCompact K' ∧ MeasurableSet K' ∧ K' ⊆ Ω ∧ tsupport ψ ⊆ K' ∧
      ∃ (ρ : ℕ → ContDiffBump (0 : E)) (φ : ℕ → 𝓓(Ω, V)),
        Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) ∧
        (∀ n, ⇑(φ n) = (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) ∧
        (∀ n, tsupport (φ n : E → V) ⊆ K') ∧
        ∀ n, ∀ z ∈ K', fderiv ℝ (φ n : E → V) z =
          ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator Dψ) z := by
  have := (hψ.hasWeakLineDerivOn (0 : E)).completeSpace
  obtain ⟨r, hr, hrΩ⟩ := hψc.isCompact.exists_cthickening_subset_open Ω.isOpen hψΩ
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  let K := cthickening δ (tsupport ψ)
  have hball (z : E) (hz : z ∈ K) : closedBall z δ ⊆ Ω := by
    refine (closedBall_subset_cthickening hz _).trans
      ((cthickening_cthickening_subset hδ.le hδ.le _).trans ?_)
    simpa only [δ, add_halves] using hrΩ
  have hKΩ : K ⊆ Ω := fun z hz => hball z hz (mem_closedBall_self hδ.le)
  let ρ (n : ℕ) : ContDiffBump (0 : E) := ContDiffBump.shrinking hδ n
  let g (n : ℕ) := (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ
  have hradius (n : ℕ) : (ρ n).rOut ≤ δ := by
    change (ContDiffBump.shrinking (c := (0 : E)) hδ n).rOut ≤ δ
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_self hδ.le (by simp)
  have hsupp (n : ℕ) : tsupport (g n) ⊆ K := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 <|
      ContDiffBump.tsupport_normed_convolution_subset (ρ n) hz
    refine mem_cthickening_of_dist_le _ _ _ _ hb ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (mem_closedBall_zero_iff.1 ha).trans (hradius n)
  let φ (n : ℕ) : 𝓓(Ω, V) := ⟨g n,
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      (hψp.locallyIntegrable hp),
    hψc.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport _) (hsupp n),
    (hsupp n).trans hKΩ⟩
  refine ⟨K, hψc.isCompact.cthickening, isClosed_cthickening.measurableSet, hKΩ,
    self_subset_cthickening _, ρ, φ, ContDiffBump.tendsto_rOut_shrinking hδ,
    fun n => rfl, hsupp, fun n z hz => ?_⟩
  have hψΩ' : (Ω : Set E).indicator ψ = ψ :=
    indicator_eq_self.2 ((subset_tsupport ψ).trans hψΩ)
  have heq := hψ.fderiv_indicator_convolution_normed (hψp.restrict Ω) hDψ hp hs (ρ n) z
    ((closedBall_subset_closedBall (hradius n)).trans (hball z hz))
  rw [hψΩ', convolution_flip, convolution_flip] at heq
  exact heq

/-- **Pairings of mollifications converge.** Let `φ n = ρ n ⋆ ψ` be test functions on `Ω`, the
mollifications of a bounded field `ψ` by normalized bumps `ρ n` with radii tending to zero,
supported in a measurable set `K'`. Then for every field `a` integrable on `K'`,
`∫ ⟪φ n, a⟫ → ∫_{K'} ⟪ψ, a⟫`. -/
theorem tendsto_integral_inner_mollify [CompleteSpace V] {K' : Set E} (hK'm : MeasurableSet K')
    {ρ : ℕ → ContDiffBump (0 : E)} (hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0))
    {φ : ℕ → 𝓓(Ω, V)} (hφ : ∀ n, ⇑(φ n) = (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ)
    (hφs : ∀ n, tsupport (φ n : E → V) ⊆ K') (hψb : MemLp ψ ⊤ μ) {a : E → V}
    (ha : IntegrableOn a K' μ) :
    Tendsto (fun n => ∫ z, ⟪(φ n : E → V) z, a z⟫_ℝ ∂μ) atTop
      (𝓝 (∫ z in K', ⟪ψ z, a z⟫_ℝ ∂μ)) := by
  have : ENNReal.HolderConjugate ∞ 1 := ENNReal.HolderConjugate.top_one
  have := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).tendsto_integral_bilin_normed_convolution
    (p := ∞) (q := 1) hρ
    (memLp_one_iff_integrable.2 ((integrable_indicator_iff hK'm).2 ha)) hψb
  convert this using 1
  · funext n
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [innerSL_apply_apply, ← hφ n]
    by_cases hz : z ∈ K'
    · rw [indicator_of_mem hz, real_inner_comm]
    · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport fun h' => hz (hφs n h'),
        inner_zero_left, inner_zero_left]
  · rw [← integral_indicator hK'm]
    congr 1
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [innerSL_apply_apply]
    by_cases hz : z ∈ K'
    · rw [indicator_of_mem hz, indicator_of_mem hz, real_inner_comm]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, inner_zero_left]

/-- **Pairings of mollified derivatives converge.** Let `φ n` be test functions on `Ω` supported in
a measurable set `K' ⊆ Ω`, whose derivatives on `K'` are the mollifications of the zero extension
of a field `Dψ ∈ Lˢ(Ω)` by normalized bumps `ρ n` with radii tending to zero. Then for every
direction `c` and every field `a` in the conjugate exponent on `K'`,
`∫ ⟪∂_c φ n, a⟫ → ∫_{K'} ⟪Dψ c, a⟫`. -/
theorem tendsto_integral_inner_fderiv_mollify [CompleteSpace V] {K' : Set E}
    (hK'm : MeasurableSet K') (hK'Ω : K' ⊆ Ω) [Fact (1 ≤ s)] {ρ : ℕ → ContDiffBump (0 : E)}
    (hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0)) {φ : ℕ → 𝓓(Ω, V)}
    (hφs : ∀ n, tsupport (φ n : E → V) ⊆ K')
    (hderiv : ∀ n, ∀ z ∈ K', fderiv ℝ (φ n : E → V) z =
      ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator Dψ) z)
    (hDψ : MemLp Dψ s (μ.restrict Ω)) (c : E) {a : E → V}
    (ha : MemLp a s.conjExponent (μ.restrict K')) :
    Tendsto (fun n => ∫ z, ⟪fderiv ℝ (φ n : E → V) z c, a z⟫_ℝ ∂μ) atTop
      (𝓝 (∫ z in K', ⟪Dψ z c, a z⟫_ℝ ∂μ)) := by
  let B : V →L[ℝ] (E →L[ℝ] V) →L[ℝ] ℝ := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).bilinearComp
    (ContinuousLinearMap.id ℝ V) (ContinuousLinearMap.apply ℝ V c)
  have hB : ∀ w M, B w M = ⟪w, M c⟫_ℝ := fun w M => by simp [B]
  have := B.tendsto_integral_bilin_normed_convolution hρ
    ((memLp_indicator_iff_restrict hK'm.nullMeasurableSet).2 ha)
    ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 hDψ)
  convert this using 1
  · funext n
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ K'
    · rw [indicator_of_mem hz, hB, hderiv n z hz, real_inner_comm]
    · rw [indicator_of_notMem hz, map_zero, zero_apply,
        fderiv_of_notMem_tsupport ℝ fun h' => hz (hφs n h'), zero_apply,
        inner_zero_left]
  · rw [← integral_indicator hK'm]
    congr 1
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ K'
    · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem (hK'Ω hz), hB,
        real_inner_comm]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, map_zero,
        zero_apply]

/-- **Mixed weak derivatives commute against Sobolev test fields.** Let `ξ` have a weak derivative
`Dξ` on `Ω` that is `L^q` on compact subsets of `Ω`. Let `ψ` be compactly supported in `Ω`, with a
weak derivative `Dψ ∈ Lˢ(Ω)`, where `1/s + 1/q ≤ 1`. Then for all directions `v` and `w`,

`∫_Ω ⟪Dψ v, Dξ w⟫ = ∫_Ω ⟪Dψ w, Dξ v⟫`.

For a test function `ψ` both sides are `-∫ ⟪∂_w ∂_v ψ, ξ⟫`; no second derivative of `ξ` or `ψ`
is assumed to exist. -/
theorem HasWeakFDerivOn.setIntegral_inner_apply_comm [FiniteDimensional ℝ V] {q : ℝ≥0∞}
    {ξ : E → V} {Dξ : E → E →L[ℝ] V} (hξ : HasWeakFDerivOn μ Ω ξ Dξ)
    (hDξ : ∀ K, IsCompact K → K ⊆ Ω → MemLp Dξ q (μ.restrict K))
    (hψ : HasWeakFDerivOn μ Ω ψ Dψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hDψ : MemLp Dψ s (μ.restrict Ω)) (hsq : s⁻¹ + q⁻¹ ≤ 1) (v w : E) :
    ∫ z in Ω, ⟪Dψ z v, Dξ z w⟫_ℝ ∂μ = ∫ z in Ω, ⟪Dψ z w, Dξ z v⟫_ℝ ∂μ := by
  have hs1 : 1 ≤ s := ENNReal.inv_le_one.1 (le_self_add.trans hsq)
  have : Fact (1 ≤ s) := ⟨hs1⟩
  -- `ψ` is integrable, being locally integrable on `Ω` and supported in a compact subset of `Ω`.
  have hψ1 : MemLp ψ 1 μ := memLp_one_iff_integrable.2 <|
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).1
      (hψ.locallyIntegrableOn.integrableOn_compact_subset hψΩ hψc.isCompact)
  obtain ⟨K', hK'c, hK'm, hK'Ω, hψK', ρ, φ, hρ, -, hφs, hderiv⟩ :=
    hψ.exists_seq_testFunction_convolution_normed hψc hψΩ hψ1 le_rfl hDψ hs1
  have : IsFiniteMeasure (μ.restrict K') := isFiniteMeasure_restrict.2 hK'c.measure_lt_top.ne
  have hDξK (c : E) : MemLp (fun z => Dξ z c) s.conjExponent (μ.restrict K') :=
    ((hDξ K' hK'c hK'Ω).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ V c)).mono_exponent
      (conjExponent_le_of_inv_add_inv_le_one hsq)
  -- Pass to the limit in the symmetry for the mollifications of `ψ`.
  have hK' : ∫ z in K', ⟪Dψ z v, Dξ z w⟫_ℝ ∂μ = ∫ z in K', ⟪Dψ z w, Dξ z v⟫_ℝ ∂μ :=
    tendsto_nhds_unique (tendsto_integral_inner_fderiv_mollify hK'm hK'Ω hρ hφs hderiv hDψ v
      (hDξK w)) ((tendsto_integral_inner_fderiv_mollify hK'm hK'Ω hρ hφs hderiv hDψ w
        (hDξK v)).congr fun n => by
          simpa only [TestFunction.lineDeriv_eq_fderiv] using
            (hξ.hasWeakLineDerivOn v).integral_inner_lineDeriv_comm (hξ.hasWeakLineDerivOn w)
              (φ n))
  -- Both integrands vanish almost everywhere on `Ω` off `K'`.
  have hDψ0 (c d : E) : ∀ᵐ z ∂μ, z ∈ (Ω : Set E) \ K' → ⟪Dψ z c, Dξ z d⟫_ℝ = 0 := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1
      (hψ.ae_apply_eq_zero_of_notMem_tsupport c)] with z hz hzΩ
    simp [hz hzΩ.1 fun h' => hzΩ.2 (hψK' h')]
  have hΩm : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩm hK'Ω (hDψ0 v w),
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩm hK'Ω (hDψ0 w v), hK']

end TauCeti
