module

public import JainFirst.PolygonArea
public import JainFirst.StripEndConvergence
public import TauCeti.Geometry.Symplectic.Manifold.Energy
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Symplectic area of an unperturbed strip

The normalized metric energy of a pseudoholomorphic strip is its integrated symplectic
area density. A smooth capped exhaustion representing a single labelled polygon class
then computes the area of that class, provided the cap contributions tend to zero.
-/

public noncomputable section

open CategoryTheory Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "S" => Set.prod (Set.univ : Set ℝ) (Set.Icc (0 : ℝ) 1)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

/-- The pullback symplectic density of a strip in the orientation from s followed by t. -/
def stripSymplecticAreaDensity (σ : SmoothTwoForm I M) (u : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ :=
  σ.val (u z) ![mfderivWithin P I u S z (1, 0), mfderivWithin P I u S z (0, 1)]

/-- The normalized metric energy of an unperturbed strip, allowing infinite energy. -/
def stripMetricEnergy (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (u : ℝ × ℝ → M) : ℝ≥0∞ :=
  σ.stdComplexLineEnergy J u (fun z ↦ (mfderivWithin P I u S z).toLinearMap)
    (volume.restrict S)

/-- A pseudoholomorphic strip has normalized energy equal to its extended area integral. -/
theorem stripMetricEnergy_eq_lintegral_area {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} {u : ℝ × ℝ → M}
    (hu : ∀ z ∈ S,
      IsPseudoholomorphicWithinAt (SmoothAlmostComplexStructure.product ℝ) J u S z) :
    stripMetricEnergy σ J u = ∫⁻ z in S, ENNReal.ofReal (stripSymplecticAreaDensity σ u z) := by
  have hdiff : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  unfold stripMetricEnergy
  refine (SmoothTwoForm.stdComplexLineEnergy_def σ J u
    (fun z ↦ (mfderivWithin P I u S z).toLinearMap) (volume.restrict S)).trans ?_
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  have he := (hu z hz).mfderivWithin_stdComplexLineEnergyDensity_eq_two_mul_twoForm
    (form := σ) (hdiff.uniqueMDiffOn z hz)
  rw [he, mul_div_cancel_left₀ _ (by norm_num)]
  simp only [stripSymplecticAreaDensity, stdComplexLineReal_eq, stdComplexLineImag_eq,
    SmoothBundleForm.eval₂_apply]

/-- For a tame, smooth pseudoholomorphic strip of finite energy, the pullback density is
integrable and its real integral equals the normalized energy. -/
theorem integrableOn_stripSymplecticAreaDensity_and_energy_eq {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} {u : ℝ × ℝ → M}
    (hJ : σ.Tames J) (hsm : ContMDiffOn P I 1 u S)
    (hu : ∀ z ∈ S,
      IsPseudoholomorphicWithinAt (SmoothAlmostComplexStructure.product ℝ) J u S z)
    (hfin : stripMetricEnergy σ J u ≠ ⊤) :
    IntegrableOn (stripSymplecticAreaDensity σ u) S ∧
      (stripMetricEnergy σ J u).toReal = ∫ z in S, stripSymplecticAreaDensity σ u z := by
  have hdiff : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hpos : ∀ᵐ z ∂volume.restrict S, 0 ≤ stripSymplecticAreaDensity σ u z := by
    filter_upwards [self_mem_ae_restrict (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
    have he := (hu z hz).mfderivWithin_stdComplexLineEnergyDensity_eq_two_mul_twoForm
      (form := σ) (hdiff.uniqueMDiffOn z hz)
    have hn := hJ.stdComplexLineEnergyDensity_nonneg (u z) (mfderivWithin P I u S z).toLinearMap
    rw [he] at hn
    have hm := nonneg_of_mul_nonneg_right hn (by norm_num : (0 : ℝ) < 2)
    simpa only [stripSymplecticAreaDensity, stdComplexLineReal_eq, stdComplexLineImag_eq,
      ContinuousLinearMap.coe_coe, SmoothBundleForm.eval₂_apply] using hm
  let U := (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hUS : U ⊆ S := prod_mono le_rfl Ioo_subset_Icc_self
  have hcont : ContinuousOn (stripSymplecticAreaDensity σ u) U := by
    refine ((σ.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv hU (hsm.mono hUS)
      (1, 0) (0, 1)).congr fun z hz ↦ ?_
    rw [stripSymplecticAreaDensity, mfderivWithin_of_mem_nhds
      (mem_of_superset (hU.mem_nhds hz) hUS)]
  have hvol : (volume : Measure (ℝ × ℝ)).restrict U = volume.restrict S := by
    rw [Measure.volume_eq_prod]
    change (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) =
      (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1)
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Icc]
  have hmeas : AEStronglyMeasurable (stripSymplecticAreaDensity σ u) (volume.restrict S) :=
    hvol ▸ hcont.aestronglyMeasurable hU.measurableSet
  rw [stripMetricEnergy_eq_lintegral_area hu] at hfin ⊢
  have hi : IntegrableOn (stripSymplecticAreaDensity σ u) S :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hpos).mpr (lt_top_iff_ne_top.mpr hfin)⟩
  exact ⟨hi, by rw [← ofReal_integral_eq_lintegral_ofReal hi hpos,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos)]⟩

/-- The energy on each tail of a smooth finite-energy tame pseudoholomorphic strip tends to zero. -/
theorem tendsto_stripSymplecticTailIntegrals_zero {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} {u : ℝ × ℝ → M}
    (hJ : σ.Tames J) (hsm : ContMDiffOn P I 1 u S)
    (hu : ∀ z ∈ S,
      IsPseudoholomorphicWithinAt (SmoothAlmostComplexStructure.product ℝ) J u S z)
    (hfin : stripMetricEnergy σ J u ≠ ⊤) :
    Tendsto (fun s : ℝ ↦ ∫ z in Ici s ×ˢ Icc (0 : ℝ) 1, stripSymplecticAreaDensity σ u z)
      atTop (𝓝 0) ∧
    Tendsto (fun s : ℝ ↦ ∫ z in Iic s ×ˢ Icc (0 : ℝ) 1, stripSymplecticAreaDensity σ u z)
      atBot (𝓝 0) :=
  tendsto_stripTailIntegrals_zero
    (integrableOn_stripSymplecticAreaDensity_and_energy_eq hJ hsm hu hfin).1

section CappedExhaustion

open PolygonClass

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₘ" I:max X:max => SSet.chainComplex (smoothSingularSubcomplex I X : SSet) Zₘ

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {L : Fin 2 → Set M}
  [∀ j, ChartedSpace H' (L j)] [∀ j, SigmaCompactSpace (L j)] [∀ j, IsManifold I' ∞ (L j)]

/-- A smooth capped exhaustion computes the area of its common polygon class.
The representatives must carry the same class, and the difference between their
integrals and the strip-window integrals must tend to zero. -/
theorem stripMetricEnergy_toReal_eq_polygonArea_of_exhaustion
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {u : ℝ × ℝ → M}
    (hclosed : mextDeriv σ.val = 0)
    (hSmooth : ∀ j, ContMDiff I' I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : L j → M) σ.val = 0)
    (hJ : σ.Tames J) (hsm : ContMDiffOn P I 1 u S)
    (hu : ∀ z ∈ S,
      IsPseudoholomorphicWithinAt (SmoothAlmostComplexStructure.product ℝ) J u S z)
    (hfin : stripMetricEnergy σ J u ≠ ⊤)
    (A : PolygonClass (TopCat.of M) L)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (c : ℕ → (Cₘ I M).X 2) (l : ℕ → ∀ j, (Cₘ I' (L j)).X 1)
    (hrep : ∀ n, A = ofChains (X := TopCat.of M) L ((smoothChainInclusion (N := M) I).f 2 (c n))
      (side (X := TopCat.of M) L 0 1 ((smoothChainInclusion (N := L 0) I').f 1 (l n 0)) +
        side (X := TopCat.of M) L 1 1 ((smoothChainInclusion (N := L 1) I').f 1 (l n 1))))
    (hcap : Tendsto (fun n ↦ (integrationIntCochain σ.val).hom (c n) -
      ∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1, stripSymplecticAreaDensity σ u z) atTop (𝓝 0)) :
    (stripMetricEnergy σ J u).toReal = areaEvaluation L σ hclosed hSmooth hVan A := by
  obtain ⟨hi, henergy⟩ := integrableOn_stripSymplecticAreaDensity_and_energy_eq hJ hsm hu hfin
  let e := stripSymplecticAreaDensity σ u
  let q := fun s : ℝ ↦ ∫ t in Icc (0 : ℝ) 1, e (s, t)
  change Integrable e ((volume : Measure (ℝ × ℝ)).restrict
    ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1)) at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi
  have hq : Integrable q := hi.integral_prod_left
  have hF (T : Set ℝ) : (∫ z in T ×ˢ Icc (0 : ℝ) 1, e z) = ∫ s in T, q s := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod _ (hi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
  have hFull : (∫ z in S, e z) = ∫ s, q s := (hF univ).trans setIntegral_univ
  have hWin : Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1, e z) atTop
      (𝓝 (∫ z in S, e z)) := by
    rw [hFull]
    exact ((aecover_Icc ha hb).integral_tendsto_of_countably_generated hq).congr
      (fun n ↦ (hF _).symm)
  have hC : Tendsto (fun n ↦ (integrationIntCochain σ.val).hom (c n)) atTop
      (𝓝 (∫ z in S, e z)) := by
    have h := hcap.add hWin
    rw [zero_add] at h
    exact h.congr fun _ ↦ sub_add_cancel _ _
  have hv (n : ℕ) :
      areaEvaluation L σ hclosed hSmooth hVan A = (integrationIntCochain σ.val).hom (c n) := by
    rw [hrep n]
    exact areaEvaluation_of_twoSmoothSides σ hclosed hSmooth hVan (c n) (l n)
  exact henergy.trans (tendsto_nhds_unique (hC.congr fun n ↦ (hv n).symm) tendsto_const_nhds)

end CappedExhaustion

end JainFirst
