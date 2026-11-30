module

public import JainFirst.StripGluingMorrey
public import JainFirst.PolygonFredholmEndCompactness
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.MeasureTheory.Function.UniformIntegrable
import all JainFirst.StripGluingMorrey
import all JainFirst.StripGluingSobolev

/-!
# Local Rellich compactness for the completed strip source

For every finite exponent above two, restricting the value of an actual completed
strip Sobolev jet to a bounded window is compact, including both boundary edges.
There is no local compactness premise. Smooth interior cutoffs give totally bounded
families by Fréchet--Kolmogorov. The strip Morrey estimate bounds the omitted boundary
layers uniformly, and absolute continuity of the integral makes their contribution small.

The proof adapts the interior cutoff argument of newer Tau Ceti's
`Analysis/Sobolev/Strip/Rellich.lean` to the existing `StripGluing.Sobolev.W1p`
completion and to finite exponents above two. It does not identify a manifold polygon
chart with this linear strip space.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.PolygonFredholm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem compact_of_dense_approximation {B F α : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : B →L[ℝ] F) {j : α → B} (hj : DenseRange j)
    (h : ∀ ε > 0, ∃ S : Set F, TotallyBounded S ∧
      ∀ a, ‖j a‖ < 1 → ∃ y ∈ S, dist (T (j a)) y ≤ ε) : IsCompactOperator T := by
  have hS : TotallyBounded ((fun a ↦ T (j a)) '' {a | ‖j a‖ < 1}) := by
    refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
    obtain ⟨S, hS, happrox⟩ := h (ε / 2) (by positivity)
    obtain ⟨c, hc, hcover⟩ := Metric.totallyBounded_iff.1 hS (ε / 2) (by positivity)
    refine ⟨c, hc, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hdist⟩ := happrox a ha
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcover hy)
    refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
    rw [mem_ball] at hyz ⊢
    linarith [dist_triangle (T (j a)) y z]
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
    ⟨ball 0 1, ball_mem_nhds 0 one_pos, _,
      hS.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxc : x ∈ closure (j '' {a | ‖j a‖ < 1}) := by
    refine closure_mono ?_ (isOpen_ball.inter_closure ⟨hx, hj x⟩)
    rintro _ ⟨hb, a, rfl⟩
    exact ⟨a, by simpa using hb, rfl⟩
  have himage := image_closure_subset_closure_image T.continuous ⟨x, hxc, rfl⟩
  rwa [image_image] at himage

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem cutoff_estimates (T : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ≥0∞) :
    ∃ (χ : ℝ × ℝ → ℝ) (A : ℝ),
      (∀ z ∈ Icc (-T) T ×ˢ Icc δ (1 - δ), χ z = 1) ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ Continuous χ ∧
      (∀ z, χ z ≠ 0 → z ∈ Icc (-(|T| + 1)) (|T| + 1) ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 1 ξ → ContDiff ℝ 1 (fun z ↦ χ z • ξ z) ∧
        eLpNorm (fun z ↦ χ z • ξ z) p volume ≤ eLpNorm (jet ξ) p stripMeasure ∧
        eLpNorm (fderiv ℝ (fun z ↦ χ z • ξ z)) p volume ≤
          ENNReal.ofReal A * eLpNorm (jet ξ) p stripMeasure := by
  let U : Set (ℝ × ℝ) := Ioo (-(|T| + 1)) (|T| + 1) ×ˢ Ioo 0 1
  have hKU : Icc (-T) T ×ˢ Icc δ (1 - δ) ⊆ U :=
    prod_mono (Icc_subset_Ioo (by linarith [le_abs_self T]) (by linarith [le_abs_self T]))
      (Icc_subset_Ioo (by linarith) (by linarith))
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχU⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_contDiff_cutoff_eventuallyEq_one
      (isOpen_Ioo.prod isOpen_Ioo) hKU
  have hχ01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦ hχr (mem_range_self z)
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖fderiv ℝ χ z‖ ≤ C :=
    (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hχc.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let P : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  have hP : MeasurableSet P := MeasurableSet.univ.prod measurableSet_Icc
  have hχP : tsupport χ ⊆ P :=
    hχU.trans (prod_mono (subset_univ _) Ioo_subset_Icc_self)
  refine ⟨χ, C + 2, fun z hz ↦ (hχ1 z hz).self_of_nhds, hχ01, hχ.continuous,
    fun z hz ↦ prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      (hχU (subset_tsupport χ hz)), fun ξ hξ ↦ ?_⟩
  have hf : ContDiff ℝ 1 (fun z ↦ χ z • ξ z) := (hχ.of_le (by simp)).smul hξ
  refine ⟨hf, ?_, ?_⟩
  · have hsub : support (fun z ↦ χ z • ξ z) ⊆ P :=
      fun z hz ↦ hχP (subset_tsupport χ (left_ne_zero_of_smul hz))
    rw [← eLpNorm_restrict_eq_of_support_subset hf.continuous.aestronglyMeasurable hsub]
    refine eLpNorm_mono hf.continuous.aestronglyMeasurable fun z ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 z).2).trans (norm_le_norm_jet ξ z)
  · have hpt : ∀ z, ‖fderiv ℝ (fun z ↦ χ z • ξ z) z‖ ≤
        (C + 2) * ‖P.indicator (jet ξ) z‖ := by
      intro z
      by_cases hz : z ∈ P
      · rw [indicator_of_mem hz, fderiv_fun_smul
          (hχ.differentiable (by simp) z) (hξ.differentiable one_ne_zero z)]
        calc
          _ ≤ ‖χ z‖ * ‖fderiv ℝ ξ z‖ + ‖fderiv ℝ χ z‖ * ‖ξ z‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
          _ ≤ 1 * (2 * ‖jet ξ z‖) + C * ‖jet ξ z‖ := by
            exact add_le_add
              (mul_le_mul ((Real.norm_eq_abs _).trans_le
                (abs_le.2 ⟨by linarith [(hχ01 z).1], (hχ01 z).2⟩))
                (StripGluing.Sobolev.norm_fderiv_le_jet ξ z) (norm_nonneg _) zero_le_one)
              (mul_le_mul (hC z) (norm_le_norm_jet ξ z) (norm_nonneg _) hC0)
          _ = _ := by ring
      · have hzero : (fun z ↦ χ z • ξ z) =ᶠ[𝓝 z] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hχP h)] with w hw
          simp [hw]
        rw [hzero.fderiv_eq, indicator_of_notMem hz]
        simp
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hP.nullMeasurableSet]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (Eventually.of_forall hpt) p

private theorem totallyBounded_cutoffs [FiniteDimensional ℝ V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {χ : ℝ × ℝ → ℝ} {A : ℝ} {B : Set (ℝ × ℝ)}
    (hB : Bornology.IsBounded B) (hχB : ∀ z, χ z ≠ 0 → z ∈ B)
    (hest : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 1 ξ → ContDiff ℝ 1 (fun z ↦ χ z • ξ z) ∧
      eLpNorm (fun z ↦ χ z • ξ z) p volume ≤ eLpNorm (jet ξ) p stripMeasure ∧
      eLpNorm (fderiv ℝ (fun z ↦ χ z • ξ z)) p volume ≤
        ENNReal.ofReal A * eLpNorm (jet ξ) p stripMeasure) :
    TotallyBounded {f : Lp V p (volume : Measure (ℝ × ℝ)) |
      ∃ ξ : ℝ × ℝ → V, ContDiff ℝ 1 ξ ∧ eLpNorm (jet ξ) p stripMeasure ≤ 1 ∧
        f =ᵐ[volume] fun z ↦ χ z • ξ z} := by
  refine totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl hpt hB
    ?_ (M := 1) (by simp) ?_ ?_
  · rintro f ⟨ξ, _, _, hf⟩
    filter_upwards [hf] with z hz hzB
    rw [hz]
    by_contra h
    exact hzB (hχB z (left_ne_zero_of_smul h))
  · rintro f ⟨ξ, hξ, hξ1, hf⟩
    rw [eLpNorm_congr_ae hf]
    exact (hest ξ hξ).2.1.trans hξ1
  · intro ε hε
    obtain ⟨r, _, hrpos, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hr : 0 < r := ENNReal.ofReal_pos.1 hrpos
    let A₀ := max A 0
    refine ⟨r / (A₀ + 1), by positivity, ?_⟩
    rintro f ⟨ξ, hξ, hξ1, hf⟩ h hh
    have hae : (fun z ↦ f (z + h) - f z) =ᵐ[volume]
        fun z ↦ χ (z + h) • ξ (z + h) - χ z • ξ z :=
      ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hf).sub hf
    rw [eLpNorm_congr_ae hae]
    calc
      _ ≤ ‖h‖ₑ * eLpNorm (fderiv ℝ (fun z ↦ χ z • ξ z)) p volume :=
        (hest ξ hξ).1.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv Fact.out h
      _ ≤ ENNReal.ofReal ‖h‖ * ENNReal.ofReal A₀ := by
        rw [ofReal_norm]
        gcongr
        calc
          _ ≤ ENNReal.ofReal A * eLpNorm (jet ξ) p stripMeasure := (hest ξ hξ).2.2
          _ ≤ ENNReal.ofReal A₀ * 1 := by gcongr; exact le_max_left _ _
          _ = _ := mul_one _
      _ = ENNReal.ofReal (‖h‖ * A₀) := (ENNReal.ofReal_mul (norm_nonneg _)).symm
      _ ≤ ENNReal.ofReal r := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc
          ‖h‖ * A₀ ≤ ‖h‖ * (A₀ + 1) := by gcongr; linarith
          _ ≤ r / (A₀ + 1) * (A₀ + 1) :=
            mul_le_mul_of_nonneg_right hh.le (by dsimp [A₀]; positivity)
          _ = r := div_mul_cancel₀ _ (by positivity)
      _ ≤ ε := hrε.le

/-- Restriction of actual completed strip values is compact up to both boundary edges.
The exponent may be any finite exponent above two, in particular the pinned exponent four. -/
theorem isCompactOperator_strip_value_restrict [FiniteDimensional ℝ V]
    (F₀ F₁ : Submodule ℝ V) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 2 < p) (T : ℝ) :
    IsCompactOperator ((LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p
      (Icc (-T) T ×ˢ Icc (0 : ℝ) 1)).comp (StripGluing.Sobolev.valueL F₀ F₁ p)) := by
  let K : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc 0 1
  let μ := stripMeasure.restrict K
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hμvol : μ ≤ volume := Measure.restrict_le_self.trans Measure.restrict_le_self
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (((Measure.restrict_apply_le _ K).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top)).ne
  obtain ⟨C, hC⟩ := StripGluing.Sobolev.exists_enorm_le_mul_eLpNorm_jet (V := V) hp
  refine compact_of_dense_approximation _
    (StripGluing.Sobolev.denseRange_toW1p F₀ F₁ p) fun ε hε ↦ ?_
  obtain ⟨τ, hτ, hsmall⟩ := (memLp_const (p := (p : ℝ≥0∞)) (μ := μ) (C : ℝ)).eLpNorm_indicator_le
    Fact.out (by simp) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨r, _, hrpos, hrτ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hτ
  have hr : 0 < r := ENNReal.ofReal_pos.1 hrpos
  let δ := min (r / (8 * (|T| + 1))) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨χ, A, hχ1, hχ01, hχc, hχB, hest⟩ := cutoff_estimates (V := V) T hδ p
  let Res : Lp V p (volume : Measure (ℝ × ℝ)) →L[ℝ] Lp V p μ :=
    (LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p K).comp
      (LpToLpRestrictCLM (ℝ × ℝ) V ℝ volume p (univ ×ˢ Icc 0 1))
  refine ⟨_, (totallyBounded_cutoffs (by simp)
    ((isBounded_Icc (-(|T| + 1)) (|T| + 1)).prod (isBounded_Icc (0 : ℝ) 1))
      hχB hest).image Res.uniformContinuous, fun ξ hξ ↦ ?_⟩
  have hc := contDiff_one_of_mem_testSection ξ.property
  have hξ1 : eLpNorm (jet (ξ : ℝ × ℝ → V)) p stripMeasure ≤ 1 := by
    have h : ‖StripGluing.Sobolev.toW1p F₀ F₁ p ξ‖ ≤ 1 := hξ.le
    change ‖StripGluing.Sobolev.testJet F₀ F₁ p ξ‖ ≤ 1 at h
    rw [StripGluing.Sobolev.testJet_apply, Lp.norm_toLp] at h
    simpa only [ENNReal.ofReal_one] using (ENNReal.le_ofReal_iff_toReal_le
      (StripGluing.Sobolev.memLp_testJet F₀ F₁ p ξ).eLpNorm_ne_top zero_le_one).2
        (by simpa using h)
  have hmem : MemLp (fun z ↦ χ z • (ξ : ℝ × ℝ → V) z) p volume :=
    (hest _ hc).2.1.trans_lt (hξ1.trans_lt ENNReal.one_lt_top)
  refine ⟨_, ⟨hmem.toLp _, ⟨ξ, hc, hξ1, hmem.coeFn_toLp⟩, rfl⟩, ?_⟩
  let L : Set (ℝ × ℝ) := Icc (-T) T ×ˢ (Ico 0 δ ∪ Ioc (1 - δ) 1)
  have hL : MeasurableSet L := measurableSet_Icc.prod
    (measurableSet_Ico.union measurableSet_Ioc)
  have hvol : μ L ≤ τ := by
    calc
      μ L ≤ volume L := hμvol L
      _ = volume (Icc (-T) T) * volume (Ico (0 : ℝ) δ ∪ Ioc (1 - δ) 1) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
      _ ≤ ENNReal.ofReal (2 * |T|) * ENNReal.ofReal (2 * δ) := by
        gcongr
        · rw [Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self T])
        · calc
            _ ≤ volume (Ico (0 : ℝ) δ) + volume (Ioc (1 - δ) 1) := measure_union_le _ _
            _ = ENNReal.ofReal (2 * δ) := by
              rw [Real.volume_Ico, Real.volume_Ioc,
                ← ENNReal.ofReal_add (by linarith) (by linarith)]
              congr 1
              ring
      _ = ENNReal.ofReal (4 * |T| * δ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal r := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hd : δ ≤ r / (8 * (|T| + 1)) := min_le_left _ _
        have hd' := (le_div_iff₀ (show 0 < 8 * (|T| + 1) by positivity)).1 hd
        nlinarith [abs_nonneg T]
      _ ≤ τ := hrτ.le
  have herr : eLpNorm (fun z ↦ (ξ : ℝ × ℝ → V) z - χ z • ξ.1 z) p μ ≤
      ENNReal.ofReal ε := by
    refine (eLpNorm_mono_ae (hc.continuous.sub (hχc.smul hc.continuous)).aestronglyMeasurable
      ?_).trans (hsmall L hL.nullMeasurableSet hvol)
    filter_upwards [ae_restrict_mem hK] with z hz
    change ‖ξ.1 z - χ z • ξ.1 z‖ ≤ ‖L.indicator (fun _ ↦ (C : ℝ)) z‖
    by_cases hzL : z ∈ L
    · rw [indicator_of_mem hzL, Real.norm_of_nonneg C.coe_nonneg]
      have hbound : ‖ξ.1 z‖ ≤ C := by
        have he := (hC hc.contDiffOn hc.continuous.continuousOn z
          ⟨mem_univ _, hz.2⟩).trans
            (by simpa only [mul_one] using mul_le_mul_right hξ1 (C : ℝ≥0∞))
        simpa using ENNReal.toReal_mono ENNReal.coe_ne_top he
      calc
        ‖ξ.1 z - χ z • ξ.1 z‖ = |1 - χ z| * ‖ξ.1 z‖ := by
          rw [← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul]
        _ ≤ 1 * C := by
          gcongr
          exact abs_le.2 ⟨by linarith [hχ01 z], by linarith [hχ01 z]⟩
        _ = _ := one_mul _
    · have hz' : z ∈ Icc (-T) T ×ˢ Icc δ (1 - δ) :=
        ⟨hz.1, not_lt.1 fun h ↦ hzL ⟨hz.1, Or.inl ⟨hz.2.1, h⟩⟩,
          not_lt.1 fun h ↦ hzL ⟨hz.1, Or.inr ⟨h, hz.2.2⟩⟩⟩
      rw [hχ1 z hz', one_smul, sub_self, norm_zero]
      exact norm_nonneg _
  have hvalue : StripGluing.Sobolev.valueL F₀ F₁ p
      (StripGluing.Sobolev.toW1p F₀ F₁ p ξ) =ᵐ[stripMeasure] ξ.1 := by
    filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL
      (StripGluing.Sobolev.testJet F₀ F₁ p ξ),
      StripGluing.Sobolev.testJet_ae F₀ F₁ p ξ] with z hv hj
    change ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure
      (StripGluing.Sobolev.testJet F₀ F₁ p ξ)) z = _
    rw [hv, hj, jet_apply]
    rfl
  have heq :
      (((LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p K).comp
        (StripGluing.Sobolev.valueL F₀ F₁ p))
          (StripGluing.Sobolev.toW1p F₀ F₁ p ξ) - Res (hmem.toLp _) : Lp V p μ) =ᵐ[μ]
        fun z ↦ ξ.1 z - χ z • ξ.1 z := by
    have hvres := (LpToLpRestrictCLM_coeFn ℝ K
      (StripGluing.Sobolev.valueL F₀ F₁ p
        (StripGluing.Sobolev.toW1p F₀ F₁ p ξ))).trans (ae_restrict_of_ae hvalue)
    have hgres : Res (hmem.toLp _) =ᵐ[μ] fun z ↦ χ z • ξ.1 z := by
      have hres : Res (hmem.toLp _) =ᵐ[μ]
          (LpToLpRestrictCLM (ℝ × ℝ) V ℝ volume p (univ ×ˢ Icc 0 1)) (hmem.toLp _) :=
        LpToLpRestrictCLM_coeFn ℝ K _
      have hband :
          ((LpToLpRestrictCLM (ℝ × ℝ) V ℝ volume p (univ ×ˢ Icc 0 1))
            (hmem.toLp _) : (ℝ × ℝ) → V) =ᵐ[μ] hmem.toLp _ :=
        ae_restrict_of_ae (LpToLpRestrictCLM_coeFn ℝ (univ ×ˢ Icc 0 1) (hmem.toLp _))
      have hf : (hmem.toLp _ : (ℝ × ℝ) → V) =ᵐ[μ] fun z ↦ χ z • ξ.1 z :=
        ae_restrict_of_ae (ae_restrict_of_ae hmem.coeFn_toLp)
      filter_upwards [hres, hband, hf] with z h₁ h₂ h₃
      exact h₁.trans (h₂.trans h₃)
    exact (Lp.coeFn_sub _ _).trans (hvres.sub hgres)
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae heq]
  exact ENNReal.toReal_le_of_le_ofReal hε.le herr

/-- The same compactness statement in the bounded-window convention used by end excision. -/
theorem isCompactOperator_strip_value_window [FiniteDimensional ℝ V]
    (F₀ F₁ : Submodule ℝ V) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 2 < p) (T : ℝ) :
    IsCompactOperator ((LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p
      {z | |z.1| ≤ T}).comp (StripGluing.Sobolev.valueL F₀ F₁ p)) := by
  let K : Set (ℝ × ℝ) := {z | |z.1| ≤ T}
  let R : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc 0 1
  have hK : MeasurableSet K :=
    (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hμ : stripMeasure.restrict K = stripMeasure.restrict R := by
    rw [stripMeasure, Measure.restrict_restrict hK, Measure.restrict_restrict hR]
    congr 1
    ext z
    dsimp only [K, R]
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_Icc, mem_ofPred_eq, abs_le]
    tauto
  have hle : stripMeasure.restrict K ≤ (1 : ℝ≥0∞) • stripMeasure.restrict R := by
    simp only [one_smul, hμ, le_refl]
  let J : Lp V p (stripMeasure.restrict R) →L[ℝ] Lp V p (stripMeasure.restrict K) :=
    Lp.LpToLpOfMeasureLeSMul (by simp) hle
  have heq :
      (LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p K).comp
          (StripGluing.Sobolev.valueL F₀ F₁ p) =
        J.comp ((LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p R).comp
          (StripGluing.Sobolev.valueL F₀ F₁ p)) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ K
      (StripGluing.Sobolev.valueL F₀ F₁ p x),
      Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hle
        ((LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p R)
          (StripGluing.Sobolev.valueL F₀ F₁ p x)),
      (LpToLpRestrictCLM_coeFn ℝ R
        (StripGluing.Sobolev.valueL F₀ F₁ p x)).filter_mono
          (ae_mono (by simpa only [one_smul] using hle))] with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃).symm
  rw [heq]
  exact (isCompactOperator_strip_value_restrict F₀ F₁ hp T).clm_comp J

/-- Exponentially decaying coefficients act compactly on the actual completed strip source.
Only a bounded reading into that source and the coefficient decay are application inputs. -/
theorem isCompactOperator_coefficient_of_strip_sobolev [FiniteDimensional ℝ V]
    {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (F₀ F₁ : Submodule ℝ V) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 2 < p) (R : B →L[ℝ] StripGluing.Sobolev.W1p F₀ F₁ p)
    (a : Lp (V →L[ℝ] W) ∞ stripMeasure) {C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ)
    (hdecay : ∀ᵐ z ∂stripMeasure, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    IsCompactOperator ((Lp.operatorMultiplication p a).comp
      ((StripGluing.Sobolev.valueL F₀ F₁ p).comp R)) := by
  apply isCompactOperator_coefficient_of_strip_exponential_decay _ a _ hC hκ hdecay
  intro n
  simpa only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.coe_comp,
    Function.comp_assoc] using
    (isCompactOperator_strip_value_window F₀ F₁ hp n).comp_clm R

end JainFirst.PolygonFredholm
