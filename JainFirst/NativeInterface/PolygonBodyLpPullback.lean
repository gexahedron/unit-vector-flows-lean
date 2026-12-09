module

public import JainFirst.NativeInterface.PolygonCompactNormComparison
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-! Bounded local pullback of a literal polygon or strip (L^p) coefficient. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization

set_option backward.isDefEq.respectTransparency false

/-- A local coordinate map with bounded measure distortion induces the
actual pullback on the active window and zero extension to the wider space. -/
theorem exists_localLpPullback {A B V : Type} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ν : Measure A) (μ : Measure B) (U : Set A) (hU : MeasurableSet U)
    (g : A → B) (hg : Measurable g) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hμ : (ν.restrict U).map g ≤ C • μ) :
    ∃ P : Lp V p μ →L[ℝ] Lp V p ν, ∀ v,
      (P v : A → V) =ᵐ[ν] U.indicator (fun q ↦ v (g q)) := by
  let τ := (ν.restrict U).map g
  let hMP : MeasurePreserving g (ν.restrict U) τ := ⟨hg, rfl⟩
  let read : Lp V p μ →L[ℝ] Lp V p τ := Lp.LpToLpOfMeasureLeSMul hC hμ
  let pull := (Lp.compMeasurePreservingₗᵢ (E := V) (p := p) ℝ g hMP).toContinuousLinearMap
  let insert := (extendByZeroLpₗᵢ (F := V) (p := p) ℝ ν hU.nullMeasurableSet
    (subset_univ U)).toContinuousLinearMap
  let cast := (castLpₗᵢ (𝕜 := ℝ) (E := V) (p := p)
    (Measure.restrict_univ (μ := ν))).toLinearIsometry.toContinuousLinearMap
  refine ⟨cast.comp (insert.comp (pull.comp read)), fun v ↦ ?_⟩
  have hv : (pull (read v) : A → V) =ᵐ[ν.restrict U] fun q ↦ v (g q) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (read v) hMP,
      hMP.quasiMeasurePreserving.tendsto_ae.eventually
        (Lp.coeFn_LpToLpOfMeasureLeSMul hC hμ v)] with q hq hr
    exact hq.trans hr
  have hE := coeFn_extendByZeroLpₗᵢ ℝ (t := (univ : Set A))
    hU.nullMeasurableSet (subset_univ U) (pull (read v))
  have hread : (cast (insert (pull (read v))) : A → V) =ᵐ[ν]
      U.indicator (pull (read v) : A → V) := by
    filter_upwards [ae_imp_of_ae_restrict hE] with q hq
    change castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := ν))
      (extendByZeroLpₗᵢ ℝ ν hU.nullMeasurableSet (subset_univ U) (pull (read v))) q = _
    rw [coeFn_castLpₗᵢ]
    exact hq (mem_univ _)
  exact hread.trans ((ae_eq_restrict_iff_indicator_ae_eq₀ hU.nullMeasurableSet).1 hv)

variable {n : ℕ} {d : Domain n} {S : SobolevData}

/-- The original polygon density is uniformly bounded on a compact physical
window, allowing insertion into the literal weighted measure. -/
theorem exists_polygonCompact_measureUpper (hS : S.Valid d) {K : Set ℂ}
    (hK : IsCompact K) (hKd : K ⊆ d.surface) {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) (hΩK : Ω ⊆ K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ S.measure.restrict Ω ≤ C • (volume : Measure ℂ).restrict Ω := by
  obtain ⟨C, hbound⟩ := hK.exists_bound_of_continuousOn
    (hS.2.2.2.1.continuousOn.mono hKd)
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  have hm : S.measure = ((volume : Measure ℂ).restrict Floer.openDisc).withDensity S.density :=
    restrict_withDensity isOpen_ball.measurableSet _
  rw [hm, restrict_withDensity hΩ]
  let μ := ((volume : Measure ℂ).restrict Floer.openDisc).restrict Ω
  calc
    μ.withDensity S.density ≤ ENNReal.ofReal C • μ := by
      conv_rhs =>
        rw [← withDensity_one (μ := μ),
          ← withDensity_smul _ (f := (1 : ℂ → ℝ≥0∞)) measurable_const]
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hΩ] with z hz
      have hfin := (hS.2.2.2.2.2 z (hKd (hΩK hz))).2.2.1.ne
      have hreal : (S.density z).toReal ≤ C := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hbound z (hΩK hz)
      change S.density z ≤ ENNReal.ofReal C * 1
      rw [mul_one, ← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hreal
    _ ≤ _ := by
      intro s
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_mono (Subset.rfl : Ω ⊆ Ω) Measure.restrict_le_self s) _

/-- On a compact window in the open disc, physical Euclidean area is
dominated by the original polygon measure. -/
theorem exists_polygonCompact_measureLower (hS : S.Valid d) {K : Set ℂ}
    (hK : IsCompact K) (hKd : K ⊆ d.surface) {Ω : Set ℂ}
    (hΩK : Ω ⊆ K) (hΩDisc : Ω ⊆ Floer.openDisc) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (volume : Measure ℂ).restrict Ω ≤ C • S.measure := by
  obtain ⟨C, hC, hle⟩ := exists_polygonCompact_measureComparison hS hK hKd
  refine ⟨C, hC, ?_⟩
  calc
    _ ≤ ((volume : Measure ℂ).restrict Floer.openDisc).restrict K := by
      rw [Measure.restrict_restrict hK.isClosed.measurableSet]
      exact Measure.restrict_mono (subset_inter hΩK hΩDisc) le_rfl
    _ ≤ C • S.measure.restrict K := hle
    _ ≤ C • S.measure := by
      intro A
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_le_self A) _

end JainFirst.NativeInterface.PolygonBodyLocalization
