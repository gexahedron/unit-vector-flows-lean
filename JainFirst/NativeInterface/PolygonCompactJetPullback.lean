module

public import JainFirst.NativeInterface.PolygonBodyLpPullback
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-! An essentially bounded jet coefficient composed with the actual local
(L^p) pullback, and the closed-span extension from smooth cores. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A continuous coefficient on a compact neighbourhood is bounded on
the measured interior of that neighbourhood. -/
theorem memLp_top_indicator_of_compact_continuousOn {X V : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [NormedAddCommGroup V]
    {K U : Set X} (hK : IsCompact K) (hU : MeasurableSet U) (hUK : U ⊆ K)
    (μ : Measure X) {b : X → V} (hb : ContinuousOn b K) :
    MemLp (U.indicator b) ∞ μ := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hb
  apply (memLp_indicator_iff_restrict hU.nullMeasurableSet).2
  apply memLp_top_of_bound ((hb.mono hUK).aestronglyMeasurable hU) M
  filter_upwards [ae_restrict_mem hU] with x hx using hM x (hUK hx)

/-- The exact localized coefficient is the product of a local pullback and
a bounded fibre multiplier. -/
theorem exists_localLpCoefficientPullback {X Y V W : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure X) (ν : Measure Y)
    (U : Set X) (hU : MeasurableSet U) (g : X → Y) (hg : Measurable g)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hMap : (μ.restrict U).map g ≤ c • ν)
    (A : X → V →L[ℝ] W) (hBound : MemLp (U.indicator A) ∞ μ) :
    ∃ R : Lp V p ν →L[ℝ] Lp W p μ, ∀ v,
      (R v : X → W) =ᵐ[μ] U.indicator (fun q ↦ A q (v (g q))) := by
  obtain ⟨P,hP⟩ := exists_localLpPullback (V := V) (p := p) μ ν U hU g hg hc hMap
  let a := hBound.toLp (U.indicator A)
  let R := (Lp.operatorMultiplication p a).comp P
  refine ⟨R,fun v ↦ ?_⟩
  filter_upwards [Lp.operatorMultiplication_ae a (P v),hBound.coeFn_toLp,hP v] with q hR ha hv
  change (Lp.operatorMultiplication p a (P v)) q = _
  rw [hR,ha,hv]
  by_cases hq : q ∈ U
  · simp only [indicator_of_mem hq]
  · simp only [indicator_of_notMem hq,zero_apply]

/-- A continuous map taking every actual smooth generator to an actual
smooth generator maps the literal closed-span completions. -/
theorem mapsTo_closedSpan_of_mapsTo_core {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {A : Set V} {B : Set W}
    (hCore : MapsTo L A B) :
    MapsTo L ((Submodule.span ℝ A).topologicalClosure : Set V)
      ((Submodule.span ℝ B).topologicalClosure : Set W) := by
  let M := (Submodule.span ℝ B).topologicalClosure
  let T := M.comap L.toLinearMap
  have hT : IsClosed (T : Set V) := (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  have hspan : Submodule.span ℝ A ≤ T :=
    Submodule.span_le.2 fun v hv ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span (hCore hv))
  exact fun _ hx ↦ (Submodule.topologicalClosure_minimal _ hspan hT) hx

end JainFirst.NativeInterface.PolygonBodyLocalization
