module

public import JainFirst.NativeInterface.PolygonCompactJetPullback
public import JainFirst.Native.StripAnalysis.Rellich
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-! Compact lower-order body errors from the true model value slot and a
bounded longitudinal window. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open V2
open JainFirst.Native.StripAnalysis (stripGrowingValueL stripGrowingValueL_ae
  isCompactOperator_stripGrowingValue_window)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {S : SobolevData}
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

private theorem exists_compactStripWindowValue (hp : 2 < p)
    (Q : Bool → ℝ → Submodule ℝ V) (r : ℝ) :
    ∃ L : StripW1p 0 Q p →L[ℝ] Lp V p μ, IsCompactOperator L ∧ ∀ x,
      (L x : Point → V) =ᵐ[μ] {q : Point | |q.1| ≤ r}.indicator (fun q ↦ (x.val q).1) := by
  let K : Set Point := {q : Point | |q.1| ≤ r}
  have hK : MeasurableSet K := (isClosed_le continuous_fst.abs continuous_const).measurableSet
  obtain ⟨L,hL,h⟩ := PolygonFredholm.exists_compact_reading_of_restriction
    (stripGrowingValueL 0 Q p) hK (isCompactOperator_stripGrowingValue_window 0 le_rfl Q hp r)
  refine ⟨L,hL,fun x ↦ (h x).trans ?_⟩
  filter_upwards [stripGrowingValueL_ae 0 Q p x] with q hq
  change K.indicator (stripGrowingValueL 0 Q p x) q = K.indicator (fun q ↦ (x.val q).1) q
  by_cases hqK : q ∈ K
  · simp only [indicator_of_mem hqK,hq]
  · simp only [indicator_of_notMem hqK]

/-- A genuine closed-strip guard read factors any compact-window value
error through the model Rellich map. The guard can be chosen with both
model trace planes equal to the whole fibre. -/
theorem exists_compactGuardedBodyRead (hp : 2 < p) (hS : S.Valid d)
    (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ V)
    {K U : Set Point} (hK : IsCompact K) (hUK : U ⊆ K)
    (g : Point → ℂ) (hg : MapsTo g U d.surface) (η : Point → ℝ)
    (R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
    (hR : ∀ x, (fun q ↦ ((R x).val q).1) =ᵐ[μ]
      U.indicator (fun q ↦ (S.weight (g q))⁻¹ • η q • (x.val (g q)).1))
    (C : Point → V →L[ℝ] W)
    (hC : MemLp (U.indicator (fun q ↦ S.weight (g q) • C q)) ∞ μ)
    (hη : ∀ q ∈ U, C q ≠ 0 → η q = 1) :
    ∃ L : PolygonW1p S d F p →L[ℝ] Lp W p μ, IsCompactOperator L ∧ ∀ x,
      (L x : Point → W) =ᵐ[μ] U.indicator (fun q ↦ C q (x.val (g q)).1) := by
  obtain ⟨r,hr⟩ := hK.exists_bound_of_continuousOn
    (continuous_fst.abs.continuousOn : ContinuousOn (fun q : Point ↦ |q.1|) K)
  have hU : U ⊆ {q : Point | |q.1| ≤ r} := by
    intro q hq
    simpa only [mem_ofPred_eq,Real.norm_eq_abs,abs_abs] using hr q (hUK hq)
  obtain ⟨L,hL,hVal⟩ := exists_compactStripWindowValue hp Q r
  let a := hC.toLp (U.indicator (fun q ↦ S.weight (g q) • C q))
  let M := Lp.operatorMultiplication p a
  refine ⟨M.comp (L.comp R),(hL.comp_clm R).clm_comp M,fun x ↦ ?_⟩
  filter_upwards [Lp.operatorMultiplication_ae a (L (R x)),hC.coeFn_toLp,hVal (R x),hR x]
    with q hm ha hv hrq
  change M (L (R x)) q = _
  rw [hm,ha,hv]
  by_cases hq : q ∈ U
  · simp only [indicator_of_mem hq,indicator_of_mem (hU hq)] at hrq ⊢
    rw [hrq]
    by_cases hQ : C q = 0
    · simp [hQ]
    · have hWeight := (hS.2.2.2.2.2 (g q) (hg hq)).1.ne'
      rw [hη q hq hQ,one_smul,smul_apply,map_smul,smul_smul,mul_inv_cancel₀ hWeight,one_smul]
  · simp only [indicator_of_notMem hq,zero_apply]

/-- A compact body write only reads model values in a bounded window,
then pulls back by the same measurable inverse as the actual insertion. -/
theorem exists_compactBodyWriteValue (hp : 2 < p)
    (Q : Bool → ℝ → Submodule ℝ V) {U : Set ℂ} (hU : MeasurableSet U)
    (Γ : ℂ → Point) (hΓ : Measurable Γ)
    {r : ℝ} (hΓr : MapsTo Γ U {q : Point | |q.1| ≤ r})
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hMap : (S.measure.restrict U).map Γ ≤ c • μ)
    (C : ℂ → V →L[ℝ] W) (hC : MemLp (U.indicator C) ∞ S.measure) :
    ∃ L : StripW1p 0 Q p →L[ℝ] PolygonLp (V := W) S p, IsCompactOperator L ∧ ∀ x,
      (L x : ℂ → W) =ᵐ[S.measure] U.indicator (fun z ↦ C z ((x.val (Γ z)).1)) := by
  obtain ⟨R,hR,hVal⟩ := exists_compactStripWindowValue hp Q r
  obtain ⟨M,hM⟩ := exists_localLpCoefficientPullback (p := (p : ℝ≥0∞))
    S.measure μ U hU Γ hΓ hc hMap C hC
  have hQ : QuasiMeasurePreserving Γ (S.measure.restrict U) μ :=
    ⟨hΓ.aemeasurable,Measure.absolutelyContinuous_of_le_smul hMap⟩
  refine ⟨M.comp R,hR.clm_comp M,fun x ↦ (hM (R x)).trans ?_⟩
  apply (ae_eq_restrict_iff_indicator_ae_eq₀ hU.nullMeasurableSet).1
  filter_upwards [hQ.tendsto_ae.eventually (hVal x),ae_restrict_mem hU] with z hz hzu
  apply congrArg (C z)
  exact hz.trans (indicator_of_mem (hΓr hzu) _)

end JainFirst.NativeInterface.PolygonBodyLocalization
