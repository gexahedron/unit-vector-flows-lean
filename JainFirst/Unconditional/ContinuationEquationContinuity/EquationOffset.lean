module

public import JainFirst.NativeInterface.V2.StripSpaces
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Continuity of the actual continuation preglue offset

The splice window of a continuation breaking moves with its neck. Near a fixed
neck, one compact window contains those supports. Multiplication by the
original exponential weight on that window is one fixed bounded operator into
the original strip L4 space. Consequently norm continuity of the unweighted
centre coefficient implies continuity of the literal retained offset. No
vanishing of the offset and no global bound on its exponentially weighted norm
are assumed.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- Restriction of the original exponential weight to any fixed compact
physical window belongs to the original L4 target. -/
theorem memLp_compactOffsetWeight (δ : ℝ) {K : Set Point} (hK : IsCompact K) :
    MemLp (K.indicator (fun z : Point ↦ Real.exp (δ * |z.1|))) 4 ν := by
  have hw : Continuous (fun z : Point ↦ Real.exp (δ * |z.1|)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  have hFinite : ν K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  let : IsFiniteMeasure (Measure.restrict ν K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hFinite⟩
  exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
    (MemLp.of_bound (hw.continuousOn.aestronglyMeasurable hK.measurableSet) M
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hM)))

/-- The fixed physical-window scalar weight. -/
def compactOffsetWeight (δ : ℝ) {K : Set Point} (hK : IsCompact K) : Lp ℝ 4 ν :=
  (memLp_compactOffsetWeight δ hK).toLp
    (K.indicator (fun z : Point ↦ Real.exp (δ * |z.1|)))

theorem compactOffsetWeight_ae (δ : ℝ) {K : Set Point} (hK : IsCompact K) :
    (compactOffsetWeight δ hK : Point → ℝ) =ᵐ[ν]
      K.indicator (fun z : Point ↦ Real.exp (δ * |z.1|)) :=
  (memLp_compactOffsetWeight δ hK).coeFn_toLp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One bounded operator for a locally common splice window. The full
infinite-strip measure and the original positive weight remain unchanged. -/
def compactOffsetMap (δ : ℝ) {K : Set Point} (hK : IsCompact K) :
    (Point →ᵇ E) →L[ℝ] StripLp (E := E) 4 :=
  ((ContinuousLinearMap.apply ℝ (StripLp (E := E) 4) (compactOffsetWeight δ hK)).comp
    ((Lp.operatorMultiplication (𝕜 := ℝ) (μ := ν) 4).comp
      (BoundedContinuousFunction.toLpTop ν ℝ))).comp
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.compLeftContinuousBounded Point)

theorem compactOffsetMap_ae (δ : ℝ) {K : Set Point} (hK : IsCompact K)
    (f : Point →ᵇ E) :
    (compactOffsetMap δ hK f : Point → E) =ᵐ[ν]
      fun z ↦ K.indicator (fun w : Point ↦ Real.exp (δ * |w.1|)) z • f z := by
  let c : Point →ᵇ (ℝ →L[ℝ] E) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.compLeftContinuousBounded Point f
  filter_upwards [Lp.operatorMultiplication_ae
    (BoundedContinuousFunction.toLpTop ν ℝ c) (compactOffsetWeight δ hK),
    BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) c,
    compactOffsetWeight_ae δ hK] with z hz hc hw
  change compactOffsetMap δ hK f z =
    (BoundedContinuousFunction.toLpTop ν ℝ c) z (compactOffsetWeight δ hK z) at hz
  rw [hc, hw] at hz
  exact hz

/-- The compact-window operator equals the original weighted coefficient
whenever that coefficient vanishes outside the window on the open strip. -/
theorem compactOffsetMap_ae_of_support (δ : ℝ) {K : Set Point} (hK : IsCompact K)
    (f : Point →ᵇ E)
    (hSupport : ∀ z ∈ Floer.openStrip, z ∉ K → f z = 0) :
    (compactOffsetMap δ hK f : Point → E) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • f z := by
  filter_upwards [compactOffsetMap_ae δ hK f, Floer.openStrip_ae] with z hz hzS
  rw [hz]
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK]
  · rw [indicator_of_notMem hzK, zero_smul, hSupport z hzS hzK, smul_zero]

/-- A prescribed L4 offset is identified with the bounded-window
operator by its actual almost-everywhere residual formula. -/
theorem compactOffsetMap_eq_offset (δ : ℝ) {K : Set Point} (hK : IsCompact K)
    (f : Point →ᵇ E) (offset : StripLp (E := E) 4)
    (hSupport : ∀ z ∈ Floer.openStrip, z ∉ K → f z = 0)
    (hOffset : (offset : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • f z) :
    compactOffsetMap δ hK f = offset := by
  apply Lp.ext
  exact (compactOffsetMap_ae_of_support δ hK f hSupport).trans hOffset.symm

/-- Local continuity of literal offsets with a common compact physical
support. This applies to moving splice windows on any parameter neighbourhood
on which they lie in one fixed compact set. -/
theorem continuousOn_offset_of_compact_support
    {Q : Type} [TopologicalSpace Q] (δ : ℝ) {K : Set Point} (hK : IsCompact K)
    (f : Q → Point →ᵇ E) (offset : Q → StripLp (E := E) 4) (N : Set Q)
    (hf : ContinuousOn f N)
    (hSupport : ∀ q ∈ N, ∀ z ∈ Floer.openStrip, z ∉ K → f q z = 0)
    (hOffset : ∀ q ∈ N, (offset q : Point → E) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • f q z) :
    ContinuousOn offset N := by
  exact ((compactOffsetMap (E := E) δ hK).continuous.comp_continuousOn hf).congr
    (fun q hq ↦ (compactOffsetMap_eq_offset δ hK (f q) (offset q)
      (hSupport q hq) (hOffset q hq)).symm)

end JainFirst.Unconditional.ContinuationEquationContinuity
