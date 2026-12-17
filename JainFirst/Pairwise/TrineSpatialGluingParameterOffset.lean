module

public import JainFirst.Pairwise.TrineSpatialGluingParameterReadout
public import JainFirst.Analysis.RelativeJetSection
public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4

/-!
# A fixed weighted target operator for the gluing offset

The original pregluing residual is supported on the fixed unit neck.
Multiplication by its weighted characteristic function is therefore a
bounded operator from bounded continuous fibre fields to the original
weighted target. No moving-domain or improper-integral continuity
assumption is needed.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ENNReal Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The closed fixed neck containing the support of the physical offset. -/
def spatialGluingParameterOffsetWindow : Set Point := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

theorem memLp_spatialGluingParameterOffsetWeight (δ : ℝ) :
    MemLp (spatialGluingParameterOffsetWindow.indicator
      (fun z : Point ↦ Real.exp (δ * |z.1|))) 4 μ := by
  have hK : IsCompact spatialGluingParameterOffsetWindow := isCompact_Icc.prod isCompact_Icc
  have hw : Continuous (fun z : Point ↦ Real.exp (δ * |z.1|)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  have hFinite : μ spatialGluingParameterOffsetWindow < ∞ := hK.measure_lt_top
  have : IsFiniteMeasure ((μ).restrict spatialGluingParameterOffsetWindow) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hFinite⟩
  exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
    (MemLp.of_bound (hw.continuousOn.aestronglyMeasurable hK.measurableSet) M
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hM)))

/-- The fixed scalar weight, realized in the same original strip measure. -/
def spatialGluingParameterOffsetWeight (δ : ℝ) : Lp ℝ 4 μ :=
  (memLp_spatialGluingParameterOffsetWeight δ).toLp
    (spatialGluingParameterOffsetWindow.indicator (fun z : Point ↦ Real.exp (δ * |z.1|)))

theorem spatialGluingParameterOffsetWeight_ae (δ : ℝ) :
    (spatialGluingParameterOffsetWeight δ : Point → ℝ) =ᵐ[μ]
      spatialGluingParameterOffsetWindow.indicator (fun z : Point ↦ Real.exp (δ * |z.1|)) :=
  (memLp_spatialGluingParameterOffsetWeight δ).coeFn_toLp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical weighted compact-neck inclusion into the original
`L⁴` target, as a continuous linear map. -/
def spatialGluingParameterOffsetMap (δ : ℝ) : (Point →ᵇ E) →L[ℝ] StripLp (E := E) 4 :=
  (applyWeightedCoefficient (V := E) (spatialGluingParameterOffsetWeight δ)).comp
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.compLeftContinuousBounded Point)

theorem spatialGluingParameterOffsetMap_ae (δ : ℝ) (f : Point →ᵇ E) :
    (spatialGluingParameterOffsetMap δ f : Point → E) =ᵐ[μ]
      fun z ↦ spatialGluingParameterOffsetWindow.indicator
        (fun w : Point ↦ Real.exp (δ * |w.1|)) z • f z := by
  filter_upwards [applyWeightedCoefficient_ae (V := E)
    (spatialGluingParameterOffsetWeight δ)
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.compLeftContinuousBounded Point f),
    spatialGluingParameterOffsetWeight_ae δ] with z hz hw
  change spatialGluingParameterOffsetMap δ f z =
    (spatialGluingParameterOffsetWeight δ z) • f z at hz
  exact hz.trans (by rw [hw])

/-- For a coefficient supported on the genuine neck this fixed bounded
operator is exactly the original exponentially weighted residual. -/
theorem spatialGluingParameterOffsetMap_ae_of_support (δ : ℝ) (f : Point →ᵇ E)
    (hSupport : ∀ z ∈ Floer.openStrip, z ∉ chordPreglueWindow → f z = 0) :
    (spatialGluingParameterOffsetMap δ f : Point → E) =ᵐ[μ]
      fun z ↦ Real.exp (δ * |z.1|) • f z := by
  filter_upwards [spatialGluingParameterOffsetMap_ae δ f, Floer.openStrip_ae] with z hz hzS
  rw [hz]
  by_cases hK : z ∈ spatialGluingParameterOffsetWindow
  · rw [indicator_of_mem hK]
  · have hN : z ∉ chordPreglueWindow := by
      intro h
      exact hK ⟨h.1, Ioo_subset_Icc_self h.2⟩
    rw [indicator_of_notMem hK, zero_smul, hSupport z hzS hN, smul_zero]

end JainFirst.Floer.V4
