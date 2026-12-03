module

public import JainFirst.Native.CompactDiscWeakCompletion
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.MeasureTheory.Function.Lp.Subtype
import all JainFirst.Native.CompactDiscWeakCompletion

/-! Compact sup-norm values write boundedly into the very same native
open-disc area target. The represented a.e. function is literal. -/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 110000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "μK" => (Measure.comap ((↑) : K → ℂ) μ)

theorem ae_roundTorusMovingHemisphereDisc_mem_closed :
    ∀ᵐ z ∂μ, z ∈ K := by
  rw [compactDiscNorm_measure]
  exact (ae_restrict_mem disc.isOpen.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz

local instance instRoundTorusMovingHemisphereDiscFinite : IsFiniteMeasure μ := by
  rw [compactDiscNorm_measure]
  exact isFiniteMeasure_restrict.2
    ((measure_mono (show openDisc ⊆ K from ball_subset_closedBall)).trans_lt
      (isCompact_closedBall (0 : ℂ) 1).measure_lt_top).ne

/-- Bounded writeout of actual continuous closed-source values. -/
def roundTorusMovingHemisphereDiscClosedLp : C(K, E) →L[ℝ] Lp E q μ :=
  (Lp.extendByZeroComapₗᵢ ℝ μ (measurableSet_closedBall : MeasurableSet K)).toContinuousLinearMap.comp
    (ContinuousMap.toLp (q : ℝ≥0∞) μK ℝ)

theorem roundTorusMovingHemisphereDiscClosedLp_ae (f : C(K, E)) :
    ∀ᵐ z ∂μ, ∀ h : z ∈ K, roundTorusMovingHemisphereDiscClosedLp (q := q) f z = f ⟨z, h⟩ := by
  have he : (μ).restrict K = μ :=
    Measure.restrict_eq_self_of_ae_mem ae_roundTorusMovingHemisphereDisc_mem_closed
  have hf : ∀ᵐ z ∂((μ).restrict K), ∀ h : z ∈ K,
      roundTorusMovingHemisphereDiscClosedLp (q := q) f z = f ⟨z, h⟩ := by
    apply (ae_restrict_iff_subtype measurableSet_closedBall).2
    let F₀ := ContinuousMap.toLp (q : ℝ≥0∞) μK ℝ f
    have H : (roundTorusMovingHemisphereDiscClosedLp (q := q) f : ℂ → E) ∘
        ((↑) : K → ℂ) =ᵐ[μK] F₀ :=
      Lp.coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := ℝ)
        (measurableSet_closedBall : MeasurableSet K) F₀
    filter_upwards [H, ContinuousMap.coeFn_toLp (𝕜 := ℝ) μK (p := (q : ℝ≥0∞)) f] with z h₁ h₂
    intro h
    exact h₁.trans h₂
  simpa only [he] using hf

end JainFirst.NativeInterface.V2
