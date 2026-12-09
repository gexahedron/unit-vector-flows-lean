module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredCentreFlatten
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! A continuous family supported on one compact spatial set yields an
L⁴-continuous family under the fixed measure. The native corollary uses the
two true conformal target isometries, not a new target or a raw norm comparison. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear

open NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

/-- The ambient measure need not be finite: only the single common support
has finite measure. No source completion is involved in this target lemma. -/
theorem uniformContinuous_Lp_four_of_joint_compact_indicator
    {J P E : Type} [MetricSpace J] [CompactSpace J] [MetricSpace P] [MeasurableSpace P]
    [BorelSpace P] [NormedAddCommGroup E] {μ : Measure P} {K : Set P}
    (hK : IsCompact K) (hμ : μ K ≠ (⊤ : ℝ≥0∞))
    (f : J → Lp E 4 μ) (g : J × P → E)
    (hg : ContinuousOn g ((univ : Set J) ×ˢ K))
    (hRep : ∀ j : J, (f j : P → E) =ᵐ[μ] K.indicator (fun z ↦ g (j,z))) :
    UniformContinuous f := by
  let Mₑ : ℝ≥0∞ := (μ K) ^ (1/(4:ℝ≥0∞).toReal)
  let M := Mₑ.toReal
  have hMe : Mₑ ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one ENNReal.toReal_nonneg) hμ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hM₁ : 0 < M+1 := add_pos_of_nonneg_of_pos hM zero_lt_one
  have hg' := (isCompact_univ.prod hK).uniformContinuousOn_of_continuous hg
  refine Metric.uniformContinuous_iff.2 (fun η hη ↦ ?_)
  let c := η/(M+1)
  have hc : 0 < c := div_pos hη hM₁
  obtain ⟨r,hr,hUnif⟩ := Metric.uniformContinuousOn_iff.1 hg' c hc
  refine ⟨r,hr,?_⟩
  intro a b hab
  have hDist (z : P) (hz : z ∈ K) : dist (g (a,z)) (g (b,z)) ≤ c := by
    have hPair : dist (a,z) (b,z) < r := by
      rw [Prod.dist_eq,dist_self]
      exact max_lt hab hr
    exact (hUnif (a,z) ⟨mem_univ a,hz⟩ (b,z) ⟨mem_univ b,hz⟩ hPair).le
  have hAE : (f a-f b : Lp E 4 μ) =ᵐ[μ]
      K.indicator (fun z ↦ g (a,z)-g (b,z)) := by
    filter_upwards [Lp.coeFn_sub (f a) (f b), hRep a, hRep b] with z hs ha hb
    rw [hs]
    change (f a) z - (f b) z = _
    rw [ha,hb]
    by_cases hz : z ∈ K
    · simp only [Set.indicator_of_mem hz]
    · simp only [Set.indicator_of_notMem hz,sub_zero]
  have hSM : AEStronglyMeasurable (K.indicator (fun z ↦ g (a,z)-g (b,z))) μ :=
    (Lp.aestronglyMeasurable (f a-f b)).congr hAE
  have hE : eLpNorm (K.indicator (fun z ↦ g (a,z)-g (b,z))) 4 μ ≤ ENNReal.ofReal c * Mₑ :=
    eLpNorm_indicator_sub_le_of_dist_bdd μ (by norm_num : (4:ℝ≥0∞) ≠ ⊤)
      hK.measurableSet.nullMeasurableSet hc.le hSM hDist
  have hReal : (eLpNorm (K.indicator (fun z ↦ g (a,z)-g (b,z))) 4 μ).toReal ≤ c*M := by
    have hFin : ENNReal.ofReal c * Mₑ ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMe
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,M] using
      ENNReal.toReal_mono hFin hE
  calc
    dist (f a) (f b) = ‖f a-f b‖ := dist_eq_norm _ _
    _ = (eLpNorm (K.indicator (fun z ↦ g (a,z)-g (b,z))) 4 μ).toReal := by
      rw [Lp.norm_def,eLpNorm_congr_ae hAE]
    _ ≤ c*M := hReal
    _ < c*(M+1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hc
    _ = η := by dsimp [c]; exact div_mul_cancel₀ _ hM₁.ne'

/-- The target comparison is exactly the native isometry at the varying
scale followed by the inverse native isometry at the fixed base scale.
The compact parameter space can be a closed positive-scale interval. -/
theorem continuous_transported_measured_discTarget_of_joint_centre_support
    {J E : Type} [MetricSpace J] [CompactSpace J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (side : Bool) (node ε₀ : ℝ) (hε₀ : 0 < ε₀) (ε : J → ℝ)
    (hε : ∀ j : J, 0 < ε j)
    (F : ∀ j, Lp E 4 (faceConformalMeasure side node (ε j)))
    (g : J × Point → E)
    (hg : ContinuousOn g ((univ : Set J) ×ˢ discCentreInsertionSupport side node))
    (hRep : ∀ j : J,
      ((faceConformalLpIsometry side node (hε j) (F j) : StripLp (E := E) 4) :
        Point → E) =ᵐ[ν]
        (discCentreInsertionSupport side node).indicator (fun z ↦ g (j,z))) :
    Continuous (fun j ↦ ((faceConformalLpIsometry side node (hε j)).trans
      (faceConformalLpIsometry side node hε₀).symm) (F j)) := by
  let f (j : J) : StripLp (E := E) 4 := faceConformalLpIsometry side node (hε j) (F j)
  have hf : Continuous f :=
    (uniformContinuous_Lp_four_of_joint_compact_indicator
      (isCompact_discCentreInsertionSupport side node)
      (discCentreInsertionSupport_measure_ne_top side node) f g hg hRep).continuous
  exact (faceConformalLpIsometry (E := E) side node hε₀).symm.continuous.comp hf

/-- info: 'JainFirst.Unconditional.DiscNonlinear.uniformContinuous_Lp_four_of_joint_compact_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformContinuous_Lp_four_of_joint_compact_indicator

/-- info: 'JainFirst.Unconditional.DiscNonlinear.continuous_transported_measured_discTarget_of_joint_centre_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_transported_measured_discTarget_of_joint_centre_support

end JainFirst.Unconditional.DiscNonlinear
