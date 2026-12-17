module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.ExactCollars

/-! Local uniform bounds for sequences in the original, unshifted continuation
equation. The smaller threshold leaves room for the squared window radius. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Extraction.SmallEnergy Floer ContinuationEndWindowPassage

set_option autoImplicit false

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

theorem continuationDensity_integrable_closed (u : ContinuationStrip D lower upper input output) :
    IntegrableOn (continuationDensity D u.map) closedStrip := by
  have hμ : (volume : Measure R2).restrict closedStrip = volume.restrict openStrip := by
    apply Measure.restrict_congr_set
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with z hz
    exact ⟨hz, fun hz' ↦ Ioo_subset_Icc_self hz'⟩
  rw [IntegrableOn, hμ]
  exact u.finiteEnergy

/-- Below half the gradient threshold on one ball, the original
embedded first derivatives are bounded on an entire concentric subwindow. -/
theorem continuation_gradient_bound_on_subwindow
    {i : M → Y} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q))
    {z₀ : R2} {r : ℝ} (hr : 0 < r)
    (hEn : ∀ᶠ n in atTop, (∫ q in W z₀ r, continuationDensity D (u n).map q) < δ / 2) :
    ∃ B ≥ 0, ∀ᶠ n in atTop, ∀ z ∈ W z₀ (r / 2),
      ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ≤ B := by
  let ρ := min (r / 4) (min (1 / 4) (δ / 4))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hρ4 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r / 4 := min_le_left _ _
  have hρsq : ρ ^ 2 < δ / 2 := by
    have : ρ ^ 2 ≤ (1 / 4) * (δ / 4) := by
      rw [sq]; exact mul_le_mul hρ4 hρδ hρ.le (by norm_num)
    linarith
  refine ⟨C * δ / ρ ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [hEn] with n hn z hz
  let e := continuationDensity D (u n).map
  have hSub : ball z ρ ⊆ ball z₀ r := by
    intro q hq
    have hq' := mem_ball.1 hq
    have hz' := mem_ball.1 hz.1
    exact mem_ball.2 ((dist_triangle q z z₀).trans_lt (by linarith))
  have hWSub : W z ρ ⊆ W z₀ r := inter_subset_inter_left _ hSub
  have hMeas (x : R2) (R : ℝ) : MeasurableSet (W x R) :=
    measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hInt : IntegrableOn e (W z₀ r) :=
    (continuationDensity_integrable_closed (u n)).mono_set inter_subset_right
  have hPos : 0 ≤ᵐ[volume.restrict (W z₀ r)] e := by
    apply (ae_restrict_iff' (hMeas z₀ r)).2
    filter_upwards [closedStrip_ae_le_openStrip (S := W z₀ r) inter_subset_right] with q hq hqW
    exact (u n).density_nonneg (hq hqW)
  have hEle : (∫ q in W z ρ, e q) ≤ ∫ q in W z₀ r, e q :=
    setIntegral_mono_set hInt hPos (Eventually.of_forall hWSub)
  have hEδ : ρ ^ 2 + ∫ q in W z ρ, e q < δ := by linarith
  have h := hEstimate n hz.2 hρ hρ4 hEδ
  set d := ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖
  have hCm := mul_le_mul_of_nonneg_left hEδ.le hC
  have hd : d ^ 2 ≤ C * δ / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hd' : d ≤ d ^ 2 + 1 := by nlinarith [sq_nonneg (d - 1 / 2)]
  linarith

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_gradient_bound_on_subwindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_gradient_bound_on_subwindow
