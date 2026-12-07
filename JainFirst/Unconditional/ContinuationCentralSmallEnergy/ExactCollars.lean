module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.WindowGradient
import all JainFirst.Floer.CompactStripShift

/-! The actual gradient estimate in the unchanged exact collars of the
continuation strip. The original continuation density is used even at a
window touching one of the two boundary lines. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy Floer ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

theorem continuation_ball_mass_nonneg (u : ContinuationStrip D lower upper input output)
    (z : R2) (r : ℝ) : 0 ≤ ∫ q in W z r, continuationDensity D u.map q := by
  have hm : MeasurableSet (W z r) :=
    measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  refine integral_nonneg_of_ae ((ae_restrict_iff' hm).2 ?_)
  filter_upwards [closedStrip_ae_le_openStrip (S := W z r) inter_subset_right] with q hq hw
  exact u.density_nonneg (hq hw)

variable [T2Space M]
theorem actual_collar_gradient {i : M → Y} {L₀ L₁ K : Set M} {δ C : ℝ}
    (hEstimate : LocalGradientEstimate P i L₀ L₁ K δ C)
    (u : ContinuationStrip D lower upper input output)
    {A : Set ℝ} (hExact : D.ExactOnStripData P A)
    (hL₀ : ∀ s ∈ A, lower (stripParameter s) = L₀)
    (hL₁ : ∀ s ∈ A, upper (stripParameter s) = L₁)
    {z : R2} (hz : z ∈ closedStrip) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hA : ∀ q ∈ W z r, q.1 ∈ A)
    (hConf : MapsTo (stripMap u.map) (W z r) K)
    (hE : r ^ 2 + ∫ q in W z r, continuationDensity D u.map q < δ) :
    r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤
      C * (r ^ 2 + ∫ q in W z r, continuationDensity D u.map q) := by
  have hshift : compactStripShift 0 u.map = u.map := compactStripShift_zero _
  have hm : MeasurableSet (W z r) :=
    measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hDensity (q : R2) (hqo : q ∈ openStrip) (hqA : q.1 ∈ A) :
      stripDensity P u.map q = continuationDensity D u.map q := by
    simpa only [hshift, add_zero, Prod.mk_zero_zero] using
      u.compactStripShift_density_onEnd hExact 0 q hqo (by rwa [add_zero])
  have hIntEq : (∫ q in W z r, stripDensity P u.map q) = ∫ q in W z r, continuationDensity D u.map q := by
    refine setIntegral_congr_ae hm ?_
    filter_upwards [closedStrip_ae_le_openStrip (S := W z r) inter_subset_right] with q hq hw
    exact hDensity q (hq hw) (hA q hw)
  have hInt : IntegrableOn (stripDensity P u.map) (W z r) := by
    simpa only [hshift] using shifted_density_integrable u hExact 0 hm inter_subset_right
      (fun q hq ↦ by rw [add_zero]; exact hA q hq)
  have h0 : 0 ≤ r ^ 2 + ∫ q in W z r, stripDensity P u.map q := by
    rw [hIntEq]
    exact add_nonneg (sq_nonneg _) (continuation_ball_mass_nonneg u z r)
  have h := hEstimate u.map hz hr hr4 u.smooth
    (fun q hq ↦ by
      have hc : q.1 + 0 ∈ A := by rw [add_zero]; exact hA q ⟨hq.1, Ioo_subset_Icc_self hq.2⟩
      have heq := shifted_intrinsic_equation u hExact 0 hq.2 hc
      rw [hshift] at heq
      exact heq)
    (fun q hq hq0 ↦ by
      simpa only [hshift] using shifted_at_lower u hL₀ 0 hq0
        (by rw [add_zero]; exact hA q ⟨hq, by simp [closedStrip, hq0]⟩))
    (fun q hq hq1 ↦ by
      simpa only [hshift] using shifted_at_upper u hL₁ 0 hq1
        (by rw [add_zero]; exact hA q ⟨hq, by simp [closedStrip, hq1]⟩))
    hConf hInt h0 (by rw [hIntEq]; exact hE)
  rwa [hIntEq] at h

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.actual_collar_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.actual_collar_gradient
