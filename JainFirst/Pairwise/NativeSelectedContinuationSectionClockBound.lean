module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedClock
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2TraceBound

/-! Quantitative first-jet bounds for the actual two continuation clock
features. Both end proofs use the literal affine formula in the transverse
coordinate, not a hypothesis of longitudinal stationarity of the strip. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "V" => Icc (0 : ℝ) 1

/-- Exact affine transverse tails supply the full two-variable derivative
bounds needed to form a compact feature jet background. -/
theorem exists_continuationClock_firstJetBound_of_affineTails
    (f : Point → ℝ) (hf : ContDiffOn ℝ ∞ f closedStrip)
    (l r c₀ m₀ c₁ m₁ : ℝ)
    (hLeft : ∀ z ∈ closedStrip, z.1 ≤ l → f z = c₀ + m₀ * z.2)
    (hRight : ∀ z ∈ closedStrip, r ≤ z.1 → f z = c₁ + m₁ * z.2) :
    ∃ B ≥ 0, ∀ z ∈ closedStrip, ‖fderivWithin ℝ f closedStrip z‖ ≤ B := by
  have hd (c m : ℝ) (z : Point) (hz : z ∈ closedStrip) :
      fderivWithin ℝ (fun w : Point ↦ c + m * w.2) closedStrip z =
        m • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ((hasFDerivAt_snd.const_smul m).const_add c).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_closedStrip z hz)
  refine exists_closedStrip_fderivWithin_bound_of_tails (hf.of_le (by simp)) ?_ ?_
  · refine ⟨‖m₀ • ContinuousLinearMap.snd ℝ ℝ ℝ‖, ?_⟩
    filter_upwards [eventually_lt_atBot l] with s hs
    intro t ht
    let z : Point := (s, t)
    have hO : IsOpen {w : Point | w.1 < l} := isOpen_lt continuous_fst continuous_const
    have he : f =ᶠ[𝓝[closedStrip] z] fun w ↦ c₀ + m₀ * w.2 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hs), self_mem_nhdsWithin] with w hw h
      exact hLeft w h (show w.1 < l from hw).le
    rw [he.fderivWithin_eq_of_mem ht, hd c₀ m₀ z ht]
  · refine ⟨‖m₁ • ContinuousLinearMap.snd ℝ ℝ ℝ‖, ?_⟩
    filter_upwards [eventually_gt_atTop r] with s hs
    intro t ht
    let z : Point := (s, t)
    have hO : IsOpen {w : Point | r < w.1} := isOpen_lt continuous_const continuous_fst
    have he : f =ᶠ[𝓝[closedStrip] z] fun w ↦ c₁ + m₁ * w.2 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hs), self_mem_nhdsWithin] with w hw h
      exact hRight w h (show r < w.1 from hw).le
    rw [he.fderivWithin_eq_of_mem ht, hd c₁ m₁ z ht]

theorem exists_taperedGaugeClock_firstJetBound (forward : Bool) :
    ∃ B ≥ 0, ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ taperedGaugeClock forward
        (stripParameter w.1, chordParameter w.2)) closedStrip z‖ ≤ B := by
  let c₀ : ℝ := if forward then 0 else 1
  let c₁ : ℝ := if forward then 1 else 0
  apply exists_continuationClock_firstJetBound_of_affineTails _
    (contDiffOn_taperedGaugeClock forward) 0 1 c₀ (-c₀) c₁ (-c₁)
  · intro z hz hLeft
    rw [taperedGaugeClock, movingBoundaryClock_nonpos forward hLeft,
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
    change (1 - z.2) * c₀ = c₀ + -c₀ * z.2
    ring
  · intro z hz hRight
    rw [taperedGaugeClock, movingBoundaryClock_one_le forward hRight,
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
    change (1 - z.2) * c₁ = c₁ + -c₁ * z.2
    ring

theorem exists_continuationBoundedLength_firstJetBound :
    ∃ B ≥ 0, ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ continuationBoundedLength 1 w.1) closedStrip z‖ ≤ B := by
  apply exists_continuationClock_firstJetBound_of_affineTails _
    ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn (-2) 2 (-2) 0 2 0
  · intro z _ h
    have hv := continuationBoundedLength_left_const (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : z.1 ≤ -(1 + 1))
    rw [show -(1 + 1 : ℝ) = -2 by norm_num] at hv
    simpa only [Function.comp_apply, zero_mul, add_zero] using hv
  · intro z _ h
    have hv := continuationBoundedLength_right_const (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 1 + 1 ≤ z.1)
    rw [show (1 + 1 : ℝ) = 2 by norm_num] at hv
    simpa only [Function.comp_apply, zero_mul, add_zero] using hv

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
