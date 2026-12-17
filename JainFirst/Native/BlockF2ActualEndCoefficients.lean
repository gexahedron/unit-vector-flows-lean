module

public import JainFirst.Native.BlockF2CommonDecay
public import JainFirst.StripGluingChartBounds
import all JainFirst.StripGluingChartBounds
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2CommonDecay

/-!
# First-order coefficient decay in the actual native end charts

The coordinate C¹ decay controls the pushed-forward complex structure,
its first derivative within the closed strip, and the zeroth-order term
of the local quasilinear Cauchy–Riemann operator.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)

/-- The actual zeroth-order CR coefficient in a manifold chart. -/
def stripChartZerothOrder {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → V →L[ℝ] V) (w : Point → V) (z : Point) : V →L[ℝ] V :=
  (ContinuousLinearMap.apply ℝ V (fderivWithin ℝ w Floer.closedStrip z (0, 1))).comp
    (fderiv ℝ A (w z))

/-- A genuine small-coordinate C¹ profile implies first-order decay of the
principal field and zeroth-order coefficient, including at both strip edges. -/
theorem exists_stripChart_coefficients_decay_of_C1
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → V →L[ℝ] V) (hA : ContDiffAt ℝ 1 A 0) (w : Point → V)
    {ℓ : Filter ℝ} (ρ : ℝ → ℝ) (hρ : Tendsto ρ ℓ (𝓝 0))
    {C : ℝ} (hC : 0 < C)
    (hw : ∀ᶠ s in ℓ, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ w Floer.closedStrip (s, r) ∧
      ‖w (s, r)‖ + ‖fderivWithin ℝ w Floer.closedStrip (s, r)‖ ≤ C * ρ s) :
    ∃ B > 0, ∀ᶠ s in ℓ, ∀ r ∈ Icc (0 : ℝ) 1,
      ‖A (w (s, r)) - A 0‖ + ‖fderivWithin ℝ (A ∘ w) Floer.closedStrip (s, r)‖ +
        ‖stripChartZerothOrder A w (s, r)‖ ≤ B * ρ s := by
  obtain ⟨L, hL, r₀, hr₀, hlocal⟩ := StripGluing.exists_local_C1_bound
    (g := fun y ↦ A y - A 0) (hA.sub contDiffAt_const) (sub_self _)
  have hsmall : ∀ᶠ s in ℓ, C * ρ s < r₀ := by
    have h := hρ.const_mul C
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hr₀)
  refine ⟨2 * L * C, by positivity, ?_⟩
  filter_upwards [hw, hsmall] with s hs hsr
  intro r hr
  let z : Point := (s, r)
  let D := fderivWithin ℝ w Floer.closedStrip z
  have hz : z ∈ Floer.closedStrip := hr
  obtain ⟨hwd, hsize⟩ := hs r hr
  have hmem : w z ∈ ball 0 r₀ := mem_ball_zero_iff.mpr
    ((le_add_of_nonneg_right (norm_nonneg D)).trans_lt (hsize.trans_lt hsr))
  obtain ⟨hgd, hval, hgdB⟩ := hlocal (w z) hmem
  have hAc : DifferentiableAt ℝ (fun _ : V ↦ A 0) (w z) := differentiableAt_const _
  have hAd : DifferentiableAt ℝ A (w z) := by
    have hfun : (fun y ↦ A y - A 0) + (fun _ : V ↦ A 0) = A := by
      funext y
      exact sub_add_cancel _ _
    rw [← hfun]
    exact hgd.add hAc
  have hAb : ‖fderiv ℝ A (w z)‖ ≤ L := by simpa only [fderiv_sub_const] using hgdB
  have hcompD : fderivWithin ℝ (A ∘ w) Floer.closedStrip z = (fderiv ℝ A (w z)).comp D :=
    (hAd.hasFDerivAt.comp_hasFDerivWithinAt z hwd.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip z hz)
  have hJb : ‖fderivWithin ℝ (A ∘ w) Floer.closedStrip z‖ ≤ L * ‖D‖ := by
    rw [hcompD]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hAb (norm_nonneg _))
  have hdt : ‖D (0, 1)‖ ≤ ‖D‖ := by simpa using D.le_opNorm (0, 1)
  have hSb : ‖stripChartZerothOrder A w z‖ ≤ L * ‖D‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL.le (norm_nonneg _))
    intro v
    change ‖fderiv ℝ A (w z) v (D (0, 1))‖ ≤ (L * ‖D‖) * ‖v‖
    have hv : ‖fderiv ℝ A (w z) v‖ ≤ L * ‖v‖ :=
      ((fderiv ℝ A (w z)).le_opNorm v).trans (mul_le_mul_of_nonneg_right hAb (norm_nonneg _))
    calc ‖fderiv ℝ A (w z) v (D (0, 1))‖ ≤ ‖fderiv ℝ A (w z) v‖ * ‖D (0, 1)‖ :=
      (fderiv ℝ A (w z) v).le_opNorm _
    _ ≤ (L * ‖v‖) * ‖D‖ := mul_le_mul hv hdt (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))
    _ = _ := by ring
  change ‖A (w z) - A 0‖ + ‖fderivWithin ℝ (A ∘ w) Floer.closedStrip z‖ +
    ‖stripChartZerothOrder A w z‖ ≤ (2 * L * C) * ρ s
  calc
    _ ≤ L * ‖w z‖ + L * ‖D‖ + L * ‖D‖ := add_le_add (add_le_add hval hJb) hSb
    _ ≤ (2 * L) * (‖w z‖ + ‖D‖) := by nlinarith [mul_nonneg hL.le (norm_nonneg (w z))]
    _ ≤ (2 * L) * (C * ρ s) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by ring

end JainFirst.Native.Slice.Block
