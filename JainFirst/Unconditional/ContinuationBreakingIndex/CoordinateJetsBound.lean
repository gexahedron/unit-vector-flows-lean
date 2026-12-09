module

public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Ring

/-!
# First-jet control from the original compact readout

An injective vertical derivative over a compact feature-and-value set is
uniformly bounded below.  The chain rule therefore bounds the coordinate
derivative by the physical derivative and the already bounded feature
derivative.  No inverse coordinate function or derivative bound for that
inverse is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Unconditional.ContinuationBreakingIndex

set_option autoImplicit false

variable {D F X Amb : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]

/-- A lower bound on the same vertical derivative controls the coordinate
part of the chain rule, including the contribution from moving features. -/
theorem norm_coordinateDerivative_le
    (J : F × X →L[ℝ] Amb) (dχ : D →L[ℝ] F) (dξ : D →L[ℝ] X)
    (dPhysical : D →L[ℝ] Amb)
    (hChain : dPhysical = J.comp (dχ.prod dξ))
    {Q C Bχ BPhysical : ℝ} (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hBχ : 0 ≤ Bχ) (hBPhysical : 0 ≤ BPhysical)
    (hVertical : ∀ v : X, ‖v‖ ≤ Q * ‖J (0, v)‖)
    (hJ : ‖J‖ ≤ C) (hχ : ‖dχ‖ ≤ Bχ) (hPhysical : ‖dPhysical‖ ≤ BPhysical) :
    ‖dξ‖ ≤ Q * (BPhysical + C * Bχ) := by
  apply ContinuousLinearMap.opNorm_le_bound dξ (by positivity)
  intro v
  have hIdentity : J (0, dξ v) = dPhysical v - J (dχ v, 0) := by
    rw [hChain]
    change J (0, dξ v) = J (dχ v, dξ v) - J (dχ v, 0)
    rw [← map_sub]
    simp
  have hχv : ‖dχ v‖ ≤ Bχ * ‖v‖ :=
    (dχ.le_opNorm v).trans (mul_le_mul_of_nonneg_right hχ (norm_nonneg v))
  have hJv : ‖J (dχ v, 0)‖ ≤ C * (Bχ * ‖v‖) := by
    have h := J.le_opNorm (dχ v, 0)
    simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at h
    exact h.trans (mul_le_mul hJ hχv (norm_nonneg _) hC)
  have hPv : ‖dPhysical v‖ ≤ BPhysical * ‖v‖ :=
    (dPhysical.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hPhysical (norm_nonneg v))
  calc
    ‖dξ v‖ ≤ Q * ‖J (0, dξ v)‖ := hVertical (dξ v)
    _ = Q * ‖dPhysical v - J (dχ v, 0)‖ := by rw [hIdentity]
    _ ≤ Q * (‖dPhysical v‖ + ‖J (dχ v, 0)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hQ
    _ ≤ Q * (BPhysical * ‖v‖ + C * (Bχ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add hPv hJv) hQ
    _ = (Q * (BPhysical + C * Bχ)) * ‖v‖ := by ring

/-- Compactness of the original feature set and a strict fibre margin give
a global coordinate first-jet bound from the actual physical first jet.
All derivatives are within the same source domain. -/
theorem exists_coordinate_firstJet_bound_of_compact_readout
    [FiniteDimensional ℝ X]
    (readout : F × X → Amb) (hReadout : ContDiff ℝ ∞ readout)
    (K : Set F) (hK : IsCompact K) {ρ r : ℝ} (hr : r < ρ)
    (hInjective : ∀ f ∈ K, ∀ v ∈ ball (0 : X) ρ,
      Injective ((fderiv ℝ readout (f, v)).comp (ContinuousLinearMap.inr ℝ F X)))
    {domain : Set D} (hUnique : UniqueDiffOn ℝ domain)
    (χ : D → F) (ξ : D → X)
    (hχSmooth : ContDiffOn ℝ ∞ χ domain) (hξSmooth : ContDiffOn ℝ ∞ ξ domain)
    (hχK : MapsTo χ domain K) (hξr : ∀ z ∈ domain, ‖ξ z‖ ≤ r)
    {Bχ BPhysical : ℝ} (hBχ : 0 ≤ Bχ) (hBPhysical : 0 ≤ BPhysical)
    (hχBound : ∀ z ∈ domain, ‖fderivWithin ℝ χ domain z‖ ≤ Bχ)
    (hPhysicalBound : ∀ z ∈ domain,
      ‖fderivWithin ℝ (fun w ↦ readout (χ w, ξ w)) domain z‖ ≤ BPhysical) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ domain, ‖fderivWithin ℝ ξ domain z‖ ≤ B := by
  let compactSet : Set (F × X) := K ×ˢ closedBall (0 : X) r
  have hCompact : IsCompact compactSet := hK.prod (isCompact_closedBall _ _)
  have hDerivative : Continuous (fderiv ℝ readout) := hReadout.continuous_fderiv (by simp)
  let vertical (p : F × X) : X →L[ℝ] Amb :=
    (fderiv ℝ readout p).comp (ContinuousLinearMap.inr ℝ F X)
  have hVertical : Continuous vertical := hDerivative.clm_comp continuous_const
  have hVerticalInj : ∀ p ∈ compactSet, Injective (vertical p) := by
    intro p hp
    exact hInjective p.1 hp.1 p.2
      (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hr))
  obtain ⟨Q, hQ, hCoercive⟩ :=
    JainFirst.Floer.V4.exists_norm_bounds_of_compact_injective_family
      hCompact vertical hVertical.continuousOn hVerticalInj
  obtain ⟨C₀, hC₀⟩ := hCompact.exists_bound_of_continuousOn hDerivative.continuousOn
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨Q * (BPhysical + C * Bχ), by positivity, ?_⟩
  intro z hz
  have hp : (χ z, ξ z) ∈ compactSet :=
    ⟨hχK hz, mem_closedBall_zero_iff.mpr (hξr z hz)⟩
  have hIn : HasFDerivWithinAt (fun w ↦ (χ w, ξ w))
      ((fderivWithin ℝ χ domain z).prod (fderivWithin ℝ ξ domain z)) domain z :=
    (hχSmooth.differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
      (hξSmooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hOut := (hReadout.differentiable (by simp) (χ z, ξ z)).hasFDerivAt
  have hChain := (hOut.comp_hasFDerivWithinAt z hIn).fderivWithin (hUnique z hz)
  exact norm_coordinateDerivative_le (fderiv ℝ readout (χ z, ξ z))
    (fderivWithin ℝ χ domain z) (fderivWithin ℝ ξ domain z)
    (fderivWithin ℝ (fun w ↦ readout (χ w, ξ w)) domain z)
    hChain hQ.le hC hBχ hBPhysical
    (fun v ↦ (hCoercive (χ z, ξ z) hp v).2)
    ((hC₀ (χ z, ξ z) hp).trans (le_max_right _ _))
    (hχBound z hz) (hPhysicalBound z hz)

end JainFirst.Unconditional.ContinuationBreakingIndex
