module

public import JainFirst.Unconditional.NativeTrineRetainedCritical.Main
public import JainFirst.Unconditional.NativeTrineEquationPassage.Consumer
public import JainFirst.Unconditional.PuncturedLevels.Jets
public import JainFirst.Pairwise.TrineHeightCriticalClassSource
public import JainFirst.NativeStripStationaryMass
public import JainFirst.NativeStripShiftMass

/-!
# The same critical principal map has all punctured physical jets

The supplied critical profile's compact mass converges to the zero density
of its stationary principal strip. Thus its original shifted sequence has
small energy on every window away from the single concentration point.
The existing actual local-S equation-passage theorem upgrades this SAME
locally uniform limit to all physical chart jets, without extraction.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCriticalNativeLimit

open Floer Floer.V4 Floer.SplitProduct StripCompactness
open _root_.JainFirst.Pairwise.TrineAmbient
open EquationPassage PuncturedLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)

/-- No positive local energy remains away from the original critical point.
The compact-mass clause belongs to the supplied filled profile itself. -/
theorem critical_windowEnergySmall {η : ℝ} (hη : 0 < η) :
    WindowEnergySmall η P.shiftedSource {P.point} := by
  intro z hz
  have hz' : z ∈ complexStrip \ ({P.point} : Set ℂ) := by
    simpa only [Finset.coe_singleton] using hz
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.1
    (isClosed_singleton.isOpen_compl : IsOpen ({P.point} : Set ℂ)ᶜ) z hz'.2
  let B : Set ℂ := closedBall z (r / 2) ∩ complexStrip
  have hB : IsCompact B := (isCompact_closedBall z (r / 2)).inter_right isClosed_complexStrip
  have hSub : B ⊆ complexStrip \ (P.profile.concentration : Set ℂ) := by
    rw [P.concentration_eq, Finset.coe_singleton]
    intro q hq
    exact ⟨hq.2, hBall (closedBall_subset_ball (half_lt_self hr) hq.1)⟩
  have hZero := hamiltonianStrip_complexDensity_eq_zero_of_stationary
    isSymplectic_trineProductForm P.profile.strip
    ((stationaryStrip_iff_not_nonstationary D _).1 P.stationary)
  have hMass := P.profile.compact_mass B hB hSub
  simp only [hZero, Pi.zero_apply, integral_zero] at hMass
  have hMass' : Tendsto (fun n ↦ ∫ q in B, (P.shiftedSource n).complexDensity q)
      atTop (𝓝 0) := by
    have heq : (fun n ↦ ∫ q in B, (P.shiftedSource n).complexDensity q) =
        (fun n ↦ ∫ q in affineFootprint (P.shift n : ℂ) 1 B,
          (u (P.subsequence n)).complexDensity q) := by
      funext n
      exact (u (P.subsequence n)).longitudinalShift_mass (P.shift n) hB.measurableSet
    rw [heq]
    exact hMass
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hMass'.eventually (gt_mem_nhds hη)] with n hn
  exact (setIntegral_mono_set (s := ball z (r / 2) ∩ complexStrip) (t := B)
    (P.shiftedSource n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (P.shiftedSource n).complexDensity_nonneg)
    (Eventually.of_forall fun q hq ↦ ⟨ball_subset_closedBall hq.1, hq.2⟩)).trans_lt hn

/-- The existing principal-limit upgrade applies to the actual retained
critical profile, preserving its original sequence, shift and limit map. -/
theorem critical_principalLimit :
    PrincipalLimit D globalTrine globalEquators P.shiftedSource {P.point}
      P.principalStrip.complexMap := by
  obtain ⟨η, hη, hPass⟩ := NativeTrineEquationPassage.equationPassageAt D
  exact (hPass input output P.shiftedSource {P.point}
    (critical_windowEnergySmall P hη)).1 _
    (by simpa only [Finset.coe_singleton] using P.shiftedSource_local_convergence)

/-- Restricting the SAME source retains every actual equation, boundary
and within-chart-jet clause of the already identified principal limit. -/
theorem critical_principalLimit_subsequence {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    PrincipalLimit D globalTrine globalEquators (P.shiftedSource ∘ τ) {P.point}
      P.principalStrip.complexMap := by
  obtain ⟨hVal, hSmooth, hEquation, hLower, hUpper, hJets⟩ := critical_principalLimit P
  refine ⟨?_, hSmooth, hEquation, hLower, hUpper, ?_⟩
  · exact nativeProfileLocallyUniformOn_subsequence hVal hτ.tendsto_atTop
  · intro p k
    exact nativeProfileLocallyUniformOn_subsequence (hJets p k) hτ.tendsto_atTop

end JainFirst.Unconditional.NativeTrineCriticalNativeLimit
