module

public import JainFirst.CompactnessG3cBoundaryRemoval
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# The weak equation for a filled boundary puncture

The full derivative bound at a puncture is integrable to an exponent strictly
above two on a smaller half-disc, including its straight edge. The continuous
filling therefore solves the weak Cauchy–Riemann equation with the original
Lagrangian trace. This is the local input for elliptic boundary regularity.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped RealInnerProductSpace Topology

namespace JainFirst

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {Ω : SymplecticForm V}
  {u : ℂ → V} {J : V → V →L[ℝ] V} {L : Submodule ℝ V}
  {x₀ : ℂ} {R c : ℝ} {W K : Set V}

open Classical in
/-- A finite-energy solution in the flat boundary model admits a continuous filling with its
value at the puncture in `K ∩ L`. On a smaller half-disc the filling solves the weak equation
in `W^{1,p}` for some `2 < p < ∞`. The trace on the straight edge is still in `L`. -/
theorem exists_weak_boundaryHalfDisc_filling_above_two
    (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hJL : ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J x w⟫ = 0)
    (hLΩ : ∀ v ∈ L, ∀ w ∈ L, Ω v w = 0) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 3 u ({z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {w | 0 ≤ w.im} z I = J (u z) (fderivWithin ℝ u {w | 0 ≤ w.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v,
      c * ‖v‖ ^ 2 ≤ Ω v (J (u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {w | 0 ≤ w.im} z 1‖ ^ 2)
      ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ q ∈ K ∩ (L : Set V), ∃ r ∈ Ioo 0 R, ∃ p : ENNReal, 2 < p ∧ p < ⊤ ∧
      let v := Function.update u x₀ q
      Tendsto u (𝓝[{z : ℂ | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn v ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) ∧
      MapsTo v ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) K ∧
      (∀ z ∈ ball x₀ R, z.im = 0 → v z ∈ L) ∧
      IsWeakCauchyRiemannOn p ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ r) (fun _ ↦ J) 0 v := by
  let H : Set ℂ := {z | 0 ≤ z.im}
  let D := fderivWithin ℝ u H
  obtain ⟨q, hq, hlim, hv, hvK⟩ := exists_continuousOn_update_boundaryHalfDisc_of_finite_energy
    (ω := Ω) hc hR hW hJ hK hKW hJsq hJL hLΩ hx₀ hu hCR huL huK htame henergy
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKW)
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hbound (z : ℂ) (hz : z ∈ H ∩ (ball x₀ R \ {x₀})) : ‖J (u z)‖ ≤ B₀ :=
    (hB _ (huK hz)).trans (le_max_left _ _)
  obtain ⟨r, hr, hrR, C, hC, hD⟩ := exists_boundary_fderivWithin_power_bound
    (ω := Ω) hc hR hW hJ hK hKW hJsq hJL hLΩ hx₀ hu hCR huL huK htame hbound henergy
  let β := c / boundaryPunctureEnergyConstant Ω B₀
  have hβ : 0 < β := by
    refine div_pos hc ?_
    unfold boundaryPunctureEnergyConstant
    positivity
  let k := 2 + β
  have hk : 2 < k := by dsimp [k]; linarith
  have hk₀ : 0 < k := by linarith
  let p := ENNReal.ofReal k
  have hp : 2 < p := by
    change (2 : ENNReal) < ENNReal.ofReal k
    calc
      (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by norm_num
      _ < ENNReal.ofReal k := (ENNReal.ofReal_lt_ofReal_iff hk₀).2 hk
  have hptop : p < ⊤ := ENNReal.ofReal_lt_top
  let U := H ∩ ball x₀ r
  let S := H ∩ (ball x₀ r \ {x₀})
  let v := Function.update u x₀ q
  have hh : IsClosed H := isClosed_le continuous_const Complex.continuous_im
  have hs : MeasurableSet S := hh.measurableSet.inter
    (measurableSet_ball.diff (measurableSet_singleton _))
  have hU : MeasurableSet U := hh.measurableSet.inter measurableSet_ball
  have hsub : U ⊆ H ∩ ball x₀ R := inter_subset_inter_right _ (ball_subset_ball hrR.le)
  have hSsub : S ⊆ H ∩ (ball x₀ R \ {x₀}) := fun z hz ↦ ⟨hz.1, (hsub ⟨hz.1, hz.2.1⟩).2, hz.2.2⟩
  have hO : IsOpen (ball x₀ r \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  have huniq : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hO
  have hDc : ContinuousOn D S :=
    ((hu.mono hSsub).continuousOn_fderivWithin huniq (by norm_num)).congr
      fun z hz ↦ (fderivWithin_inter (hO.mem_nhds hz.2)).symm
  have hsets : U =ᵐ[volume] S := by
    filter_upwards [volume.ae_ne x₀] with z hz
    simp [U, S, hz]
  have hmeas : AEStronglyMeasurable D (volume.restrict U) := by
    rw [Measure.restrict_congr_set hsets]
    exact hDc.aestronglyMeasurable hs
  have hpower : -(Module.finrank ℝ ℂ : ℝ) < (β - 1) * k := by
    rw [Complex.finrank_real_complex]
    dsimp [k]
    nlinarith [sq_nonneg β]
  have hint : IntegrableOn (fun z ↦ ‖D z‖ ^ k) U := by
    have hmajor : IntegrableOn (fun z ↦ C ^ k * ‖z - x₀‖ ^ ((β - 1) * k)) U := by
      change Integrable _ (volume.restrict (H ∩ ball x₀ r))
      simpa only [norm_sub_rev x₀] using
        ((integrableOn_norm_sub_rpow_ball (mu := volume) hpower x₀).mono_set
          (inter_subset_right : U ⊆ ball x₀ r)).const_mul (C ^ k)
    have hm : AEStronglyMeasurable (fun z ↦ ‖D z‖ ^ k) (volume.restrict U) := by
      rw [Measure.restrict_congr_set hsets]
      exact (hDc.norm.rpow_const (fun _ _ ↦ Or.inr hk₀.le)).aestronglyMeasurable hs
    refine hmajor.mono' hm ?_
    filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae (volume.ae_ne x₀)] with z hz hne
    have hb := hD z ⟨hz.1, hz.2, hne⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have h := Real.rpow_le_rpow (norm_nonneg _) hb hk₀.le
    rwa [Real.mul_rpow hC.le (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _)] at h
  have hDp : MemLp D p (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hk₀)
      ENNReal.ofReal_ne_top).1
    change IntegrableOn (fun z ↦ ‖D z‖ ^ (ENNReal.ofReal k).toReal) U
    rwa [ENNReal.toReal_ofReal hk₀.le]
  have hvU : ContinuousOn v U := hv.mono hsub
  have hintD : LocallyIntegrableOn D (interior U) volume :=
    (hDp.memLpLoc.mono_set interior_subset).locallyIntegrableOn
      ((by norm_num : (1 : ENNReal) ≤ 2).trans hp.le) isOpen_interior.isLocallyClosed
  have hweak : HasWeakFDerivOn volume (Opens.interior U) v D := by
    refine hasWeakFDerivOn_of_hasFDerivAt_off_countable
      (s := {x₀}) (countable_singleton x₀) (hvU.mono interior_subset) hintD ?_
    intro z hz
    have hzU : U ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz.1
    have hzne : z ≠ x₀ := hz.2
    have hn : {x₀}ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hzne
    have hSnear : H ∩ (ball x₀ R \ {x₀}) ∈ 𝓝 z :=
      mem_of_superset (inter_mem hzU hn) fun w hw ↦ ⟨hw.1.1, (hsub hw.1).2, hw.2⟩
    have hHnear : H ∈ 𝓝 z := mem_of_superset hzU inter_subset_left
    change HasFDerivAt v (fderivWithin ℝ u H z) z
    rw [fderivWithin_of_mem_nhds hHnear]
    have hdu := ((hu.contDiffAt hSnear).differentiableAt (by norm_num)).hasFDerivAt
    exact hdu.congr_of_eventuallyEq
      (eventually_of_mem hn fun w hw ↦ Function.update_of_ne hw q u)
  have heq : ∀ᵐ z ∂volume.restrict (interior U), D z 1 + J (v z) (D z I) = 0 := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      ae_restrict_of_ae (volume.ae_ne x₀)] with z hz hne
    have hzR := hsub (interior_subset hz)
    have hzS : z ∈ H ∩ (ball x₀ R \ {x₀}) := ⟨hzR.1, hzR.2, hne⟩
    change D z 1 + J (Function.update u x₀ q z) (D z I) = 0
    rw [Function.update_of_ne hne, hCR z hzS, hJsq _ (huK hzS), add_neg_cancel]
  refine ⟨q, hq, r, ⟨hr, hrR⟩, p, hp, hptop, hlim, hv, hvK, ?_, ?_⟩
  · intro z hz hzim
    rcases eq_or_ne z x₀ with rfl | hne
    · simpa using hq.2
    · simpa [Function.update_of_ne hne] using huL z ⟨hz, hne⟩ hzim
  · exact isWeakCauchyRiemannOn_iff.2 ⟨hvU, hvU.memLpLoc, D, hweak, hDp.memLpLoc, heq⟩

end JainFirst
