module

public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedStrip
public import JainFirst.StripBubble2Native
public import JainFirst.StripBubbleAccounting
import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartFree
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! Small-energy estimates on the actual complex balls in the selected strips. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "e" => Complex.equivRealProdCLM
local notation "Sℂ" => StripCompactness.complexStrip

section Coordinates

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {x y : Floer.HamiltonianChord D L₀ L₁}

/-- The native real and complex densities give the same integral on corresponding strip sets.
The two closed boundary lines have measure zero. -/
theorem stripIntegral_eq_complexDensity_preimage (u : Floer.Strip D x y)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ Floer.closedStrip) :
    (∫ w in S, Floer.stripDensity D u.map w) = ∫ w in e ⁻¹' S, u.complexDensity w := by
  have ho : MeasurableSet (e ⁻¹' Floer.openStrip) :=
    ((isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).preimage
      Complex.equivRealProdCLM.continuous).measurableSet
  have hmp : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  rw [Floer.Strip.complexDensity, setIntegral_indicator ho, ← preimage_inter,
    hmp.setIntegral_preimage_emb Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding]
  apply setIntegral_congr_set
  filter_upwards [closedStrip_ae_le_openStrip hS] with w hw
  exact ⟨fun h ↦ ⟨h, hw h⟩, fun h ↦ h.1⟩

private theorem strip_squareIntegral_le_complexBall (u : Floer.Strip D x y) (z : ℂ) (r : ℝ) :
    (∫ w in ball (e z) (r / 2) ∩ Floer.closedStrip, Floer.stripDensity D u.map w) ≤
      ∫ w in ball z r ∩ Sℂ, u.complexDensity w := by
  rw [stripIntegral_eq_complexDensity_preimage u inter_subset_right]
  refine setIntegral_mono_set u.integrable_complexDensity.integrableOn
    (Eventually.of_forall u.complexDensity_nonneg) (Eventually.of_forall fun w hw ↦ ?_)
  change e w ∈ ball (e z) (r / 2) ∩ Floer.closedStrip at hw
  have h := dist_equivRealProdCLM_symm_le (e w) (e z)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  have hd : dist (e w) (e z) < r / 2 := mem_ball.1 hw.1
  exact ⟨mem_ball.2 (by linarith), hw.2⟩

private theorem norm_fderivWithin_stripComplexMap_le {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {ι : M → W} (hι : ContMDiff I 𝓘(ℝ, W) 1 ι)
    (u : Floer.Strip D x y) {z : ℂ} (hz : z ∈ Sℂ) :
    ‖fderivWithin ℝ (ι ∘ u.complexMap) Sℂ z‖ ≤
      ‖fderivWithin ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip (e z)‖ := by
  have hU : UniqueDiffWithinAt ℝ Sℂ z :=
    (Complex.equivRealProdCLM.uniqueDiffOn_preimage_iff.mpr uniqueDiffOn_closedStrip) z hz
  have hF : ContDiffOn ℝ 1 (ι ∘ Floer.stripMap u.map) Floer.closedStrip :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (u.smooth.of_le (by simp)))
  have hDiff : DifferentiableWithinAt ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip (e z) :=
    hF.differentiableOn_one _ hz
  have hNorm : ‖Complex.equivRealProdCLM.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    change ‖e w‖ ≤ 1 * ‖w‖
    simpa only [one_mul, map_zero, dist_zero_right] using
      Complex.dist_equivRealProdCLM_le w (0 : ℝ × ℝ)
  change ‖fderivWithin ℝ ((ι ∘ Floer.stripMap u.map) ∘ e) Sℂ z‖ ≤ _
  rw [fderivWithin_comp z hDiff Complex.equivRealProdCLM.differentiableAt.differentiableWithinAt
      (fun _ hw ↦ hw) hU,
    Complex.equivRealProdCLM.hasFDerivAt.hasFDerivWithinAt.fderivWithin hU]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hNorm)

private theorem stripComplexDensity_eq_within_of_mem_open (u : Floer.Strip D x y) {z : ℂ}
    (hz : e z ∈ Floer.openStrip) :
    u.complexDensity z = floerEnergyDensityWithin form (fun _ _ ↦ 0) (fun w p ↦ D.hamiltonian (w.2, p))
      (Floer.stripMap u.map) Floer.closedStrip (e z) := by
  have hnhds : Floer.closedStrip ∈ 𝓝 (e z) :=
    Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  rw [Floer.Strip.complexDensity, indicator_of_mem (show z ∈ e ⁻¹' Floer.openStrip from hz),
    floerEnergyDensityWithin_of_mem_nhds form _ _ _ hnhds]
  exact u.density_eq_intrinsic_floerEnergyDensity (e z)

end Coordinates

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "ω" => sphereProductForm Dt

/-- One threshold and one constant for the entire selected family on relative complex balls.
The last bound retains the intrinsic within-strip density at the boundary. -/
theorem selected_smallEnergy_strip_complex :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (a : V5.Native.HamiltonianSeedParameters) (X Y : Option V2.Label)
      (x y : (Polygon.selectedGeometry G φ a).Generators X Y)
      (u : Floer.Strip ((Polygon.selectedGeometry G φ a).pairData X Y) x y)
      ⦃z : ℂ⦄ ⦃r : ℝ⦄, z ∈ Sℂ → 0 < r → r ≤ 1 / 4 →
      let D := (Polygon.selectedGeometry G φ a).pairData X Y
      let m := r ^ 2 + ∫ w in ball z r ∩ Sℂ, u.complexDensity w
      m < δ → r ^ 2 * ‖fderivWithin ℝ (sphereProductInclusion Dt ∘ u.complexMap) Sℂ z‖ ^ 2 ≤ C * m ∧
        r ^ 2 * u.complexDensity z ≤ C * m ∧
        r ^ 2 * floerEnergyDensityWithin (ω) (fun _ _ ↦ 0) (fun w p ↦ D.hamiltonian (w.2, p))
          (Floer.stripMap u.map) Floer.closedStrip (e z) ≤ C * m := by
  obtain ⟨δ, hδ, C, hC, hSE⟩ := selected_smallEnergy_strip G φ
  refine ⟨δ, hδ, 4 * C, by positivity, ?_⟩
  intro a X Y x y u z r hz hr hr4
  dsimp only
  intro hsmall
  let D := (Polygon.selectedGeometry G φ a).pairData X Y
  let mR := (r / 2) ^ 2 + ∫ w in ball (e z) (r / 2) ∩ Floer.closedStrip, Floer.stripDensity D u.map w
  let mC := r ^ 2 + ∫ w in ball z r ∩ Sℂ, u.complexDensity w
  have hmass : mR ≤ mC :=
    add_le_add (by nlinarith only [sq_nonneg r]) (strip_squareIntegral_le_complexBall u z r)
  obtain ⟨hDerivR, hDensityR⟩ := hSE a X Y x y u (z := e z) (r := r / 2) hz
    (half_pos hr) (by linarith) (hmass.trans_lt hsmall)
  have hRescale {p : ℝ} (hp : (r / 2) ^ 2 * p ≤ C * mR) : r ^ 2 * p ≤ (4 * C) * mC := by
    calc
      _ = 4 * ((r / 2) ^ 2 * p) := by ring
      _ ≤ 4 * (C * mR) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hmass (mul_nonneg (by norm_num) hC)
  have hNorm := norm_fderivWithin_stripComplexMap_le
    ((sphereProductInclusion_contMDiff Dt).of_le (by simp)) u hz
  have hDeriv := hRescale ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
    (sq_nonneg (r / 2))).trans hDerivR)
  have hDensity := hRescale hDensityR
  refine ⟨hDeriv, ?_, hDensity⟩
  by_cases hOpen : e z ∈ Floer.openStrip
  · rw [stripComplexDensity_eq_within_of_mem_open u hOpen]
    exact hDensity
  · rw [Floer.Strip.complexDensity, indicator_of_notMem (show z ∉ e ⁻¹' Floer.openStrip from hOpen),
      mul_zero]
    have hNonneg : 0 ≤ mC := add_nonneg (sq_nonneg r)
      (setIntegral_nonneg_of_ae (Eventually.of_forall u.complexDensity_nonneg))
    exact mul_nonneg (mul_nonneg (by norm_num) hC) hNonneg

end JainFirst.Unconditional.Extraction.SmallEnergy
