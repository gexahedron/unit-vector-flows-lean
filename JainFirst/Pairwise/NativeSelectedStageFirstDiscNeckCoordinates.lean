module

public import JainFirst.Floer.StripIndependentEnds
public import JainFirst.Floer.ScaledStripData
public import JainFirst.StripBubble2Native
public import JainFirst.StripBubbleAccounting
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartFree
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Analysis.Complex.Basic

/-! # Physical source coordinates for independent-boundary mean value estimates

The original real and complex strip densities and derivatives are compared
directly. The established independent-boundary small-energy theorem supplies
the analytic estimate; no selected polygon family is imported or substituted. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalCoordinates

open Floer Floer.V4 StripCompactness JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

section Coordinates

local notation "e" => Complex.equivRealProdCLM
local notation "Sℂ" => StripCompactness.complexStrip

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

end Coordinates

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- One actual strip datum has a chart-free boundary estimate on complex
source balls, even when its two frozen boundary structures differ. -/
theorem exists_strip_smallEnergy_complex_independent_boundaries
    {form : SmoothTwoForm I M} (hω : form.IsNondegenerate)
    {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) 1 e) (hee : IsEmbedding e)
    {j₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ j₀)
    {j₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (D : StripData form) :
    ∃ δ > 0, ∃ C ≥ 0,
      ∀ (input output : HamiltonianChord D (range j₀) (range j₁))
        (u : Strip D input output) ⦃z : ℂ⦄ ⦃r : ℝ⦄,
        z ∈ complexStrip → 0 < r → r ≤ 1 / 4 →
        r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w < δ →
        r ^ 2 * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ^ 2 ≤
          C * (r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w) := by
  obtain ⟨δ, hδ, C, hC, hev⟩ := exists_uniform_smallEnergy_strip_independentEnds
    hω he hee (D.freezeSmooth_tames 0) (D.freezeSmooth_tames 1) hL₀ hL₁
    (P := fun _ ↦ D) (by intro _ _; simp only [StripData.freezeSmooth_endomorphism, and_self])
    (stripLower_halfChartDataConvergeWithin_const hω D _)
    (stripUpper_halfChartDataConvergeWithin_const hω D _)
  obtain ⟨p, hp⟩ := hev.exists
  refine ⟨δ, hδ, 4 * C, by positivity, ?_⟩
  intro input output u z r hz hr hr4 hsmall
  let mR := (r / 2) ^ 2 +
    ∫ w in ball (Complex.equivRealProdCLM z) (r / 2) ∩ closedStrip, stripDensity D u.map w
  let mC := r ^ 2 + ∫ w in ball z r ∩ complexStrip, u.complexDensity w
  have hmass : mR ≤ mC :=
    add_le_add (by nlinarith only [sq_nonneg r]) (strip_squareIntegral_le_complexBall u z r)
  have hreal := (hp input output u (z := Complex.equivRealProdCLM z) (r := r / 2)
    hz (half_pos hr) (by linarith) (hmass.trans_lt hsmall)).1
  have hnorm := norm_fderivWithin_stripComplexMap_le he u hz
  have hhalf : (r / 2) ^ 2 * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ^ 2 ≤
      C * mR :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (sq_nonneg (r / 2))).trans hreal
  calc
    _ = 4 * ((r / 2) ^ 2 * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ^ 2) := by ring
    _ ≤ 4 * (C * mR) := mul_le_mul_of_nonneg_left hhalf (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hmass (mul_nonneg (by norm_num) hC)

end JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalCoordinates
