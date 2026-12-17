module

public import JainFirst.Pairwise.TrineHeightCriticalChartData
public import JainFirst.Pairwise.TrineHeightCriticalChartEnergy
public import JainFirst.Pairwise.TrineHeightCriticalChartTransport
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Metric neck control in the actual adapted boundary chart

The equation and area are those of the original time-dependent target
structure. The image estimate uses the manifold metric through an isometric
smooth embedding. Its only localization hypothesis is confinement to the
constructed coordinate ball; first-exit control removes that hypothesis
when the surrounding physical shell bounds are available.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Real Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "V" => BoundaryCoordinates (finrank ℝ F)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [TopologicalSpace N] in
/-- The actual area controls metric oscillation on every closed middle
half-annulus contained in the adapted coordinate ball. -/
theorem ActualBoundaryNeckChart.exists_area_metric_smallImage
    {D : StripData form} {upper : Bool} {i : N → M} {p : N}
    (X : ActualBoundaryNeckChart (F := F) D upper i p)
    {e : M → W} (he : Isometry e) (he' : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃u : ℂ → M⦄ ⦃O : Set ℂ⦄ ⦃a b : ℝ⦄,
      0 < a → 0 < b → b ≤ X.radius → IsOpen O →
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b} ⊆ O →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ O) →
      MapsTo u (boundaryHalfPlane ∩ O) X.chart.source →
      (∀ z ∈ boundaryHalfPlane ∩ O,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
          (D.complexStructure.freezeSmooth (if upper then 1 - z.im else z.im)) (u z)
            (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) →
      (∀ z ∈ O, z.im = 0 → u z ∈ range i) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b},
        X.chart (u z) ∈ closedBall (0 : V) X.radius) →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
        {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b} →
      b ^ 2 + (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b},
        boundaryAreaDensity form u boundaryHalfPlane z) < δ →
      ∀ w₁ ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * a ≤ ‖z - 0‖ ∧ 3 * ‖z - 0‖ ≤ 2 * b},
      ∀ w₂ ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * a ≤ ‖z - 0‖ ∧ 3 * ‖z - 0‖ ≤ 2 * b},
        dist (u w₁) (u w₂) ≤ C * √(b ^ 2 + ∫ z in
          {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b},
            boundaryAreaDensity form u boundaryHalfPlane z) := by
  let ψ := X.chart
  let A := actualBoundaryChartCoefficient D upper ψ
  let K := closedBall (0 : V) X.radius
  have hK : IsCompact K := isCompact_closedBall _ _
  have hs := contDiffOn_actualBoundaryChartCoefficient D upper ψ
  obtain ⟨δ, hδ, C, hC, hneck⟩ :=
    exists_sourceDependent_halfAnnulus_area_smallImage (J := A)
      (D := closedBall (0 : ℂ) X.radius) (K := K) (L := boundaryPlane (finrank ℝ F))
      (isOpen_univ.prod ψ.open_target) (hs.of_le (by simp))
      (isCompact_closedBall _ _) hK (fun q hq ↦ ⟨mem_univ _, X.ball_target hq.2⟩)
      (fun q hq v ↦ chordEndChartStructure_apply_apply D.complexStructure ψ _
        (X.ball_target hq.2) v)
      (fun q hq hz hL v hv w hw ↦ by
        change ⟪v, actualBoundaryChartCoefficient D upper X.chart q w⟫_ℝ = 0
        rw [X.standard_boundary q hq hz hL]
        exact inner_boundaryStandardComplex hv hw)
      (Ω := X.flat_form) (c := 1 / 2) (M := X.bound) (c₀ := X.coercivity)
      (by norm_num) (by norm_num) X.one_le_bound X.coercivity_pos
      X.flat_tame X.coefficient_bound X.flat_isotropic
  have hr : ContDiffOn ℝ ∞ (e ∘ ψ.symm) ψ.target :=
    contMDiffOn_iff_contDiffOn.1 (he'.comp_contMDiffOn ψ.symm.contMDiffOn)
  have hLoc : LocallyLipschitzOn K (e ∘ ψ.symm) := by
    intro x hx
    obtain ⟨L, T, hT, hL⟩ :=
      ((hr.contDiffAt (ψ.open_target.mem_nhds (X.ball_target hx))).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨L, T, mem_nhdsWithin_of_mem_nhds hT, hL⟩
  obtain ⟨L, hL⟩ := hLoc.exists_lipschitzOnWith_of_compact hK
  refine ⟨δ, hδ, ((L : ℝ) + 1) * C, mul_pos (by positivity) hC, ?_⟩
  intro u O a b ha hb hbρ hO hSO hu huψ hCR huL huK hi hE w₁ hw₁ w₂ hw₂
  obtain ⟨hsm, ht⟩ := sourceDependent_lagrangianBoundaryChart_halfPlane_transport
    form (fun z ↦ D.complexStructure.freezeSmooth (if upper then 1 - z.im else z.im))
    ψ hO hu huψ hCR
  have hS (z : ℂ) (hz : 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b) :
      z ∈ boundaryHalfPlane ∩ O := ⟨hz.1, hSO hz⟩
  have hChartCR (z : ℂ) (hz : 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b) :
      fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z Complex.I =
        A (z, ψ (u z)) (fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z 1) := by
    dsimp only [A]
    rw [actualBoundaryChartCoefficient_eq_frozen]
    exact (ht z (hS z hz)).1
  have hCoerce (z : ℂ) (hz : 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b) :
      X.coercivity * ‖fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z 1‖ ^ 2 ≤
        boundaryAreaDensity form u boundaryHalfPlane z := by
    rw [(ht z (hS z hz)).2, hChartCR z hz]
    exact X.actual_coercive (z, ψ (u z))
      ⟨by simpa only [mem_closedBall, dist_eq_norm] using hz.2.2.trans hbρ, huK z hz⟩ hz.1 _
  have h := hneck (u := ψ ∘ u) (e := boundaryAreaDensity form u boundaryHalfPlane)
    ha hb rfl hO hSO hsm hChartCR
    (fun z hz him ↦ (X.labelled (huψ ⟨him.ge, hz⟩)).2 (huL z hz him))
    (fun z hz ↦ ⟨by simpa only [mem_closedBall, dist_eq_norm] using hz.2.2.trans hbρ, huK z hz⟩)
    hCoerce hi hE w₁ hw₁ w₂ hw₂
  have hmid (z : ℂ) (hz : 0 ≤ z.im ∧ 2 * a ≤ ‖z - 0‖ ∧ 3 * ‖z - 0‖ ≤ 2 * b) :
      0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b :=
    ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hwK₁ := huK w₁ (hmid w₁ hw₁)
  have hwK₂ := huK w₂ (hmid w₂ hw₂)
  have hLip := hL.dist_le_mul (ψ (u w₁)) hwK₁ (ψ (u w₂)) hwK₂
  simp only [Function.comp_apply, he.dist_eq, dist_eq_norm] at hLip
  rw [PartialDiffeomorph.symm_toPartialEquiv,
    ψ.toPartialEquiv.left_inv (huψ (hS w₁ (hmid w₁ hw₁))),
    ψ.toPartialEquiv.left_inv (huψ (hS w₂ (hmid w₂ hw₂)))] at hLip
  refine hLip.trans ?_
  calc
    (L : ℝ) * ‖ψ (u w₁) - ψ (u w₂)‖ ≤ ((L : ℝ) + 1) * ‖ψ (u w₁) - ψ (u w₂)‖ := by
      gcongr; linarith
    _ ≤ ((L : ℝ) + 1) * (C * √(b ^ 2 + ∫ z in
        {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b},
          boundaryAreaDensity form u boundaryHalfPlane z)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end JainFirst.StripCompactness
