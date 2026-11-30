module

public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Native.BlockF2CommonDecay
import all JainFirst.StripEnergyClassFinal

/-!
# Common quantitative C¹ estimates for autonomous moving-frame strips

At every actual transverse chord, the two common chart estimates for the ordinary
holomorphic strip apply to the exact moving-frame map. The rate interval is chosen
at the chord and serves every native strip with that end.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JainFirst.Floer.V4

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} (P : StripData form) (hform : form.IsSymplectic)
  {i₀ : N₀ → M} {i₁ : N₁ → M} {J : SmoothAlmostComplexStructure I M}

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "Ch" => HamiltonianChord P (range i₀) (range i₁)
local notation "c" g => (Subtype.val (g : Ch)) chordStart
local notation "j" => Function.comp (chordFlow P 1 0) i₁
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hform u))

omit [I₀.Boundaryless] [I₁.Boundaryless] [FiniteDimensional ℝ F₀] [FiniteDimensional ℝ F₁]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] [TopologicalSpace N₀] [TopologicalSpace N₁] in
private theorem chordFlowStraightened_both_boundary {input output : Ch} (u : Strip P input output) :
    (∀ s : ℝ, (v u) (s, 0) ∈ range i₀) ∧ (∀ s : ℝ, (v u) (s, 1) ∈ range j) := by
  let w := chordFlowStraightenedStrip hform u
  constructor
  · intro s
    simpa [stripMap, chordParameter] using w.atLower (stripParameter s)
  · intro s
    rw [chordFlowReverse_range P hform]
    simpa [stripMap, chordParameter] using w.atUpper (stripParameter s)

omit [I₀.Boundaryless] [I₁.Boundaryless] [FiniteDimensional ℝ F₀] [FiniteDimensional ℝ F₁]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] [TopologicalSpace N₀] [TopologicalSpace N₁] in
private theorem chordFlowStraightened_metricEnergy_ne_top
    {input output : Ch} (u : Strip P input output)
    (hph : IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J (v u) S) :
    stripMetricEnergy form J (v u) ≠ ⊤ := by
  rw [stripMetricEnergy_eq_lintegral_area hph]
  have h := (chordFlowStraightened_area_integrable hform u).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at h
  apply (lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) h).ne
  exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact le_abs_self _)

/-- A common positive-end chart and one interval of C¹ rates for every actual strip
with the specified input chord and the autonomous pulled structure. -/
theorem exists_chordFlow_commonInputC1 (hcomp : form.Compatible J)
    (hJ : ∀ t x (w : TangentSpace I x),
      chordFlowPulledStructure P hform.isNondegenerate x t w = J.toEndomorphism x w)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hform.isNondegenerate i₀ i₁ (chordFlow P 0)) (input : Ch) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (Module.finrank ℝ F₀)) M
        (BoundaryCoordinates (Module.finrank ℝ F₀)) ∞,
      (c input) ∈ ψ.source ∧ ψ (c input) = 0 ∧
      ∃ γ > 0, ∀ (output : Ch) (u : Strip P input output) (rate : ℝ), 0 < rate → rate < γ →
        ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, (v u) (s, t) ∈ ψ.source ∧
          ‖ψ ((v u) (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ C * Real.exp (-rate * s) := by
  obtain ⟨a, ha⟩ := input.property.1
  obtain ⟨b, hb⟩ := input.property.2.1
  have hab : chordFlow P 0 1 (i₀ a) = i₁ b := by
    rw [ha, hb]
    exact chord_eq_flow P hform.isNondegenerate input chordFinish
  have hcorner : i₀ a = j b := by
    change i₀ a = chordFlow P 1 0 (i₁ b)
    rw [← hab, chordFlow_trans P hform.isNondegenerate, chordFlow_self]
  obtain ⟨ψ, Q, hx, hzero, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
    Native.Slice.Block.exists_common_endC1_chart_generic hform hcomp hnd.1
      (chordFlowReverse_lagrangianEmbedding P hform hnd.2.1 1) hcorner
      (chordFlowReverse_tangent_isCompl P hform hnd a b hab)
  refine ⟨ψ, ha ▸ hx, ha ▸ hzero, γ, hγ, fun output u rate hr hrg ↦ ?_⟩
  have hs : ContMDiffOn Hₛ I 3 (v u) S := by
    rw [← closedStrip_eq_stripProduct]
    exact ((chordFlowStraightenedStrip hform u).smooth).of_le (by simp)
  obtain ⟨hl, hu⟩ := chordFlowStraightened_both_boundary P hform u
  have hlim := chordFlowStraightened_tendsto_end hform u false
  exact hdec (v u) hs (chordFlowStraightened_cr_closed hform u hJ) hl hu
    (by simpa only [Bool.false_eq_true, ite_false, ← ha] using hlim)
    (chordFlowStraightened_area_integrable hform u) rate hr hrg

/-- A common negative-end chart and one interval of C¹ rates for every actual strip
with the specified output chord and the autonomous pulled structure. -/
theorem exists_chordFlow_commonOutputC1 (hcomp : form.Compatible J)
    (hJ : ∀ t x (w : TangentSpace I x),
      chordFlowPulledStructure P hform.isNondegenerate x t w = J.toEndomorphism x w)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hform.isNondegenerate i₀ i₁ (chordFlow P 0)) (output : Ch) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (Module.finrank ℝ F₁)) M
        (BoundaryCoordinates (Module.finrank ℝ F₁)) ∞,
      (c output) ∈ ψ.source ∧ ψ (c output) = 0 ∧
      ∃ γ > 0, ∀ (input : Ch) (u : Strip P input output) (rate : ℝ), 0 < rate → rate < γ →
        ∃ C > 0, ∀ᶠ s : ℝ in atBot, ∀ t ∈ T, (v u) (s, t) ∈ ψ.source ∧
          ‖ψ ((v u) (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ C * Real.exp (rate * s) := by
  obtain ⟨a, ha⟩ := output.property.1
  obtain ⟨b, hb⟩ := output.property.2.1
  have hab : chordFlow P 0 1 (i₀ a) = i₁ b := by
    rw [ha, hb]
    exact chord_eq_flow P hform.isNondegenerate output chordFinish
  have hcorner : i₀ a = j b := by
    change i₀ a = chordFlow P 1 0 (i₁ b)
    rw [← hab, chordFlow_trans P hform.isNondegenerate, chordFlow_self]
  obtain ⟨ψ, Q, hx, hzero, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
    Native.Slice.Block.exists_common_endC1_chart_atBot_generic hform hcomp hnd.1
      (chordFlowReverse_lagrangianEmbedding P hform hnd.2.1 1) hcorner
      (chordFlowReverse_tangent_isCompl P hform hnd a b hab)
  refine ⟨ψ, (hcorner.symm.trans ha) ▸ hx, (hcorner.symm.trans ha) ▸ hzero, γ, hγ,
    fun input u rate hr hrg ↦ ?_⟩
  have hs : ContMDiffOn Hₛ I 3 (v u) S := by
    rw [← closedStrip_eq_stripProduct]
    exact ((chordFlowStraightenedStrip hform u).smooth).of_le (by simp)
  obtain ⟨hl, hu⟩ := chordFlowStraightened_both_boundary P hform u
  have hlim := chordFlowStraightened_tendsto_end hform u true
  have hph := chordFlowStraightened_isPseudoholomorphicOn hform u hJ
  exact hdec (v u) hs hph hl hu
    (by simpa only [ite_true, ← hcorner, ← ha] using hlim)
    (chordFlowStraightened_metricEnergy_ne_top P hform u hph) rate hr hrg

end JainFirst.Floer.V4
