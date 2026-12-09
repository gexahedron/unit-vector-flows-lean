module

public import JainFirst.Floer.V4.PolygonCharts.HalfStripAutonomousTailC1
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowEnergy
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowTails
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-! The C¹ end estimate from the actual polygon, its chord and its two brane sides. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M O F₀ H₀ N₀ F₁ H₁ N₁ : Type}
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
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (hD : D.MatchesEnds) (hform : form.IsSymplectic)
  {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(ChordInterval, M)}
  (u : Polygon (D.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (D.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "W" => BoundaryCoordinates (Module.finrank ℝ F₀)

include hD

/-- Finite energy, the actual chord limit and the original two boundary sides
give the positive-end C¹ estimate. The selected end equation is used only on
its tail, with no data prescribed at an artificial opposite end. -/
theorem exists_polygonEndFlow_positiveC1 (hi : i ≠ 0)
    {i₀ : N₀ → M} {i₁ : N₁ → M} {J : SmoothAlmostComplexStructure I M}
    (hcomp : form.Compatible J)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      B hform.isNondegenerate i₀ i₁ (chordFlow B 0))
    (g : HamiltonianChord B (range i₀) (range i₁)) (hg : ends i = g.val)
    (hLower : ∀ s ≥ (1 : ℝ), u.toFun (e (s, 0)) ∈ range i₀)
    (hUpper : ∀ s ≥ (1 : ℝ), u.toFun (e (s, 1)) ∈ range i₁)
    (hcr : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      mfderivWithin P I v S (s, t) (0, 1) =
        J (v (s, t)) (mfderivWithin P I v S (s, t) (1, 0))) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∃ γ > 0, ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0,
        ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
          v (s, t) ∈ ψ.source ∧
            ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤
              C * Real.exp (-rate * s) := by
  let j := chordFlow B 1 0 ∘ i₁
  obtain ⟨a, ha⟩ := g.property.1
  obtain ⟨b, hb⟩ := g.property.2.1
  have hab : chordFlow B 0 1 (i₀ a) = i₁ b := by
    rw [ha, hb]
    exact chord_eq_flow B hform.isNondegenerate g chordFinish
  have hcorner : i₀ a = j b := by
    change i₀ a = chordFlow B 1 0 (i₁ b)
    rw [← hab, chordFlow_trans B hform.isNondegenerate, chordFlow_self]
  obtain ⟨ψ, _, hx, hzero, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
    Native.Slice.Block.exists_common_halfStripC1_chart_atTop hform hcomp hnd.1
      (chordFlowReverse_lagrangianEmbedding B hform hnd.2.1 1) hcorner
      (chordFlowReverse_tangent_isCompl B hform hnd a b hab)
  have hs : ContMDiffOn P I ∞ v (Ici 1 ×ˢ T) :=
    (contMDiffOn_polygonEndFlow D hform.isNondegenerate X d u i).mono (by
      intro q hq
      exact ⟨by simpa [hi] using (zero_le_one.trans hq.1), hq.2⟩)
  have hl : ∀ s ≥ (1 : ℝ), v (s, 0) ∈ range i₀ := by
    intro s hs
    simpa only [chordFlowRawEnd, Function.comp_apply, chordFlow_self] using hLower s hs
  have hu : ∀ s ≥ (1 : ℝ), v (s, 1) ∈ range j := by
    intro s hs
    obtain ⟨c, hc⟩ := hUpper s hs
    exact ⟨c, congrArg (chordFlow B 1 0) hc⟩
  have hlim : Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 (i₀ a)) := by
    rw [ha]
    simpa [endFilter, hi] using polygonEndFlow_tendsto D hform.isNondegenerate X d u i g hg
  refine ⟨ψ, ha ▸ hx, ha ▸ hzero, γ, hγ, ?_⟩
  exact hdec 1 v hs hcr hl hu hlim
    (integrableOn_polygonEndFlow_positive_closed D hD hform X d u i hi zero_lt_one)

end JainFirst.Floer.V4
