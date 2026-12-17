module

public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphAdaptedChart
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.NativeInterface.V2.Application

/-!
# Exact complementary Lagrangian planes in a normalized stationary chart

The plane identity is the actual differential image of each brane, including
the reverse-flow upper brane. Thus the same planes appearing in the chart
are Lagrangian for the transported symplectic form at its center.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {form : SmoothTwoForm I M} (hω : form.IsNondegenerate)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem partialChartFrame_eq_of_eq
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {x y : M}
    (hx : x ∈ ψ.source) (hy : y ∈ ψ.source) (h : x = y) :
    (partialChartFrame ψ x hx : E ≃L[ℝ] E) = partialChartFrame ψ y hy := by
  subst y
  rfl

/-- A simultaneous chart transports the two actual complementary Lagrangian
tangent spaces to the two linear boundary images at the corner. -/
theorem adaptedChart_complementary_lagrangian_planes
    {i₀ : N₀ → M} {i₁ : N₁ → M}
    (hi₀ : hω.IsLagrangianEmbedding I₀ i₀)
    (hi₁ : hω.IsLagrangianEmbedding I₁ i₁)
    {a : N₀} {b : N₁} (hab : i₀ a = i₁ b)
    (hCompl : IsCompl (mfderiv I₀ I i₀ a).range (mfderiv I₁ I i₁ b).range)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (ha : i₀ a ∈ ψ.source)
    {P₀ P₁ : Submodule ℝ E}
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage (range i₀) P₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (range i₁) P₁) :
    let Ω := (hω.symplecticFormAt (i₀ a)).transport (partialChartFrame ψ (i₀ a) ha).toLinearEquiv
    IsCompl P₀ P₁ ∧ Ω.IsLagrangian P₀ ∧ Ω.IsLagrangian P₁ := by
  let e := partialChartFrame ψ (i₀ a) ha
  have hb : i₁ b ∈ ψ.source := hab ▸ ha
  have hP₀ := adaptedChart_frame_tangent hi₀.isSmoothEmbedding ha h₀
  have hP₁ := adaptedChart_frame_tangent hi₁.isSmoothEmbedding hb h₁
  rw [partialChartFrame_eq_of_eq ψ hb ha hab.symm] at hP₁
  dsimp only
  rw [← hP₀, ← hP₁]
  refine ⟨Submodule.isCompl_map e.toLinearEquiv hCompl, ?_, ?_⟩
  · exact SymplecticForm.IsLagrangian.map_transport
      (SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1 hi₀.isLagrangianMap a)
  · have h := SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1 hi₁.isLagrangianMap b
    have h' : (hω.symplecticFormAt (i₀ a)).IsLagrangian (mfderiv I₁ I i₁ b).range := by
      exact hab.symm ▸ h
    exact SymplecticForm.IsLagrangian.map_transport h'

end JainFirst.Floer.V4
