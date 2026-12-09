module

public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Native.BlockF2CommonDecay
public import JainFirst.Native.BlockF2Branes
import all JainFirst.Native.BlockF2Branes
import all JainFirst.Native.BlockFEnds
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization

/-!
# Simultaneous adapted charts normalized at the actual block corners

The chart is normalized to exactly the frame used in the block spectral and
inverse constructions. Its two fixed submodules are the native corner planes.
-/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The normalized chart sends the two actual brane supports to their exact
corner tangent planes. The equalities hold throughout the chart source. -/
theorem exists_normalized_blockCornerChart {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) :
    ∃ (ψ : PartialDiffeomorph vertexModel 𝓘(ℝ, CornerCoordinates)
        (Fin 3 → UnitSphere) CornerCoordinates ∞) (hp : p.val ∈ ψ.source),
      ψ p.val = 0 ∧ partialChartFrame ψ p.val hp = cornerFrame p ∧
      ψ.toOpenPartialHomeomorph.IsImage (vertexTorus t) (lowerCornerPlane p) ∧
      ψ.toOpenPartialHomeomorph.IsImage trine (upperCornerPlane p) := by
  obtain ⟨χ, Q, hx, hzero, hL₀, hL₁, _⟩ := exists_common_inputC1_chart ht0 ht p
  obtain ⟨ψ, hp, L, _, hψ₀, hframe, hplanes⟩ :=
    exists_normalized_partialChart χ hx hzero (cornerFrame p)
  have hlo := hplanes _ (boundaryPlane 3) hL₀
  have hup := hplanes _ Q hL₁
  have hframe' (x : Fin 3 → UnitSphere) (hx : x ∈ ψ.source) (he : x = p.val) :
      (partialChartFrame ψ x hx : CornerCoordinates ≃L[ℝ] CornerCoordinates) =
        cornerFrame p :=
    ContinuousLinearEquiv.ext (funext fun v ↦ DFunLike.congr_fun (calc
      (partialChartFrame ψ x hx).toContinuousLinearMap = mfderiv vertexModel
          𝓘(ℝ, CornerCoordinates) ψ x := partialChartFrame_toContinuousLinearMap ψ x hx
      _ = mfderiv vertexModel 𝓘(ℝ, CornerCoordinates) ψ p.val :=
        congrArg (fun y : Fin 3 → UnitSphere ↦
          (show CornerCoordinates →L[ℝ] CornerCoordinates from
            mfderiv vertexModel 𝓘(ℝ, CornerCoordinates) ψ y)) he
      _ = (cornerFrame p).toContinuousLinearMap := by
        rw [← partialChartFrame_toContinuousLinearMap ψ p.val hp, hframe]) v)
  have hP₀ : (boundaryPlane 3).map L.toLinearMap = lowerCornerPlane p := by
    obtain ⟨a, ha⟩ : p.val ∈ range (lowerParam t) := (range_lowerParam t).symm ▸ p.property.1
    have hpa : lowerParam t a ∈ ψ.source := ha ▸ hp
    have hp₁ : lowerParam t a ∈ trine := ha ▸ p.property.2
    have hlo' : ψ.toOpenPartialHomeomorph.IsImage (range (lowerParam t))
        ((boundaryPlane 3).map L.toLinearMap) := by
      simpa only [range_lowerParam] using hlo
    rw [← adaptedChart_frame_tangent (lowerParam_lagrangian t).isSmoothEmbedding hpa hlo',
      lowerParam_range_eq_tangent ht0 ht a hp₁, hframe' _ hpa ha]
    exact congrArg (fun x ↦ (lowerTangent t x).map (cornerFrame p).toLinearMap) ha
  have hP₁ : Q.map L.toLinearMap = upperCornerPlane p := by
    obtain ⟨a, ha⟩ : p.val ∈ range upperParam := range_upperParam.symm ▸ p.property.2
    have hpa : upperParam a ∈ ψ.source := ha ▸ hp
    have hp₀ : upperParam a ∈ vertexTorus t := ha ▸ p.property.1
    have hup' : ψ.toOpenPartialHomeomorph.IsImage (range upperParam) (Q.map L.toLinearMap) := by
      simpa only [range_upperParam] using hup
    rw [← adaptedChart_frame_tangent upperParam_lagrangian.isSmoothEmbedding hpa hup',
      upperParam_range_eq_tangent ht0 ht a hp₀, hframe' _ hpa ha]
    exact congrArg (fun x ↦ (upperTangent x).map (cornerFrame p).toLinearMap) ha
  exact ⟨ψ, hp, hψ₀, hframe, hP₀ ▸ hlo, hP₁ ▸ hup⟩

/-- At all points of a charted piece of an actual embedded brane, the normalized
frame takes exactly its native tangent predicate to the fixed coordinate plane. -/
theorem adaptedChart_frame_mem_tangentAt {E H M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (B : NativeInterface.V2.BraneData I M) [B.model.Boundaryless]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (P : Submodule ℝ E) (hP : ψ.toOpenPartialHomeomorph.IsImage B.support P)
    {x : M} (hx : x ∈ ψ.source) (hxs : x ∈ B.support) (v : TangentSpace I x) :
    partialChartFrame ψ x hx v ∈ P ↔ B.TangentAt x v := by
  obtain ⟨a, rfl⟩ := hxs
  rw [tangentAt_iff_mem_tangent B hB.isEmbedding.injective a rfl v]
  rw [← adaptedChart_frame_tangent hB hx hP]
  let e := partialChartFrame ψ (B.embedding a) hx
  exact ⟨fun ⟨w, hw, hwv⟩ ↦ e.injective hwv ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

end JainFirst.Native.Slice.Block
