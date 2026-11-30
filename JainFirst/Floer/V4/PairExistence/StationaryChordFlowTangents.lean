module

public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
public import JainFirst.Floer.V4.PairExistence.StationaryBlockAdaptedChart
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.Strip

/-!
# Genuine boundary tangent planes of the Hamiltonian-flow tube

At time zero the chart differentiates along the original lower brane. At
time one its frame differentiates through the actual reverse time map; the
fixed upper plane is the exact derivative image of the true upper brane.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hσ : form.IsSymplectic) (B : BraneData I M) [B.model.Boundaryless]
  (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (Q : Submodule ℝ E)

/-- The lower boundary of the Hamiltonian tube uses the exact native lower tangent. -/
theorem chordFlowChartTubeFrame_lower_mem_tangentAt
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (hImage : ψ.toOpenPartialHomeomorph.IsImage B.support Q)
    {q : E} (hq : q ∈ ψ.target) (hqQ : q ∈ Q)
    (v : TangentSpace I (chordFlowChartTube P ψ (0, q))) :
    chordFlowChartTubeFrame P hσ.isNondegenerate ψ 0 q hq v ∈ Q ↔
      B.TangentAt (chordFlowChartTube P ψ (0, q)) v := by
  let y := ψ.symm q
  let e := chordFlowTangentTransport P hσ.isNondegenerate y 0
  have hId : chordFlow P 0 0 = id := funext (chordFlow_self P 0)
  have he (w : TangentSpace I y) : (e w : E) = w := by
    change chordFlowTangentTransport P hσ.isNondegenerate y 0 w = _
    rw [chordFlowTangentTransport_apply, hId, mfderiv_id]
    rfl
  have hinv : (e.symm v : E) = v := (he (e.symm v)).symm.trans (e.apply_symm_apply v)
  have hy : chordFlowChartTube P ψ (0, q) = y := chordFlow_self P 0 y
  have hL : y ∈ B.support := (hImage.symm_apply_mem_iff hq).2 hqQ
  have hP := Native.Slice.Block.adaptedChart_frame_mem_tangentAt B hB ψ Q hImage
    (ψ.toPartialEquiv.map_target hq) hL (show E from v)
  change (partialChartFrame ψ y (ψ.toPartialEquiv.map_target hq)) (e.symm v) ∈ Q ↔ _
  exact (congrArg (fun w : E ↦ (partialChartFrame ψ y (ψ.toPartialEquiv.map_target hq)) w ∈ Q)
    hinv).to_iff.trans (hP.trans (congrArg (fun z : M ↦ B.TangentAt z (show E from v))
      hy.symm).to_iff)

/-- The top boundary frame sends the true upper tangent to the plane in the
simultaneous chart of the reverse-flow image of the upper brane. -/
theorem chordFlowChartTubeFrame_upper_mem_tangentAt [I.Boundaryless]
    (hB : hσ.isNondegenerate.IsLagrangianEmbedding B.model B.embedding)
    (hImage : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' B.support) Q)
    {q : E} (hq : q ∈ ψ.target) (hqQ : q ∈ Q)
    (v : TangentSpace I (chordFlowChartTube P ψ (1, q))) :
    chordFlowChartTubeFrame P hσ.isNondegenerate ψ 1 q hq v ∈ Q ↔
      B.TangentAt (chordFlowChartTube P ψ (1, q)) v := by
  let y := ψ.symm q
  let z := chordFlowChartTube P ψ (1, q)
  let j := chordFlow P 1 0 ∘ B.embedding
  have hR : range j = chordFlow P 0 1 ⁻¹' B.support :=
    chordFlowReverse_range P hσ B.embedding
  have hj := chordFlowReverse_lagrangianEmbedding P hσ hB 1
  have hy := ψ.toPartialEquiv.map_target hq
  have hL : y ∈ range j := hR.symm ▸ (hImage.symm_apply_mem_iff hq).2 hqQ
  obtain ⟨b, hb⟩ := hL
  have hb' : B.embedding b = z := by
    change B.embedding b = chordFlow P 0 1 y
    rw [← hb]
    change B.embedding b = chordFlow P 0 1 (chordFlow P 1 0 (B.embedding b))
    rw [chordFlow_trans P hσ.isNondegenerate, chordFlow_self]
  let e := chordFlowTangentTransport P hσ.isNondegenerate y 1
  let f := partialChartFrame ψ y hy
  have hImage' : ψ.toOpenPartialHomeomorph.IsImage (range j) Q := hR.symm ▸ hImage
  have hyj : j b ∈ ψ.source := hb ▸ hy
  have hRange := adaptedChart_frame_tangent hj.isSmoothEmbedding hyj hImage'
  have hF : (partialChartFrame ψ (j b) hyj : E ≃L[ℝ] E) = f := by
    apply ContinuousLinearEquiv.ext
    funext w
    have hf₀ := DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ (j b) hyj) w
    have hf₁ := DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ y hy) w
    exact hf₀.trans ((congrArg (fun x ↦ (mfderiv I 𝓘(ℝ, E) ψ x w : E)) hb).trans hf₁.symm)
  have hflow : ContMDiff I I ∞ (chordFlow P 1 0) :=
    (chordFlow_contMDiff P hσ.isNondegenerate).comp
      ((contMDiff_const (c := (1, 0))).prodMk contMDiff_id)
  have hd := mfderiv_comp b ((hflow (B.embedding b)).mdifferentiableAt (by simp))
    ((hB.isImmersion.contMDiff b).mdifferentiableAt (by simp))
  have hrev : ((mfderiv I I (chordFlow P 1 0) (B.embedding b)).toLinearMap : E →ₗ[ℝ] E) =
      e.symm.toLinearMap := by
    apply LinearMap.ext
    intro w
    exact (congrArg (fun x ↦ (mfderiv I I (chordFlow P 1 0) x w : E)) hb').trans
      (chordFlowTangentTransport_symm_apply P hσ.isNondegenerate y 1 w).symm
  change (mfderiv B.model I j b).range.map (partialChartFrame ψ (j b) hyj).toLinearMap =
    Q at hRange
  rw [hd, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hrev, hF,
    ← Submodule.map_comp] at hRange
  change (B.tangent b).map (e.symm.trans f).toLinearMap = Q at hRange
  rw [tangentAt_iff_mem_tangent B hB.isEmbedding.injective b hb' v]
  change (e.symm.trans f) v ∈ Q ↔ v ∈ B.tangent b
  rw [← hRange]
  exact ⟨fun ⟨w, hw, hwv⟩ ↦ (e.symm.trans f).injective hwv ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

end JainFirst.Floer.V4
