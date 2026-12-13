module

public import JainFirst.Unconditional.CompactCompositionInverse.Undo
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.ChordFlowFamily
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Read the actual principal part and the unperturbed lower order coefficient in the same middle chart. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


namespace MiddleChart

variable {g : HamiltonianChord P L₀ L₁} (N : MiddleChart P g)

variable {Q : Bool → ℝ → Submodule ℝ E} (hω : form.IsNondegenerate)
    (S : SpatialStripTube I (M := M) δ Q)

open JainFirst.Native.Slice.Block

theorem principal {z : Point} (hz : z ∈ Floer.closedStrip)
    (hy : chordFlow P z.2 0 (S.tube (z,0)) ∈ N.chart.source)
    (D : ContinuationData form)
    (hJ : ∀ y, D.complexStructure.tangentEndomorphism (z,y) =
      P.complexStructure.tangentEndomorphism (z.2,y))
    (v : E) :
    S.continuationPrincipalInFrame D z 0 v = N.fromModel hω S z
      (N.field hω (z.2,N.coordinates hω S (z,0)) (N.toModel hω S z v)) := by
  let y := chordFlow P z.2 0 (S.tube (z,0))
  let T : E ≃L[ℝ] E := chordFlowTangentTransport P hω y z.2
  let F : E ≃L[ℝ] E := S.tube_frame z 0 (mem_ball_self S.radius_pos)
  let A (q : M) : Endo := P.complexStructure.tangentEndomorphism (z.2,q)
  have he : chordFlow P 0 z.2 y = S.tube (z,0) := by
    unfold y
    rw [chordFlow_trans P hω,chordFlow_self]
  apply (N.invertible hω S hz hy).injective
  rw [fromModel,(N.invertible hω S hz hy).self_apply_inverse]
  have hg (u : E) : N.toModel hω S z u = partialChartFrame N.chart y hy (T.symm (F.symm u)) := by
    unfold toModel
    rw [N.frame hω S hz (mem_ball_self S.radius_pos) hy]
    rfl
  rw [hg,hg,N.undone hω S hz,N.field_eq hω _ _ hy]
  have ha : S.continuationPrincipalInFrame D z 0 v = F (A (S.tube (z,0)) (F.symm v)) := by
    simp only [SpatialStripTube.continuationPrincipalInFrame,dite_eq_left (mem_ball_self S.radius_pos),hJ]
    rfl
  rw [ha,F.symm_apply_apply]
  have h : (chordFlowPulledStructure P hω y z.2 (T.symm (F.symm v)) : E) =
      T.symm (A (S.tube (z,0)) (F.symm v)) := by
    change T.symm (A (chordFlow P 0 z.2 y) (T (T.symm (F.symm v)))) = _
    rw [he,T.apply_symm_apply]
  exact congrArg (partialChartFrame N.chart y hy) h.symm

theorem potential {z : Point} (hz : z ∈ Floer.openStrip)
    (hy : chordFlow P z.2 0 (S.tube (z,0)) ∈ N.chart.source)
    (D : ContinuationData form)
    (hJ : ∀ y, D.complexStructure.tangentEndomorphism (z,y) =
      P.complexStructure.tangentEndomorphism (z.2,y))
    (hH : ∀ y, D.hamiltonian (z,y) = P.hamiltonian (z.2,y)) :
    let Φ := N.coordinates hω S
    fderiv ℝ (S.continuationZerothResidualInFrame D z) 0 =
      fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse
        (spatialChartCRResidual Φ (fun v ↦ N.field hω (z.2,v)) (1,0) (0,1) z x)) 0 := by
  let U := S.undoHamiltonian P hω
  let K := (chordFlowPulledFamily P hω).freezeSmooth z.2
  have hu : U.tube (z,0) ∈ N.chart.source := by
    unfold U
    rwa [S.undoHamiltonian_tube P hω (Ioo_subset_Icc_self hz)]
  have hs : ContinuousAt (fun x : E ↦ U.tube (z,x)) 0 :=
    (U.tube_contMDiffAt_of_interior hz (mem_ball_self U.radius_pos)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  dsimp only
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hs.eventually (N.chart.open_source.mem_nhds hu),
    ball_mem_nhds (0 : E) S.radius_pos] with x hx hx'
  have he : S.continuationZerothResidualInFrame D z x = S.pairZerothResidualInFrame P z x := by
    simp only [SpatialStripTube.continuationZerothResidualInFrame,SpatialStripTube.pairZerothResidualInFrame,
      dite_eq_left hx',hJ,hH]
  rw [he]
  refine (S.pairZerothResidualInFrame_eq_of_forward_flow U P hω K hz hx' hx'
    (S.forward_undoHamiltonian_tube_eventually P hω hz x) ?_).trans ?_
  · intro v
    unfold K
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact (chordFlowPulledFamily_apply P hω z.2 _ v).symm
  · exact U.geometricResidualInFrame_eq_coordinateTube N.chart K hz hx' hx

end MiddleChart

end JainFirst.Unconditional.CompactCompositionInverse
