module

public import JainFirst.Unconditional.MovingCompositionInverse.Frame
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Identify both coefficients in the moving chart wherever the translated family has its exact middle datum. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

open JainFirst.Unconditional.CompactCompositionInverse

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
  [BoundarylessManifold I M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


namespace NeckChart

variable {g : HamiltonianChord P L₀ L₁} (N : NeckChart P g)

variable {Q : Bool → ℝ → Submodule ℝ E} (S : SpatialStripTube I (M := M) δ Q)

open JainFirst.Native.Slice.Block

theorem principal {z : Point} (hz : z ∈ Floer.closedStrip)
    (hy : S.tube (z,0) ∈ N.chart.source)
    (D : ContinuationData form)
    (hJ : ∀ y, D.complexStructure.tangentEndomorphism (z,y) =
      P.complexStructure.tangentEndomorphism (z.2,y))
    (v : E) :
    S.continuationPrincipalInFrame D z 0 v = N.fromModel S z
      (N.field (z.2,N.coordinates S (z,0)) (N.toModel S z v)) := by
  let y := S.tube (z,0)
  let F : E ≃L[ℝ] E := S.tube_frame z 0 (mem_ball_self S.radius_pos)
  let A (q : M) : Endo := P.complexStructure.tangentEndomorphism (z.2,q)
  apply (N.invertible S hz hy).injective
  rw [fromModel,(N.invertible S hz hy).self_apply_inverse]
  have hg (u : E) : N.toModel S z u = partialChartFrame N.chart y hy (F.symm u) := by
    rw [N.frame S hz hy]
    rfl
  rw [hg,hg]
  change _ = N.field (z.2,N.chart y) _
  rw [N.field_eq _ _ hy]
  have ha : S.continuationPrincipalInFrame D z 0 v = F (A (S.tube (z,0)) (F.symm v)) := by
    simp only [SpatialStripTube.continuationPrincipalInFrame,dite_eq_left (mem_ball_self S.radius_pos),hJ]
    rfl
  rw [ha,F.symm_apply_apply]
  rfl

theorem potential {z : Point} (hz : z ∈ Floer.openStrip)
    (hy : S.tube (z,0) ∈ N.chart.source)
    (D : ContinuationData form)
    (hJ : ∀ y, D.complexStructure.tangentEndomorphism (z,y) =
      P.complexStructure.tangentEndomorphism (z.2,y))
    (hH : ∀ y, D.hamiltonian (z,y) = 0) :
    let Φ := N.coordinates S
    fderiv ℝ (S.continuationZerothResidualInFrame D z) 0 =
      fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse
        (spatialChartCRResidual Φ (fun v ↦ N.field (z.2,v)) (1,0) (0,1) z x)) 0 := by
  let K := P.complexStructure.freezeSmooth z.2
  have hs : ContinuousAt (fun x : E ↦ S.tube (z,x)) 0 :=
    (S.tube_contMDiffAt_of_interior hz (mem_ball_self S.radius_pos)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  dsimp only
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hs.eventually (N.chart.open_source.mem_nhds hy),
    ball_mem_nhds (0 : E) S.radius_pos] with x hx hx'
  have hX (p : M) : form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z,y)) p = 0 := by
    rw [show (fun y ↦ D.hamiltonian (z,y)) = fun _ ↦ (0 : ℝ) from funext hH,
      SmoothTwoForm.hamiltonianVectorField_const]
    rfl
  refine Eq.trans ?_ (S.geometricResidualInFrame_eq_coordinateTube N.chart K hz hx' hx)
  simp only [SpatialStripTube.continuationZerothResidualInFrame,SpatialStripTube.geometricResidualInFrame,
    dite_eq_left hx',hJ,hX,sub_zero,K,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  rfl

end NeckChart

end JainFirst.Unconditional.MovingCompositionInverse
