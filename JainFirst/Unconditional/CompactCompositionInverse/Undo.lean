module

public import JainFirst.Unconditional.CompactCompositionInverse.Planes
public import JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFlowComparison
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition

/-! The actual fibre derivative after undoing the Hamiltonian flow, including on both boundaries. -/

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

def coordinates (q : Point × E) : E :=
  (S.undoHamiltonian P hω).coordinateTube N.chart q

def toModel (z : Point) : Endo := chartFibreFDeriv (N.coordinates hω S) z 0

def fromModel (z : Point) : Endo := (N.toModel hω S z).inverse

theorem closed_derivative (T : SpatialStripTube I (M := M) δ Q)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {z : Point} (hz : z ∈ Floer.closedStrip) {x : E} (hx : x ∈ ball 0 T.radius)
    (hy : T.tube (z, x) ∈ ψ.source) :
    chartFibreFDeriv (T.coordinateTube ψ) z x =
      (T.coordinateTubeFibreEquiv ψ z x hx hy).toContinuousLinearMap := by
  let f := fun q : E ↦ T.tube (z, q)
  have hc : ContMDiffOn 𝓘(ℝ,E) I ∞ f (ball 0 T.radius) :=
    T.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun q hq ↦ ⟨hz,hq⟩)
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f x :=
    (hc.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hψ := ψ.mdifferentiableAt (by simp) hy
  have hd : (T.tube_frame z x hx).symm.toContinuousLinearMap = mfderiv 𝓘(ℝ, E) I f x :=
    ContinuousLinearMap.ext (T.tube_frame_symm z x hx)
  have hread : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ ∘ f) x = fderiv ℝ (ψ ∘ f) x := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have h := hread.symm.trans (mfderiv_comp x hψ hf)
  erw [← partialChartFrame_toContinuousLinearMap ψ (T.tube (z, x)) hy, ← hd] at h
  exact h


theorem undone {z : Point} (hz : z ∈ Floer.closedStrip) (x : E) :
    N.coordinates hω S (z,x) = N.chart (chordFlow P z.2 0 (S.tube (z,x))) := by
  exact congrArg N.chart (S.undoHamiltonian_tube P hω hz x)

theorem frame {z : Point} (hz : z ∈ Floer.closedStrip)
    {x : E} (hx : x ∈ ball 0 S.radius)
    (hy : chordFlow P z.2 0 (S.tube (z,x)) ∈ N.chart.source) :
    let y := chordFlow P z.2 0 (S.tube (z,x))
    let J := partialChartFrame N.chart y hy
    let T := chordFlowTangentTransport P hω y z.2
    chartFibreFDeriv (N.coordinates hω S) z x =
      ((S.tube_frame z x hx).symm.trans (T.symm.trans J)).toContinuousLinearMap := by
  let U := S.undoHamiltonian P hω
  have he : U.tube (z,x) = chordFlow P z.2 0 (S.tube (z,x)) :=
    S.undoHamiltonian_tube P hω hz x
  have ht : (chordParameter z.2 : ℝ) = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hsrc : U.tube (z,x) ∈ N.chart.source := he.symm ▸ hy
  let F (y : M) (t : ℝ) (hy : y ∈ N.chart.source) : E ≃L[ℝ] E :=
    (S.tube_frame z x hx).symm.trans
      ((chordFlowTangentTransport P hω y t).symm.trans (partialChartFrame N.chart y hy))
  have h := closed_derivative U N.chart hz (x := x) hx hsrc
  refine h.trans ?_
  change (F (U.tube (z,x)) (chordParameter z.2 : ℝ) hsrc).toContinuousLinearMap =
    (F (chordFlow P z.2 0 (S.tube (z,x))) z.2 hy).toContinuousLinearMap
  congr 2

theorem invertible {z : Point} (hz : z ∈ Floer.closedStrip)
    (hy : chordFlow P z.2 0 (S.tube (z,0)) ∈ N.chart.source) :
    (N.toModel hω S z).IsInvertible := by
  unfold toModel
  rw [N.frame hω S hz (mem_ball_self S.radius_pos) hy]
  exact ⟨_,rfl⟩

end MiddleChart

end JainFirst.Unconditional.CompactCompositionInverse
