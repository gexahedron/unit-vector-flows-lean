module
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.StripDomain
public import JainFirst.Unconditional.CompactEndInverse.Point
public import JainFirst.Unconditional.CompactEndInverse.Embedded
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateJet
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Analysis.SpatialChartTranslationKernel
public import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import all JainFirst.Floer.StripCore
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Analysis.SpatialChartHamiltonianDifferential

/-! The genuine physical jet at the centre kills the longitudinal field. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open JainFirst.Unconditional.RelativeIdentityRegularity

open Floer
open Floer.V4 (spatialAmbientStructure contDiffOn_spatialAmbientStructure
  spatialAmbientStructure_apply_inclusion)
open JainFirst.Analysis
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}


open JainFirst.Unconditional.ContinuationActualIndexAttachment

theorem compact_translation_jet
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (u : Strip A input output)
    (X : ℝ × W → W)
    (hX : ∀ t x, X (t,i x) = mfderiv I 𝓘(ℝ,W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x))
    (hXs : ∀ t x, ContDiffAt ℝ 1 X (t,i x))
    (F : CobordismFixedBoundaryAmbientFrame i u.map) {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ E} (S : SpatialStripTube I (M := M) δ planes)
    (hMap : S.map 0 = u.map)
    (hFrame : ∀ w a (h0 : (0 : E) ∈ ball 0 S.radius),
      ((S.tube_frame w 0 h0).symm a : E) = (F.frame (stripParameter w.1, chordParameter w.2) a : E))
    {z : Point} (hz : z ∈ Floer.openStrip) :
    let ξ := cobordismFixedBoundary_longitudinalField u.map F.frame
    physicalStateJet S (ContinuationData.ofStripData A) z
      (ξ z, fderivWithin ℝ ξ Floer.closedStrip z ds, fderivWithin ℝ ξ Floer.closedStrip z dt) = 0 := by
  intro ξ
  obtain ⟨U,r,hU,hRange,hr,hLeft,R,_,hInv,h⟩ :=
    compact_local_translation i u X hX hXs F S hMap hFrame hz
  let Φ : Point × E → W := i ∘ S.tube
  let J := spatialAmbientStructure i r A.complexStructure
  have hp := (compact_point_coefficients i A X hX S hz hU hRange hr hLeft
    (mem_ball_self S.radius_pos) (R (z,0)) hInv.self_of_nhds).1
  have hn : Floer.closedStrip ∈ 𝓝 z := JainFirst.Native.Slice.Block.stripClosed_mem_nhds hz
  have he : S.continuationZerothResidualInFrame (ContinuationData.ofStripData A) z =ᶠ[𝓝 0]
      (fun q ↦ R (z,q) (spatialChartPerturbedCRResidual Φ (fun y w ↦ J (y.2,w))
        (fun y w ↦ X (y.2,w)) ds dt z q)) := by
    have ht : Tendsto (fun q : E ↦ (z,q)) (𝓝 0) (𝓝 (z,(0:E))) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hInv,ball_mem_nhds (0:E) S.radius_pos] with q hq hq'
    rw [identity_zeroth]
    exact (compact_point_coefficients i A X hX S hz hU hRange hr hLeft hq' _ hq).2
  change fderivWithin ℝ ξ Floer.closedStrip z ds +
    S.continuationPrincipalInFrame (ContinuationData.ofStripData A) z 0
      (fderivWithin ℝ ξ Floer.closedStrip z dt) +
    fderiv ℝ (S.continuationZerothResidualInFrame (ContinuationData.ofStripData A) z) 0 (ξ z) = 0
  rw [identity_principal,hp,he.fderiv_eq,fderivWithin_of_mem_nhds hn]
  exact h

end JainFirst.Pairwise
