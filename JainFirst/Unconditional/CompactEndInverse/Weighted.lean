module
public import JainFirst.Unconditional.CompactEndInverse.TranslationJet

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSection
public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import JainFirst.Analysis.SpatialChartTranslationKernel
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Analysis.SpatialChartHamiltonianDifferential

/-! The completed physical kernel contains the original longitudinal field for an autonomous Hamiltonian. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative spatialAmbientStructure_apply_inclusion
  contDiffOn_spatialAmbientStructure)
open JainFirst.Analysis
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}


open JainFirst.Unconditional.ContinuationActualIndexAttachment

theorem compact_weighted_translation [I.Boundaryless]
    (u : Strip A input output) (hn : u.Nonstationary)
    (X : ℝ × W → W)
    (hX : ∀ t x, X (t,i x) = mfderiv I 𝓘(ℝ,W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x))
    (hXs : ∀ t x, ContDiffAt ℝ 1 X (t,i x))
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    (h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E} (S : SpatialStripTube I (M := M) δ planes)
    (hMap : S.map 0 = u.map)
    (hFrame : ∀ w a (h0 : (0 : E) ∈ ball 0 S.radius),
      ((S.tube_frame w 0 h0).symm a : E) = (F.frame (stripParameter w.1, chordParameter w.2) a : E))
    (hp : planes = cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4)
    (hL : IsPhysicalState S (ContinuationData.ofStripData A) L)
    {rate R B : ℝ} (hRate : δ < rate)
    (hDec : ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
      ‖(cobordismFixedBoundary_longitudinalField u.map F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) Floer.closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) Floer.closedStrip z dt)‖ ≤
        B * Real.exp (-(rate * |z.1|))) :
    ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
      (orbit.val : Point → E × E × E) =ᵐ[volume.restrict Floer.openStrip]
        stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
          (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)) ∧ orbit ≠ 0 ∧ slice orbit = 1 ∧
        L orbit = 0 := by
  subst planes
  let ξ := cobordismFixedBoundary_longitudinalField u.map F.frame
  let w (z : Point) := (F.frame (stripParameter z.1, chordParameter z.2)).symm
    (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)
  obtain ⟨orbit, slice, hRaw, hnonzero, hSlice⟩ := exists_cobordismFixedBoundary_weightedTranslation_of_decay
    i j₀ j₁ u hn h₀ h₁ F hRate hDec
  refine ⟨orbit, slice, hRaw, hnonzero, hSlice, ?_⟩
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hRawξ : (orbit.val : Point → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ := by
    filter_upwards [hRaw, ae_restrict_mem hopen.measurableSet] with z hz hs
    have he : w =ᶠ[𝓝 z] ξ := by
      filter_upwards [hopen.mem_nhds hs] with q hq
      exact (cobordismFixedBoundary_longitudinalField_eq_open u.map F.frame hq).symm
    rw [hz]
    change stripJet δ w z = stripJet δ ξ z
    rw [stripJet, stripJet, he.self_of_nhds, he.fderivWithin_eq_of_nhds]
  apply Lp.ext
  filter_upwards [hL orbit,hRawξ,ae_restrict_mem hopen.measurableSet,
    Lp.coeFn_zero E 4 (volume.restrict Floer.openStrip)] with z hz hj hs hzero
  rw [hz,hj,hzero]
  have hK := compact_translation_jet i u X hX hXs F S hMap hFrame hs
  let ρ := Real.exp (δ * |z.1|)
  let D := ContinuationData.ofStripData A
  change ρ • fderivWithin ℝ ξ Floer.closedStrip z ds +
    S.continuationPrincipalInFrame D z 0 (ρ • fderivWithin ℝ ξ Floer.closedStrip z dt) +
    fderiv ℝ (S.continuationZerothResidualInFrame D z) 0 (ρ • ξ z) = 0
  rw [map_smul,map_smul,← smul_add,← smul_add]
  exact (congrArg (fun y : E ↦ ρ • y) hK).trans (smul_zero _)

end JainFirst.Pairwise
