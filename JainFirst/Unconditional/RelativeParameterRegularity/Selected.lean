module

public import JainFirst.Unconditional.RelativeParameterRegularity.Residual
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Carriers
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingLocalZeros
public import JainFirst.Unconditional.RelativeHomotopyChartCover.Weighted
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-!
# One parameter for the selected moving homotopies

Take the intersection over the finite carrier of stages, both directions
and both full chords. The families and their original parameters stay
fixed. The chosen pair lies in the prescribed open ball.
-/

@[expose] public noncomputable section

open Filter TopologicalSpace Function Topology Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise JainFirst.Unconditional.RelativeHomotopyChartCover
open JainFirst.Pairwise.NativeRelativeContinuationUniversal
open JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq D]
  {G : Graph V D} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : D}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart D → Vec3} {U : Set (Dart D → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart D)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "RD" => RemainingDart edge
local notation "Pt" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Fibre₀" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart D))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart D))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (pstar : Λ) (bstar : Finset D → Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Stage" => {s : Finset D // edge ∉ s}
local notation "Datum" s:max =>
  retainedData hQ W pstar (Subtype.val s) (bstar (Subtype.val s))
local notation "Ends" s:max d:max => HamiltonianChord (Datum s)
  (NativeCylindricalSelectedComparison.movingLowerTrack
    G edge hRef Up hUp WB a d chordStart)
  (BraneData.support (upperBrane edge hR (Subtype.val s)))
local notation "Tag" => (Σ s : Stage, Σ d : Bool, Ends s d × Ends s d)

variable
  (K : ∀ s : {s : Finset D // edge ∉ s}, ∀ d : Bool,
    Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart D))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
      (NativeCylindricalAdmissible.bufferedWindow W) (Subtype.val s) a
      (retainedData hQ W pstar (Subtype.val s) (bstar (Subtype.val s))) d)
  (β : {s : Finset D // edge ∉ s} → Bool → Λ)


variable {δ : ℝ} (S : RetainedSelectionWindows hQ W pstar δ)
  (hStage : ∀ s : {s : Finset D // edge ∉ s},
    SelectedStageParameterRegular hQ W S (Subtype.val s) (bstar (Subtype.val s)))
  (hδ : 0 < δ)
  (outgoing : ∀ s : {s : Finset D // edge ∉ s},
    EdgeMemberSpectralRateWeight hQ W (Subtype.val s)
      (contDiff_cylindricalTestProfile
        (NativeCylindricalAdmissible.bufferedWindow W).H
        ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
  (incoming : ∀ s : {s : Finset D // edge ∉ s},
    EdgeMemberSpectralRateWeight hQ W (Subtype.val s)
      (contDiff_cylindricalTestProfile
        (NativeCylindricalAdmissible.bufferedWindow W).H
        (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)

/-- The chosen family for any one of the original ordered problems. -/
def MovingProblemRegular (k : Tag) (c : Λ × Λ) : Prop :=
  MovingFibreRegular hQ W k.1.val pstar (bstar k.1.val)
    (K k.1 k.2.1) (K k.1 (!k.2.1)) (β k.1 k.2.1) (β k.1 (!k.2.1))
    (input := k.2.2.1) (output := k.2.2.2)
    S (hStage k.1) (fun _ ↦ k.1.property) hδ (outgoing k.1) (incoming k.1) c

/-- All solutions, all nonnegative finite necks and both ordered directions
use the same relative parameter. The positive radius is prescribed in advance. -/
theorem exists_regular_moving_parameter {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c ∈ Metric.ball (0 : Λ × Λ) ρ, ∀ k : Tag,
      MovingProblemRegular hQ W pstar bstar K β S hStage hδ outgoing incoming k c := by
  let : Finite Tag := movingRoundTrip_fullPairs_finite hQ W pstar bstar
  let : Countable Tag := inferInstance
  let Rg := MovingProblemRegular hQ W pstar bstar K β S hStage hδ outgoing incoming
  have hr (k : Tag) : ∀ᶠ c in residual (Λ × Λ), Rg k c :=
    residual_moving_fibre hQ W k.1.val pstar (bstar k.1.val)
      (K k.1 k.2.1) (K k.1 (!k.2.1)) (β k.1 k.2.1) (β k.1 (!k.2.1))
      (input := k.2.2.1) (output := k.2.2.2)
      S (hStage k.1) (fun _ ↦ k.1.property) hδ (outgoing k.1) (incoming k.1)
  obtain ⟨c,hc,hmem⟩ := (JainFirst.dense_residual_forall (regular := Rg) hr).2.exists_mem_open
    (Metric.isOpen_ball (x := (0 : Λ × Λ)) (ε := ρ)) ⟨0,Metric.mem_ball_self hρ⟩
  exact ⟨c,hmem,hc⟩

end JainFirst.Unconditional.RelativeParameterRegularity
