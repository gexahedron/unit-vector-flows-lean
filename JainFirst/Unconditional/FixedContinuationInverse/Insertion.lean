module
public import JainFirst.Unconditional.MovingEndInverse.OrbitPart
public import JainFirst.Unconditional.FixedContinuationInverse.Combine
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Components
public import JainFirst.Unconditional.MovingEndInverse.FrameTest
public import JainFirst.Unconditional.MovingEndInverse.Triplet
public import JainFirst.Unconditional.CompactCompositionInverse.Directional
public import JainFirst.Unconditional.CompactCompositionInverse.Patches
public import JainFirst.Native.StripAnalysis.JetOperatorCore
import all JainFirst.Native.StripAnalysis.StripSourceTranslation

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Native.BlockF2ClosedCore

public import JainFirst.Unconditional.CompactCompositionInverse.Uniform
public import JainFirst.Unconditional.CompactCompositionInverse.Translation
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
import all JainFirst.Unconditional.CompactCompositionInverse.Frozen
public import JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The autonomous insertion must preserve only the selected translation vector in the test window. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance fixedEndInsertionFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixedEndInsertionJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixedEndInsertionJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}


open JainFirst.Native.Slice.Block (stripOpen_ae)

namespace StripLocation

variable (C : StripLocation incl X δ v l h)
  {A : FixedCoefficients incl F} {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  (U : ∀ R, FramedSectionAt D δ lower upper lowerBrane upperBrane input output A (Y R))

open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse

local notation "L₀" => StripLp (E := E) 4
local notation "c₀" d:max => breakingCenter d
local notation "b₀" d:max => (fun R ↦ breakingShift d (2*R))

theorem fixed_orbit_insertion (ξ χ : Point → E) (e : ℝ → E ≃ₗᵢ[ℝ] E) (side : Bool) (hω : form.IsNondegenerate)
    (hδ : 0 ≤ δ) (J : InteriorPhaseTest E)
    (hv : AlignedRecovery side hδ J ξ χ (stripJetOperator 0 C.planes 4
      (stripDirectionalSymbol C.coefficient (breakingSlope side δ))))
    (htr : ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport J.cutoff →
      e R (C.insert (U R) (breakingShift side (2*R)) z (ξ (z+(breakingShift side (2*R),0)))) =
      χ (z+(breakingShift side (2*R),0)))
    (hm : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex side) ∩ Floer.closedStrip,
      let w := z+(breakingCenter side R,0)
      stripMap v.map (w+(breakingShift side (2*R),0)) = stripMap (Y R) w ∧
        AgreesAt D K w (w+(breakingShift side (2*R),0)))
    (hlow : ∀ᶠ R in atTop, ∀ s, (s,0) ∈ spatialSpliceFramePatch R (outerIndex side) →
      l (stripParameter (s + Δ R (outerIndex side))) = lowerBrane (stripParameter (s+breakingCenter side R)))
    (hhigh : ∀ᶠ R in atTop, ∀ s, (s,1) ∈ spatialSpliceFramePatch R (outerIndex side) →
      h (stripParameter (s + Δ R (outerIndex side))) = upperBrane (stripParameter (s+breakingCenter side R))) :
    ∃ B : EndPatch E (fun R ↦ (U R).planes) (fun R ↦ (U R).stateSymbol) side δ (outerIndex side),
      AlignedRecovery side hδ J ξ χ (stripJetOperator 0 B.X 4 B.A) ∧
        ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport J.cutoff →
          e R (B.patch.toWhole R (z+(-breakingCenter side R,0))
            (ξ (z+(breakingShift side (2*R),0)))) = χ (z+(breakingShift side (2*R),0)) := by
  have hf : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex side) ∩ Floer.openStrip,
      R/2 ≤ |(z+(breakingCenter side R,0)).1| ∧
      breakingSlope side δ = (if 0 ≤ (z+(breakingCenter side R,0)).1 then δ else -δ) := by
    filter_upwards [eventually_gt_atTop 0] with R hR z hz
    exact shifted_patch_far δ hR side (Or.inl hz.1)
  obtain ⟨T,ht,_⟩ := C.orbit_patch U (outerIndex side) (b₀ side) (c₀ side) hω hδ
    (breakingSlope side δ) (orbit_offset side) hm hlow hhigh hf
  let B : EndPatch E (fun R ↦ (U R).planes) (fun R ↦ (U R).stateSymbol) side δ (outerIndex side) :=
    ⟨C.planes,_,directional_longitudinal C.coefficient _ C.ds,T⟩
  refine ⟨B,hv,?_⟩
  filter_upwards [htr,orbit_support side J] with R hR ha
  intro z hz
  have he := (ha z hz).2
  change e R (T.toWhole R (z+(-breakingCenter side R,0))
      (ξ (z+(breakingShift side (2*R),0)))) = _
  rw [ht]
  dsimp only
  rw [he]
  exact hR z hz

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
