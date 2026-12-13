module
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

/-! The localized inverse respects exactly the retained test on the translated orbit. -/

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

local instance endOrbitPartFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endOrbitPartJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endOrbitPartJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

theorem orbit_support (side : Bool) (J : InteriorPhaseTest E) :
    ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport J.cutoff →
      let y := z+(-breakingCenter side R,0)
      y ∈ spatialSpliceFramePatch R (outerIndex side) ∩ Floer.closedStrip ∧
        y+(breakingCenter side R,0) = z := by
  obtain ⟨r,_,hr⟩ := exists_phaseColumn_support_radius J
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*r)] with R hpos hbig
  intro z hz
  let y := z+(-breakingCenter side R,0)
  have he : y+(breakingCenter side R,0) = z := by
    unfold y
    ext <;> simp [add_assoc]
  have hp : y ∈ spatialSpliceFramePatch R (outerIndex side) := by
    have h₁ := hr _ hz
    rw [Prod.fst_add] at h₁
    have h₂ := abs_le.mp (ordinary_window side (h₁.trans (by linarith : r ≤ R/2)))
    cases side
    · change z.1 + -breakingCenter false R < -R/16
      simp only [breakingShift,Bool.false_eq_true,ite_false] at h₂
      linarith
    · change R/16 < z.1 + -breakingCenter true R
      simp only [breakingShift,ite_true] at h₂
      linarith
  have hc : y ∈ Floer.closedStrip := by
    have hi := J.interior hz
    change (z+(_,_)).2 ∈ Ioo (0:ℝ) 1 at hi
    rw [Prod.snd_add,add_zero] at hi
    change (z+(_,_)).2 ∈ Icc (0:ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact Ioo_subset_Icc_self hi
  exact ⟨⟨hp,hc⟩,he⟩

theorem orbit_insertion (side : Bool) (hω : form.IsNondegenerate)
    (hδ : 0 ≤ δ) (J : InteriorPhaseTest E)
    (hv : SignedRecovery side hδ J (stripJetOperator 0 C.planes 4
      (stripDirectionalSymbol C.coefficient (breakingSlope side δ))))
    (hm : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex side) ∩ Floer.closedStrip,
      let w := z+(breakingCenter side R,0)
      stripMap v.map (w+(breakingShift side (2*R),0)) = stripMap (Y R) w ∧
        AgreesAt D K w (w+(breakingShift side (2*R),0)))
    (hlow : ∀ᶠ R in atTop, ∀ s, (s,0) ∈ spatialSpliceFramePatch R (outerIndex side) →
      l (stripParameter (s + Δ R (outerIndex side))) = lowerBrane (stripParameter (s+breakingCenter side R)))
    (hhigh : ∀ᶠ R in atTop, ∀ s, (s,1) ∈ spatialSpliceFramePatch R (outerIndex side) →
      h (stripParameter (s + Δ R (outerIndex side))) = upperBrane (stripParameter (s+breakingCenter side R))) :
    ∃ B : EndPatch E (fun R ↦ (U R).planes) (fun R ↦ (U R).stateSymbol) side δ (outerIndex side),
      SignedRecovery side hδ J (stripJetOperator 0 B.X 4 B.A) ∧
        ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport J.cutoff →
          ∀ a, (C.phaseFrame (U R) (breakingShift side (2*R))).read z
            (B.patch.toWhole R (z+(-breakingCenter side R,0)) a) = a := by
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
  filter_upwards [hm, orbit_support side J] with R hR ha
  intro z hz a
  let y := z+(-breakingCenter side R,0)
  obtain ⟨hp',he⟩ := ha z hz
  obtain ⟨hp,hc⟩ := hp'
  have h := (hR y ⟨hp,hc⟩).1
  rw [he] at h
  change (C.phaseFrame (U R) (breakingShift side (2*R))).read z (T.toWhole R y a) = a
  rw [ht]
  exact (congrArg (fun w : Point ↦ (C.phaseFrame (U R) (breakingShift side (2*R))).read z
    (C.insert (U R) (breakingShift side (2*R)) w a)) he).trans
    (C.phase_identifies (U R) _ J hz h a)

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
