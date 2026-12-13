module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Distances
public import JainFirst.Unconditional.MovingCompositionInverse.Bound
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.MovingEndInverse.OrbitLocation
public import JainFirst.Unconditional.MovingEndInverse.Triplet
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

/-! The joint estimate for a single breaking at either end. -/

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

local instance endJointFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endJointJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endJointJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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


open JainFirst.Unconditional.MovingCompositionInverse
open JainFirst.Unconditional.CompactCompositionInverse
open JainFirst.Native.Slice.Block

namespace BreakingNeck

local notation "S₀" => Floer.closedStrip
local notation "Triple" => (E × E × E)

variable [BoundarylessManifold I M] {P₀ : StripData form} {L₀ L₁ : Set M}
  {g : HamiltonianChord P₀ L₀ L₁}
  {A : FixedCoefficients incl F} {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  (U : ∀ R, FramedSectionAt D δ lower upper lowerBrane upperBrane input output A (Y R))
  (side : Bool) (N : NeckChart P₀ g)

local notation "Ω" T:max => domain side T

open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

variable {L' H' : BraneData I M}

theorem joint
    (hω : form.IsSymplectic)
    (L H : BraneData I M) [L.model.Boundaryless] [H.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L.model L.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H.model H.embedding)
    (hl' : L.support = L₀) (hu' : H.support = L₁)
    {gap : ℝ} (hδ : 0 ≤ δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization P₀ L H (fun _ x ↦ x) g gap)
    (hv : vertical A) (hs : small U side N)
    (he : stable D P₀ lower upper lowerBrane upperBrane L H)
    (h₀ : ∀ t y, P₀.hamiltonian (t,y) = 0)
    (w : ContinuationStrip D lower upper i₀ o₀)
    {x y : HamiltonianChord P₀ L₀ L₁} (u : Strip P₀ x y)
    (Cw : StripLocation incl X δ w lowerBrane upperBrane)
    (Cu : StripLocation incl (CobordismFixedBoundaryFeatures E Amb) δ u.toContinuation
      (fun _ ↦ L) (fun _ ↦ H))
    (J : InteriorPhaseTest E)
    (hrec : SignedRecovery side hδ J (stripJetOperator 0 Cu.planes 4
      (stripDirectionalSymbol Cu.coefficient (breakingSlope side δ))))
    (m : ℝ →L[ℝ] StripLp (E := E) 4)
    (hj : ((stripJetOperator 0 Cw.planes 4
      (stripSmoothWeightSpliceSymbol Cw.coefficient δ)).coprod m).IsInvertible)
    (hp : aligned side w.map u.map Y)
    (column : ℝ → ℝ →L[ℝ] StripLp (E := E) 4)
    (hc : ∀ᶠ R in atTop,
      let p := (stripWeightTargetGauge (V := E) δ 4).toContinuousLinearMap.comp (column R)
      (∀ t, ∀ᵐ z ∂ν, R/2 < |z.1| → p t z = 0) ∧
      (∀ t, ∀ᵐ z ∂ν, Cw.extract (U R) 0 z (p t z) = m t z)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      HasPhysicalJointInverse
        ((Cu.phaseFrame (U R) (breakingShift side (2*R))).test J hδ (breakingShift side (2*R)))
        ((stripJetOperator δ (U R).planes 4 (U R).stateSymbol).coprod (column R)) B := by
  obtain ⟨hne,hnb⟩ := he.neck side
  obtain ⟨S,hS⟩ := stationary_patch U side N hω L H hl hu hl' hu' hδ hg hSpec hv hs hne hnb
  have ha := he.exterior side h₀
  obtain ⟨B,hv',hplate⟩ := Cu.orbit_insertion U side hω.isNondegenerate hδ J hrec
    (by
      filter_upwards [hp.2,ha] with R hR heR z hz
      exact ⟨hR z hz,(heR z hz.1).1⟩)
    (by
      filter_upwards [ha] with R heR s hR
      exact (heR (s,0) hR).2.1.symm)
    (by
      filter_upwards [ha] with R heR s hR
      exact (heR (s,1) hR).2.2.symm)
  obtain ⟨D',hw,hback⟩ := Cw.member_insertion U side hω.isNondegenerate m hj hp.1
  refine combine_end_patches side hδ (fun R ↦ (U R).planes) (fun R ↦ (U R).stateSymbol)
    (fun R ↦ (U R).stateSymbol_ds) column J (fun R ↦ Cu.phaseFrame (U R) (breakingShift side (2*R)))
    B S D' m hv' hS hw hplate ?_
  filter_upwards [hc] with R hR
  refine ⟨hR.1,fun t ↦ ?_⟩
  filter_upwards [hR.2 t] with z hz
  rw [hback]
  exact hz

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
